import Mathlib

/-!
# When does one recurrence count constant-stress arrays at every width?

Machine-checked proofs, in Lean 4 with Mathlib, of the main results of the note in `../README.md`:

* `cutoff`, `cutoff_complex`: Theorem 1, one recurrence works for all widths iff `M < 2 s`;
* `cutoff_tilted`: Theorem 1 for arrays without equal neighbours;
* `T_formula`: Theorem 2, the formula for `T(n,k)` if `2 M < 3 s`;
* `chi_recurrence`: the recurrence of Theorem 3, for every width `k ≥ 1`;
* `chi_A234227`, `hardin_orders`: the recurrence of A234227, and the lengths Hardin found.

Not formalised: the statement in Theorem 3 that the recurrence is the shortest possible.
-/

open Finset

namespace ConstantStress

/-- The condition on a `2 x 2` block with rows `a b` and `c d`: the two diagonal sums differ by `s`. -/
def Block (s a b c d : ℕ) : Prop := |((a : ℤ) + d) - (b + c)| = s

/-- An `(n+1) x (k+1)` array with entries `0..M` all of whose `2 x 2` blocks satisfy `B`. -/
def Good (B : ℕ → ℕ → ℕ → ℕ → Prop) (M n k : ℕ) (a : Fin (n + 1) → Fin (k + 1) → Fin (M + 1)) :
    Prop :=
  ∀ (i : Fin n) (j : Fin k),
    B (a i.castSucc j.castSucc) (a i.castSucc j.succ) (a i.succ j.castSucc) (a i.succ j.succ)

/-- The number of such arrays. -/
noncomputable def count (B : ℕ → ℕ → ℕ → ℕ → Prop) (M n k : ℕ) : ℕ :=
  Nat.card {a : Fin (n + 1) → Fin (k + 1) → Fin (M + 1) // Good B M n k a}

/-! ## Growth: no recurrence if `2 s ≤ M` -/

/-- Solutions of a fixed linear recurrence grow at most like `R ^ n`, with one `R` for all solutions. -/
lemma recurrence_bound (E : LinearRecurrence ℂ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ u : ℕ → ℂ, E.IsSolution u → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖u n‖ ≤ C * R ^ n := by
  have hS0 : 0 ≤ ∑ i, ‖E.coeffs i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨1 + ∑ i, ‖E.coeffs i‖, by linarith, fun u hu => ?_⟩
  generalize hS : ∑ i, ‖E.coeffs i‖ = S at *
  have hC0 : 0 ≤ ∑ i ∈ range E.order, ‖u i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨∑ i ∈ range E.order, ‖u i‖, hC0, ?_⟩
  have hC : ∀ i < E.order, ‖u i‖ ≤ ∑ i ∈ range E.order, ‖u i‖ := fun i hi =>
    Finset.single_le_sum (f := fun i => ‖u i‖) (fun _ _ => norm_nonneg _) (mem_range.2 hi)
  generalize ∑ i ∈ range E.order, ‖u i‖ = C at *
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < E.order
    · exact (hC n h).trans (le_mul_of_one_le_right hC0 (one_le_pow₀ (by linarith)))
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + E.order := ⟨n - E.order, by omega⟩
      have hpos : 0 ≤ C * (1 + S) ^ (m + E.order) := by positivity
      rcases Nat.eq_zero_or_pos E.order with h0 | h0
      · have : u (m + E.order) = 0 := by
          rw [hu m]
          apply Finset.sum_eq_zero
          intro i _
          exact absurd i.2 (by omega)
        rw [this, norm_zero]; exact hpos
      · rw [hu m]
        obtain ⟨t, ht⟩ : ∃ t, m + E.order = t + 1 := ⟨m + E.order - 1, by omega⟩
        have key : ∀ i : Fin E.order, ‖E.coeffs i * u (m + i)‖ ≤ ‖E.coeffs i‖ * (C * (1 + S) ^ t) := by
          intro i
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ((ih (m + i) (by have := i.2; omega)).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith) (by have := i.2; omega)) hC0
        calc ‖∑ i, E.coeffs i * u (m + i)‖ ≤ ∑ i, ‖E.coeffs i‖ * (C * (1 + S) ^ t) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => key i)
          _ = S * (C * (1 + S) ^ t) := by rw [← Finset.sum_mul, hS]
          _ ≤ (1 + S) * (C * (1 + S) ^ t) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = C * (1 + S) ^ (m + E.order) := by rw [ht, pow_succ]; ring

/-- A table that grows like `2 ^ (area / 4)` has no common recurrence for all widths, even over `ℂ`. -/
lemma no_recurrence_of_growth (T : ℕ → ℕ → ℕ)
    (h : ∀ n k, 2 ^ (((n + 1) / 2) * ((k + 1) / 2)) ≤ T n k) :
    ¬ ∃ E : LinearRecurrence ℂ, ∀ k, 1 ≤ k → E.IsSolution (fun n => (T (n + 1) k : ℂ)) := by
  rintro ⟨E, hE⟩
  obtain ⟨R, hR1, hR⟩ := recurrence_bound E
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (R ^ 2) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨C, hC0, hC⟩ := hR _ (hE (2 * K + 1) (by omega))
  have hR0 : 0 < R ^ 2 := by positivity
  have hq : 1 < 2 ^ K / R ^ 2 := by rwa [one_lt_div hR0]
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C hq
  have h1 := hC (2 * m)
  have h2 := h (2 * m + 1) (2 * K + 1)
  have e1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have e2 : (2 * K + 1 + 1) / 2 = K + 1 := by omega
  rw [e1, e2] at h2
  have h3 : ((2 : ℝ) ^ K) ^ m ≤ (T (2 * m + 1) (2 * K + 1) : ℝ) := by
    rw [← pow_mul]
    have : (2 : ℕ) ^ (K * m) ≤ 2 ^ ((m + 1) * (K + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    exact_mod_cast this.trans h2
  have h4 : (T (2 * m + 1) (2 * K + 1) : ℝ) ≤ C * R ^ (2 * m) := by
    simpa using h1
  rw [div_pow, lt_div_iff₀ (by positivity)] at hm
  rw [pow_mul] at h4
  linarith

/-- The construction behind the lower bound: free cells where both indices are odd. -/
lemma growth_of_pattern (B : ℕ → ℕ → ℕ → ℕ → Prop) (M x0 x1 y z t : ℕ)
    (hx : x0 ≠ x1) (h0 : x0 ≤ M) (h1 : x1 ≤ M) (hy : y ≤ M) (hz : z ≤ M) (ht : t ≤ M)
    (hB : ∀ x, x = x0 ∨ x = x1 → B t z y x ∧ B z t x y ∧ B y x t z ∧ B x y z t) (n k : ℕ) :
    2 ^ (((n + 1) / 2) * ((k + 1) / 2)) ≤ count B M n k := by
  classical
  let g : (Fin ((n + 1) / 2) → Fin ((k + 1) / 2) → Bool) → ℕ → ℕ → Bool := fun f p q =>
    if h : p < (n + 1) / 2 ∧ q < (k + 1) / 2 then f ⟨p, h.1⟩ ⟨q, h.2⟩ else false
  let F : (Fin ((n + 1) / 2) → Fin ((k + 1) / 2) → Bool) → ℕ → ℕ → ℕ := fun f i j =>
    if i % 2 = 1 then (if j % 2 = 1 then (if g f (i / 2) (j / 2) then x1 else x0) else y)
    else (if j % 2 = 1 then z else t)
  have hF : ∀ f i j, F f i j < M + 1 := by
    intro f i j
    simp only [F]
    split_ifs <;> omega
  have hgood : ∀ f, Good B M n k (fun i j => ⟨F f i j, hF f i j⟩) := by
    intro f i j
    simp only [Fin.val_castSucc, Fin.val_succ, F]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · have hi' : ((i : ℕ) + 1) % 2 = 1 := by omega
      have hj' : ((j : ℕ) + 1) % 2 = 1 := by omega
      simp only [hi, hj, hi', hj']
      by_cases hg : g f (((i : ℕ) + 1) / 2) (((j : ℕ) + 1) / 2) = true
      · simpa [hg] using (hB x1 (Or.inr rfl)).1
      · simpa [hg] using (hB x0 (Or.inl rfl)).1
    · have hi' : ((i : ℕ) + 1) % 2 = 1 := by omega
      have hj' : ((j : ℕ) + 1) % 2 = 0 := by omega
      simp only [hi, hj, hi', hj']
      by_cases hg : g f (((i : ℕ) + 1) / 2) ((j : ℕ) / 2) = true
      · simpa [hg] using (hB x1 (Or.inr rfl)).2.1
      · simpa [hg] using (hB x0 (Or.inl rfl)).2.1
    · have hi' : ((i : ℕ) + 1) % 2 = 0 := by omega
      have hj' : ((j : ℕ) + 1) % 2 = 1 := by omega
      simp only [hi, hj, hi', hj']
      by_cases hg : g f ((i : ℕ) / 2) (((j : ℕ) + 1) / 2) = true
      · simpa [hg] using (hB x1 (Or.inr rfl)).2.2.1
      · simpa [hg] using (hB x0 (Or.inl rfl)).2.2.1
    · have hi' : ((i : ℕ) + 1) % 2 = 0 := by omega
      have hj' : ((j : ℕ) + 1) % 2 = 0 := by omega
      simp only [hi, hj, hi', hj']
      by_cases hg : g f ((i : ℕ) / 2) ((j : ℕ) / 2) = true
      · simpa [hg] using (hB x1 (Or.inr rfl)).2.2.2
      · simpa [hg] using (hB x0 (Or.inl rfl)).2.2.2
  let Φ : (Fin ((n + 1) / 2) → Fin ((k + 1) / 2) → Bool) →
      {a : Fin (n + 1) → Fin (k + 1) → Fin (M + 1) // Good B M n k a} := fun f => ⟨_, hgood f⟩
  have hinj : Function.Injective Φ := by
    intro f f' hff
    funext p q
    have hp : 2 * (p : ℕ) + 1 < n + 1 := by have := p.2; omega
    have hq : 2 * (q : ℕ) + 1 < k + 1 := by have := q.2; omega
    have h := congrArg (fun a => ((a.1 ⟨2 * p + 1, hp⟩ ⟨2 * q + 1, hq⟩ : Fin (M + 1)) : ℕ)) hff
    have ep : (2 * (p : ℕ) + 1) / 2 = p := by omega
    have eq : (2 * (q : ℕ) + 1) / 2 = q := by omega
    have mp : (2 * (p : ℕ) + 1) % 2 = 1 := by omega
    have mq : (2 * (q : ℕ) + 1) % 2 = 1 := by omega
    simp only [Φ, F, g, ep, eq, mp, mq, p.2, q.2, and_self, dite_true, ite_true, Fin.eta] at h
    cases h1 : f p q <;> cases h2 : f' p q <;> simp_all
  have hcard : Nat.card (Fin ((n + 1) / 2) → Fin ((k + 1) / 2) → Bool)
      = 2 ^ (((n + 1) / 2) * ((k + 1) / 2)) := by
    simp [Nat.card_eq_fintype_card, ← pow_mul, mul_comm]
  rw [← hcard]
  exact Nat.card_le_card_of_injective Φ hinj

/-! ## Walks: one recurrence for all of them -/

section Walks

variable {G : Type} [Fintype G] [DecidableEq G]

/-- `1` if the relation holds and `0` if not. -/
def ind (b : Bool) : ℤ := if b then 1 else 0

/-- Number of walks with `n` steps from `u`, whose steps satisfy `X, Y, X, Y, ...` in turn. -/
def walks (X Y : G → G → Bool) (n : ℕ) (u : G) : ℤ :=
  ∑ r : Fin n → G, ∏ i : Fin n,
    ind ((if (i : ℕ) % 2 = 0 then X else Y) ((Fin.cons u r : Fin (n + 1) → G) i.castSucc)
      ((Fin.cons u r : Fin (n + 1) → G) i.succ))

lemma walks_zero (X Y : G → G → Bool) (u : G) : walks X Y 0 u = 1 := by
  simp [walks]

lemma walks_succ (X Y : G → G → Bool) (n : ℕ) (u : G) :
    walks X Y (n + 1) u = ∑ v, ind (X u v) * walks Y X n v := by
  unfold walks
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => G)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fin.prod_univ_succ]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : (if ((i.succ : Fin (n + 1)) : ℕ) % 2 = 0 then X else Y)
      = (if (i : ℕ) % 2 = 0 then Y else X) := by
    rw [Fin.val_succ]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · rw [ite_eq_right (by omega), ite_eq_left hi]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  rw [h]
  rfl

/-- States of one big finite system that contains every pair of relations at once. -/
abbrev State (G : Type) := (G → G → Bool) × (G → G → Bool) × G

/-- One step of the big system. -/
def step (G : Type) [Fintype G] [DecidableEq G] : Matrix (State G) (State G) ℤ := fun p q =>
  if q.1 = p.2.1 ∧ q.2.1 = p.1 then ind (p.1 p.2.2 q.2.2) else 0

lemma step_mulVec (f : State G → ℤ) (X Y : G → G → Bool) (u : G) :
    (step G).mulVec f (X, Y, u) = ∑ v, ind (X u v) * f (Y, X, v) := by
  simp only [Matrix.mulVec, dotProduct, step, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single Y, Finset.sum_eq_single X]
  · simp
  · intro b _ hb
    simp [hb]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma walks_eq (n : ℕ) : ∀ (X Y : G → G → Bool) (u : G),
    walks X Y n u = ((step G) ^ n).mulVec 1 (X, Y, u) := by
  induction n with
  | zero => intro X Y u; simp [walks_zero]
  | succ n ih =>
    intro X Y u
    rw [walks_succ, pow_succ', ← Matrix.mulVec_mulVec, step_mulVec]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ih]

/-- By Cayley-Hamilton there is one recurrence for every linear functional of the powers of a matrix. -/
lemma matrix_recurrence {S : Type} [Fintype S] [DecidableEq S] (Z : Matrix S S ℤ) :
    ∃ E : LinearRecurrence ℤ, ∀ (w : S → ℤ),
      E.IsSolution (fun n => ∑ p, w p * (Z ^ (n + 1)).mulVec 1 p) := by
  refine ⟨⟨Z.charpoly.natDegree, fun i => - Z.charpoly.coeff i⟩, fun w n => ?_⟩
  have hCH : Z ^ Z.charpoly.natDegree
      = ∑ i : Fin Z.charpoly.natDegree, (- Z.charpoly.coeff i) • Z ^ (i : ℕ) := by
    have h := Matrix.aeval_self_charpoly Z
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
      (Matrix.charpoly_monic Z).coeff_natDegree, one_smul] at h
    rw [Finset.sum_range] at h
    simp only [neg_smul, Finset.sum_neg_distrib]
    exact (neg_eq_of_add_eq_zero_right h).symm
  have hp : Z ^ (n + Z.charpoly.natDegree + 1)
      = ∑ i : Fin Z.charpoly.natDegree, (- Z.charpoly.coeff i) • Z ^ (n + i + 1) := by
    have : n + Z.charpoly.natDegree + 1 = (n + 1) + Z.charpoly.natDegree := by ring
    rw [this, pow_add, hCH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, ← pow_add]
    congr 2
    ring
  show ∑ p, w p * (Z ^ (n + Z.charpoly.natDegree + 1)).mulVec 1 p
    = ∑ i : Fin Z.charpoly.natDegree, (- Z.charpoly.coeff i) * ∑ p, w p * (Z ^ (n + i + 1)).mulVec 1 p
  rw [hp]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : (∑ i : Fin Z.charpoly.natDegree, (- Z.charpoly.coeff i) • Z ^ (n + i + 1)).mulVec 1 p
      = ∑ i : Fin Z.charpoly.natDegree, (- Z.charpoly.coeff i) * (Z ^ (n + i + 1)).mulVec 1 p := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.one_apply, mul_one, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- One recurrence for all sums of walk counts, whatever relations occur in them. -/
lemma walks_recurrence (G : Type) [Fintype G] [DecidableEq G] :
    ∃ E : LinearRecurrence ℤ, ∀ (C : Type) [Fintype C] (P : C → Prop) [DecidablePred P]
      (X Y : C → G → G → Bool),
      E.IsSolution (fun n => ∑ c, if P c then ∑ u, walks (X c) (Y c) (n + 1) u else 0) := by
  obtain ⟨E, hE⟩ := matrix_recurrence (step G)
  refine ⟨E, fun C _ P _ X Y => ?_⟩
  have h : (fun n => ∑ c, if P c then ∑ u, walks (X c) (Y c) (n + 1) u else 0)
      = fun n => ∑ p : State G, (∑ c, ∑ u, if P c ∧ p = (X c, Y c, u) then (1 : ℤ) else 0)
          * ((step G) ^ (n + 1)).mulVec 1 p := by
    funext n
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    by_cases hc : P c
    · simp only [hc, true_and, ite_true]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [walks_eq]
      simp
    · simp [hc]
  rw [h]
  exact hE _

end Walks

/-! ## Residues modulo `2 s` -/

section Residues

variable {B : ℕ → ℕ → ℕ → ℕ → Prop} {M s : ℕ}

/-- The entry in row `i` and column `j` given by the residues `u` of the row and `c j` of the column. -/
def ent (s : ℕ) {k : ℕ} (c : Fin (k + 1) → ZMod (2 * s)) (i : ℕ) (j : Fin (k + 1))
    (u : ZMod (2 * s)) : ℕ :=
  (u + c j + ((s * i * j : ℕ) : ZMod (2 * s))).val

/-- Rows `i, i+1` with residues `u, v` are allowed. -/
def Rel (B : ℕ → ℕ → ℕ → ℕ → Prop) (M s : ℕ) {k : ℕ} (c : Fin (k + 1) → ZMod (2 * s)) (i : ℕ)
    (u v : ZMod (2 * s)) : Prop :=
  (∀ j, ent s c i j u ≤ M ∧ ent s c (i + 1) j v ≤ M) ∧
    ∀ j : Fin k, B (ent s c i j.castSucc u) (ent s c i j.succ u)
      (ent s c (i + 1) j.castSucc v) (ent s c (i + 1) j.succ v)

lemma ent_add_two {k : ℕ} (c : Fin (k + 1) → ZMod (2 * s)) (i : ℕ) (j : Fin (k + 1))
    (u : ZMod (2 * s)) : ent s c (i + 2) j u = ent s c i j u := by
  have h : ((s * (i + 2) * j : ℕ) : ZMod (2 * s)) = ((s * i * j : ℕ) : ZMod (2 * s)) := by
    have e : s * (i + 2) * (j : ℕ) = s * i * j + (2 * s) * j := by ring
    rw [e, Nat.cast_add, Nat.cast_mul (2 * s) (j : ℕ), ZMod.natCast_self, zero_mul, add_zero]
  unfold ent
  rw [h]

lemma rel_add_two {k : ℕ} (c : Fin (k + 1) → ZMod (2 * s)) (i : ℕ) (u v : ZMod (2 * s)) :
    Rel B M s c (i + 2) u v ↔ Rel B M s c i u v := by
  have h1 : ∀ j u, ent s c (i + 2) j u = ent s c i j u := fun j u => ent_add_two c i j u
  have h2 : ∀ j u, ent s c (i + 2 + 1) j u = ent s c (i + 1) j u := fun j u => ent_add_two c (i + 1) j u
  unfold Rel
  simp only [h1, h2]

lemma rel_mod_two {k : ℕ} (c : Fin (k + 1) → ZMod (2 * s)) (i : ℕ) (u v : ZMod (2 * s)) :
    Rel B M s c i u v ↔ Rel B M s c (i % 2) u v := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i < 2
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      rw [rel_add_two, ih m (by omega), Nat.add_mod_right]

/-- Lemma 1: modulo `2 s` a valid array is `r i + c j + s i j`. -/
lemma residue_form (hB : ∀ a b c d, B a b c d → Block s a b c d) {n k : ℕ}
    {a : Fin (n + 1) → Fin (k + 1) → Fin (M + 1)} (ha : Good B M n k a) :
    ∀ (i : ℕ) (hi : i < n + 1) (j : ℕ) (hj : j < k + 1),
      ((a ⟨i, hi⟩ ⟨j, hj⟩ : ℕ) : ZMod (2 * s))
        = ((a ⟨i, hi⟩ 0 : ℕ) : ZMod (2 * s))
          + (((a 0 ⟨j, hj⟩ : ℕ) : ZMod (2 * s)) - ((a 0 0 : ℕ) : ZMod (2 * s)))
          + ((s * i * j : ℕ) : ZMod (2 * s)) := by
  have h2s : (2 : ZMod (2 * s)) * (s : ZMod (2 * s)) = 0 := by
    have := ZMod.natCast_self (2 * s)
    push_cast at this
    exact this
  intro i
  induction i with
  | zero =>
    intro hi j hj
    have e : (⟨0, hi⟩ : Fin (n + 1)) = 0 := rfl
    rw [e]
    simp
  | succ i ihi =>
    intro hi j
    induction j with
    | zero =>
      intro hj
      have e : (⟨0, hj⟩ : Fin (k + 1)) = 0 := rfl
      rw [e]
      simp
    | succ j ihj =>
      intro hj
      have hb := hB _ _ _ _ (ha ⟨i, by omega⟩ ⟨j, by omega⟩)
      simp only [Fin.castSucc_mk, Fin.succ_mk, Block] at hb
      have h1 := ihi (by omega) j (by omega)
      have h2 := ihi (by omega) (j + 1) hj
      have h3 := ihj (by omega)
      generalize a ⟨i, _⟩ ⟨j, _⟩ = p at *
      generalize a ⟨i, _⟩ ⟨j + 1, _⟩ = q at *
      generalize a ⟨i + 1, _⟩ ⟨j, _⟩ = r at *
      generalize a ⟨i + 1, _⟩ ⟨j + 1, _⟩ = t at *
      have hD : ((p : ℕ) : ZMod (2 * s)) + ((t : ℕ) : ZMod (2 * s))
          - (((q : ℕ) : ZMod (2 * s)) + ((r : ℕ) : ZMod (2 * s))) = s := by
        rcases (abs_eq (by positivity)).1 hb with h | h
        · have := congrArg (Int.cast : ℤ → ZMod (2 * s)) h
          push_cast at this
          exact this
        · have := congrArg (Int.cast : ℤ → ZMod (2 * s)) h
          push_cast at this
          rw [this]
          linear_combination (-1 : ZMod (2 * s)) * h2s
      push_cast at h1 h2 h3 ⊢
      linear_combination hD - h1 + h2 + h3

/-- Arrays correspond to residues of rows and columns, with the first column normalised to `0`. -/
noncomputable def arrayEquiv [NeZero s] (hM : M < 2 * s) (hB : ∀ a b c d, B a b c d → Block s a b c d)
    (n k : ℕ) (hn : 1 ≤ n) :
    {a : Fin (n + 1) → Fin (k + 1) → Fin (M + 1) // Good B M n k a} ≃
      {p : (Fin (k + 1) → ZMod (2 * s)) × (Fin (n + 1) → ZMod (2 * s)) //
        p.1 0 = 0 ∧ ∀ i : Fin n, Rel B M s p.1 i (p.2 i.castSucc) (p.2 i.succ)} := by
  have hent : ∀ (a : Fin (n + 1) → Fin (k + 1) → Fin (M + 1)), Good B M n k a →
      ∀ (i : Fin (n + 1)) (j : Fin (k + 1)),
      ent s (fun j => ((a 0 j : ℕ) : ZMod (2 * s)) - ((a 0 0 : ℕ) : ZMod (2 * s))) i j
        ((a i 0 : ℕ) : ZMod (2 * s)) = (a i j : ℕ) := by
    intro a ha i j
    unfold ent
    rw [← residue_form hB ha i i.2 j j.2, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by have := (a i j).2; omega)
  have hle : ∀ (c : Fin (k + 1) → ZMod (2 * s)) (r : Fin (n + 1) → ZMod (2 * s)),
      (∀ i : Fin n, Rel B M s c i (r i.castSucc) (r i.succ)) →
      ∀ (i : Fin (n + 1)) (j : Fin (k + 1)), ent s c i j (r i) < M + 1 := by
    intro c r h i j
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · exact Nat.lt_succ_of_le ((h i').1 j).1
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have := ((h (Fin.last m)).1 j).2
      exact Nat.lt_succ_of_le this
  have hval : ∀ (c : Fin (k + 1) → ZMod (2 * s)) (i : ℕ) (j : Fin (k + 1)) (u : ZMod (2 * s)),
      ((ent s c i j u : ℕ) : ZMod (2 * s)) = u + c j + ((s * i * j : ℕ) : ZMod (2 * s)) := by
    intro c i j u
    unfold ent
    exact ZMod.natCast_zmod_val _
  refine
    { toFun := fun a => ⟨(fun j => ((a.1 0 j : ℕ) : ZMod (2 * s)) - ((a.1 0 0 : ℕ) : ZMod (2 * s)),
        fun i => ((a.1 i 0 : ℕ) : ZMod (2 * s))), by simp, ?_⟩
      invFun := fun p => ⟨fun i j => ⟨ent s p.1.1 i j (p.1.2 i), hle _ _ p.2.2 i j⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i
    have h1 := fun j => hent a.1 a.2 i.castSucc j
    have h2 := fun j => hent a.1 a.2 i.succ j
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    refine ⟨fun j => ⟨?_, ?_⟩, fun j => ?_⟩
    · rw [h1]; exact Nat.lt_succ_iff.1 (a.1 _ _).2
    · rw [h2]; exact Nat.lt_succ_iff.1 (a.1 _ _).2
    · simp only [h1, h2]
      exact a.2 i j
  · intro i j
    exact (p.2.2 i).2 j
  · rintro ⟨a, ha⟩
    apply Subtype.ext
    funext i j
    apply Fin.ext
    exact hent a ha i j
  · rintro ⟨⟨c, r⟩, h0, h⟩
    simp only at h0
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · funext j
      simp only [hval, h0]
      simp
    · funext i
      simp only [hval, h0]
      simp

end Residues

/-! ## One recurrence if `M < 2 s` -/

section Forward

open Classical in
/-- The number of arrays is a fixed kind of combination of walk counts. -/
lemma count_eq {B : ℕ → ℕ → ℕ → ℕ → Prop} {M s : ℕ} [NeZero s] (hM : M < 2 * s)
    (hB : ∀ a b c d, B a b c d → Block s a b c d) (n k : ℕ) (hn : 1 ≤ n) :
    (count B M n k : ℤ) = ∑ c : Fin (k + 1) → ZMod (2 * s), if c 0 = 0 then
      ∑ u, walks (fun u v => decide (Rel B M s c 0 u v)) (fun u v => decide (Rel B M s c 1 u v)) n u
      else 0 := by
  have h1 : ∀ c : Fin (k + 1) → ZMod (2 * s),
      ∑ u, walks (fun u v => decide (Rel B M s c 0 u v)) (fun u v => decide (Rel B M s c 1 u v)) n u
      = ∑ r : Fin (n + 1) → ZMod (2 * s),
        if ∀ i : Fin n, Rel B M s c i (r i.castSucc) (r i.succ) then 1 else 0 := by
    intro c
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ZMod (2 * s))).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold walks
    refine Finset.sum_congr rfl fun r _ => ?_
    have h2 : ∀ i : Fin n, ∀ x y, ind ((if (i : ℕ) % 2 = 0
        then (fun u v => decide (Rel B M s c 0 u v)) else (fun u v => decide (Rel B M s c 1 u v))) x y)
        = if Rel B M s c i x y then 1 else 0 := by
      intro i x y
      rw [rel_mod_two c i x y]
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp [hi, ind]
    simp only [h2]
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
    rfl
  simp only [h1]
  unfold count
  rw [Nat.card_congr (arrayEquiv hM hB n k hn), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c 0 = 0 <;> simp [hc]

/-- **One recurrence for all widths** whenever `M < 2 s`, for every block condition `B` that forces the
diagonal sums to differ by `s`. The recurrence has integer coefficients. -/
theorem exists_recurrence {B : ℕ → ℕ → ℕ → ℕ → Prop} {M s : ℕ} (hs : 1 ≤ s) (hM : M < 2 * s)
    (hB : ∀ a b c d, B a b c d → Block s a b c d) :
    ∃ E : LinearRecurrence ℤ, ∀ k, E.IsSolution (fun n => (count B M (n + 1) k : ℤ)) := by
  haveI : NeZero s := ⟨by omega⟩
  obtain ⟨E, hE⟩ := walks_recurrence (ZMod (2 * s))
  refine ⟨E, fun k => ?_⟩
  classical
  have h : (fun n => (count B M (n + 1) k : ℤ)) = fun n =>
      ∑ c : Fin (k + 1) → ZMod (2 * s), if c 0 = 0 then
        ∑ u, walks (fun u v => decide (Rel B M s c 0 u v)) (fun u v => decide (Rel B M s c 1 u v))
          (n + 1) u else 0 := by
    funext n
    rw [count_eq hM hB (n + 1) k (by omega)]
  rw [h]
  exact hE (Fin (k + 1) → ZMod (2 * s)) (fun c => c 0 = 0) _ _

end Forward

/-! ## The theorems -/

/-- One linear recurrence with constant coefficients in `R` that `n ↦ T n k`, `n ≥ 1`, satisfies for
every width `k ≥ 1`. -/
def OneRecurrence (R : Type) [CommSemiring R] (T : ℕ → ℕ → ℕ) : Prop :=
  ∃ E : LinearRecurrence R, ∀ k, 1 ≤ k → E.IsSolution (fun n => (T (n + 1) k : R))

lemma OneRecurrence.toComplex {T : ℕ → ℕ → ℕ} (h : OneRecurrence ℤ T) : OneRecurrence ℂ T := by
  obtain ⟨E, hE⟩ := h
  refine ⟨⟨E.order, fun i => (E.coeffs i : ℂ)⟩, fun k hk n => ?_⟩
  have := congrArg (Int.cast : ℤ → ℂ) (hE k hk n)
  push_cast at this
  exact this

/-- `T M s n k`: the number of `(n+1) x (k+1)` arrays with entries `0..M` in which the diagonal sums of
every `2 x 2` block differ by exactly `s`. -/
noncomputable def T (M s n k : ℕ) : ℕ :=
  Nat.card {a : Fin (n + 1) → Fin (k + 1) → Fin (M + 1) //
    ∀ (i : Fin n) (j : Fin k),
      |(((a i.castSucc j.castSucc : ℕ) : ℤ) + (a i.succ j.succ : ℕ))
        - ((a i.castSucc j.succ : ℕ) + (a i.succ j.castSucc : ℕ))| = s}

lemma T_eq (M s n k : ℕ) : T M s n k = count (Block s) M n k := rfl

lemma T_growth {M s : ℕ} (h : 2 * s ≤ M) (hs : 1 ≤ s) (n k : ℕ) :
    2 ^ (((n + 1) / 2) * ((k + 1) / 2)) ≤ T M s n k := by
  rw [T_eq]
  refine growth_of_pattern (Block s) M 0 (2 * s) s 0 0 (by omega) (by omega) h (by omega) (by omega)
    (by omega) ?_ n k
  rintro x (rfl | rfl)
  · simp [Block]
  · have h1 : |(2 * (s : ℤ)) - s| = s := by rw [abs_of_nonneg] <;> omega
    have h2 : |(s : ℤ) - 2 * s| = s := by rw [abs_of_nonpos] <;> omega
    simp [Block, h1, h2]

/-- **Theorem 1 (the cutoff).** One recurrence works for all widths if and only if `M < 2 s`. -/
theorem cutoff (M s : ℕ) (hs : 1 ≤ s) : OneRecurrence ℤ (T M s) ↔ M < 2 * s := by
  constructor
  · intro h
    by_contra hM
    exact no_recurrence_of_growth (T M s) (T_growth (by omega) hs) h.toComplex
  · intro hM
    obtain ⟨E, hE⟩ := exists_recurrence (B := Block s) hs hM (fun _ _ _ _ h => h)
    exact ⟨E, fun k _ => hE k⟩

/-- The same cutoff holds if the recurrence may have complex coefficients. -/
theorem cutoff_complex (M s : ℕ) (hs : 1 ≤ s) : OneRecurrence ℂ (T M s) ↔ M < 2 * s := by
  constructor
  · intro h
    by_contra hM
    exact no_recurrence_of_growth (T M s) (T_growth (by omega) hs) h
  · intro hM
    exact ((cutoff M s hs).2 hM).toComplex

/-! ## The tilted version: no two adjacent entries are equal -/

/-- `Tt M s n k`: as `T`, but horizontally or vertically adjacent entries must also differ. -/
noncomputable def Tt (M s n k : ℕ) : ℕ :=
  Nat.card {a : Fin (n + 1) → Fin (k + 1) → Fin (M + 1) //
    (∀ (i : Fin n) (j : Fin k),
      |(((a i.castSucc j.castSucc : ℕ) : ℤ) + (a i.succ j.succ : ℕ))
        - ((a i.castSucc j.succ : ℕ) + (a i.succ j.castSucc : ℕ))| = s) ∧
    (∀ (i : Fin (n + 1)) (j : Fin k), a i j.castSucc ≠ a i j.succ) ∧
    (∀ (i : Fin n) (j : Fin (k + 1)), a i.castSucc j ≠ a i.succ j)}

/-- The block condition of the tilted version. -/
def BlockT (s a b c d : ℕ) : Prop := Block s a b c d ∧ a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ b ≠ d

lemma Tt_eq (M s n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : Tt M s n k = count (BlockT s) M n k := by
  unfold Tt count
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
  constructor
  · rintro ⟨h1, h2, h3⟩ i j
    exact ⟨h1 i j, fun h => h2 _ j (Fin.ext h), fun h => h2 _ j (Fin.ext h),
      fun h => h3 i _ (Fin.ext h), fun h => h3 i _ (Fin.ext h)⟩
  · intro h
    refine ⟨fun i j => (h i j).1, fun i j he => ?_, fun i j he => ?_⟩
    · have he' := congrArg (Fin.val) he
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · exact (h i' j).2.1 he'
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact (h (Fin.last m) j).2.2.1 he'
    · have he' := congrArg (Fin.val) he
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · exact (h i j').2.2.2.1 he'
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        exact (h i (Fin.last m)).2.2.2.2 he'

lemma count_growth_tilted {M s : ℕ} (hs : 1 ≤ s) (h : 2 * s ≤ M) (h' : ¬ (s = 1 ∧ M ≤ 3)) (n k : ℕ) :
    2 ^ (((n + 1) / 2) * ((k + 1) / 2)) ≤ count (BlockT s) M n k := by
  by_cases h1 : s = 1
  · subst h1
    refine growth_of_pattern (BlockT 1) M 1 3 0 4 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) ?_ n k
    rintro x (rfl | rfl) <;> simp [BlockT, Block]
  · refine growth_of_pattern (BlockT s) M 0 (2 * s) (s + 1) (s + 1) (s + 2) (by omega) (by omega) h
      (by omega) (by omega) (by omega) ?_ n k
    have ab : ∀ x : ℤ, (x = s ∨ x = -s) → |x| = s := by
      rintro x (rfl | rfl)
      · exact abs_of_nonneg (by omega)
      · rw [abs_neg]; exact abs_of_nonneg (by omega)
    rintro x (rfl | rfl)
    all_goals
      refine ⟨⟨ab _ ?_, ?_, ?_, ?_, ?_⟩, ⟨ab _ ?_, ?_, ?_, ?_, ?_⟩, ⟨ab _ ?_, ?_, ?_, ?_, ?_⟩,
        ⟨ab _ ?_, ?_, ?_, ?_, ?_⟩⟩ <;> push_cast <;> omega

/-- For `(M, s) = (2, 1)` there are no tilted arrays at all. -/
lemma tilted_two_one (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : count (BlockT 1) 2 n k = 0 := by
  have key : ∀ a b c d : Fin 3, ¬ BlockT 1 a b c d := by
    unfold BlockT Block
    decide
  unfold count
  haveI : IsEmpty {a : Fin (n + 1) → Fin (k + 1) → Fin (2 + 1) // Good (BlockT 1) 2 n k a} :=
    ⟨fun a => key _ _ _ _ (a.2 ⟨0, hn⟩ ⟨0, hk⟩)⟩
  exact Nat.card_of_isEmpty

/-- The entry below `c`, if `d` is a neighbour of `c`, for `(M, s) = (3, 1)`. -/
def below (c d : Fin 4) : Fin 4 := if c = 1 ∨ c = 2 then 3 - d else d

/-- `BlockT 1` on `0..3`, in a form that can be evaluated. -/
def V (a b c d : Fin 4) : Bool :=
  decide (|(((a : ℕ) : ℤ) + (d : ℕ)) - ((b : ℕ) + (c : ℕ))| = 1) &&
    decide (a ≠ b) && decide (c ≠ d) && decide (a ≠ c) && decide (b ≠ d)

lemma V_iff (a b c d : Fin 4) : BlockT 1 a b c d ↔ V a b c d = true := by
  simp [BlockT, Block, V, Fin.ext_iff, and_assoc]

lemma V_step : ∀ a b c d : Fin 4, V a b c d = true → V c d (below c d) (below d c) = true := by
  decide +kernel

lemma V_unique : ∀ a b c d e f : Fin 4, V a b c d = true → V c d e f = true →
    e = below c d ∧ f = below d c := by
  decide +kernel

lemma V_share : ∀ a b c d a' c' : Fin 4, V a b c d = true → V b a' d c' = true → c = c' := by
  decide +kernel

/-- For `(M, s) = (3, 1)` each further row is determined by the rows before it. -/
lemma tilted_three_one (n k : ℕ) (hk : 1 ≤ k) :
    count (BlockT 1) 3 (n + 2) k = count (BlockT 1) 3 (n + 1) k := by
  unfold count
  let D : {a : Fin (n + 2 + 1) → Fin (k + 1) → Fin (3 + 1) // Good (BlockT 1) 3 (n + 2) k a} →
      {a : Fin (n + 1 + 1) → Fin (k + 1) → Fin (3 + 1) // Good (BlockT 1) 3 (n + 1) k a} :=
    fun a => ⟨fun i => a.1 i.castSucc, fun i j => a.2 i.castSucc j⟩
  refine Nat.card_eq_of_bijective D ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨a', ha'⟩ h
    have h1 : ∀ i : Fin (n + 1 + 1), a i.castSucc = a' i.castSucc := fun i =>
      congrFun (congrArg Subtype.val h) i
    apply Subtype.ext
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · exact h1 i'
    · have hrow : a (Fin.last (n + 1)).castSucc = a' (Fin.last (n + 1)).castSucc := h1 _
      have hb : ∀ j : Fin k,
          a (Fin.last (n + 2)) j.castSucc = a' (Fin.last (n + 2)) j.castSucc ∧
          a (Fin.last (n + 2)) j.succ = a' (Fin.last (n + 2)) j.succ := by
        intro j
        have u1 := (V_iff _ _ _ _).1 (ha (Fin.last n).castSucc j)
        have u2 := (V_iff _ _ _ _).1 (ha (Fin.last (n + 1)) j)
        have u1' := (V_iff _ _ _ _).1 (ha' (Fin.last n).castSucc j)
        have u2' := (V_iff _ _ _ _).1 (ha' (Fin.last (n + 1)) j)
        have r := V_unique _ _ _ _ _ _ u1 u2
        have r' := V_unique _ _ _ _ _ _ u1' u2'
        have hr1 := congrFun hrow j.castSucc
        have hr2 := congrFun hrow j.succ
        refine ⟨r.1.trans (Eq.trans ?_ r'.1.symm), r.2.trans (Eq.trans ?_ r'.2.symm)⟩
        · exact congrArg₂ below hr1 hr2
        · exact congrArg₂ below hr2 hr1
      funext j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · exact (hb j').1
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        exact (hb (Fin.last m)).2
  · rintro ⟨a, ha⟩
    let c : Fin (k + 1) → Fin 4 := a (Fin.last (n + 1))
    let nb : Fin (k + 1) → Fin (k + 1) := fun j =>
      if h : (j : ℕ) < k then ⟨j + 1, by omega⟩ else ⟨j - 1, by omega⟩
    let e : Fin (k + 1) → Fin 4 := fun j => below (c j) (c (nb j))
    have hc : ∀ j : Fin k, V (a (Fin.last n).castSucc j.castSucc) (a (Fin.last n).castSucc j.succ)
        (c j.castSucc) (c j.succ) = true := fun j => (V_iff _ _ _ _).1 (ha (Fin.last n) j)
    have he1 : ∀ j : Fin k, e j.castSucc = below (c j.castSucc) (c j.succ) := by
      intro j
      have : nb j.castSucc = j.succ := by
        simp only [nb, Fin.val_castSucc, j.2, dite_true]
        rfl
      simp only [e, this]
    have he2 : ∀ j : Fin k, e j.succ = below (c j.succ) (c j.castSucc) := by
      intro j
      simp only [e]
      congr 1
      by_cases h : (j : ℕ) + 1 < k
      · have h1 := hc j
        have h2 := hc ⟨j + 1, h⟩
        have : nb j.succ = (⟨j + 1, h⟩ : Fin k).succ := by
          simp only [nb, Fin.val_succ, h, dite_true]
          rfl
        rw [this]
        exact (V_share _ _ _ _ _ _ h1 h2).symm
      · have : nb j.succ = j.castSucc := by
          simp only [nb, Fin.val_succ, h, dite_false]
          rfl
        rw [this]
    refine ⟨⟨Fin.snoc (α := fun _ => Fin (k + 1) → Fin (3 + 1)) a e, ?_⟩, ?_⟩
    · intro i j
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · have h1 : (i'.castSucc.succ : Fin (n + 2 + 1)) = i'.succ.castSucc := rfl
        rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ha i' j
      · have h1 : ((Fin.last (n + 1)).succ : Fin (n + 2 + 1)) = Fin.last (n + 2) := rfl
        rw [h1, Fin.snoc_last, Fin.snoc_castSucc, he1, he2]
        exact (V_iff _ _ _ _).2 (V_step _ _ _ _ (hc j))
    · apply Subtype.ext
      funext i
      exact Fin.snoc_castSucc (α := fun _ => Fin (k + 1) → Fin (3 + 1)) e a i

/-- **Theorem 1, tilted version.** One recurrence works for all widths if and only if `M < 2 s` or
`(M, s)` is `(2, 1)` or `(3, 1)`. -/
theorem cutoff_tilted (M s : ℕ) (hs : 1 ≤ s) :
    OneRecurrence ℤ (Tt M s) ↔ M < 2 * s ∨ (M = 2 ∧ s = 1) ∨ (M = 3 ∧ s = 1) := by
  constructor
  · intro h
    by_contra hM
    have hg : ∀ n k, 2 ^ (((n + 1) / 2) * ((k + 1) / 2)) ≤ count (BlockT s) M n k :=
      count_growth_tilted hs (by omega) (by omega)
    refine no_recurrence_of_growth (count (BlockT s) M) hg ?_
    obtain ⟨E, hE⟩ := h.toComplex
    refine ⟨E, fun k hk => ?_⟩
    have e : (fun n => (count (BlockT s) M (n + 1) k : ℂ)) = fun n => (Tt M s (n + 1) k : ℂ) := by
      funext n
      rw [Tt_eq M s (n + 1) k (by omega) hk]
    rw [e]
    exact hE k hk
  · rintro (hM | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨E, hE⟩ := exists_recurrence (B := BlockT s) hs hM (fun _ _ _ _ h => h.1)
      refine ⟨E, fun k hk => ?_⟩
      have e : (fun n => (Tt M s (n + 1) k : ℤ)) = fun n => (count (BlockT s) M (n + 1) k : ℤ) := by
        funext n
        rw [Tt_eq M s (n + 1) k (by omega) hk]
      rw [e]
      exact hE k
    · refine ⟨⟨1, fun _ => 1⟩, fun k hk n => ?_⟩
      show (Tt 2 1 (n + 1 + 1) k : ℤ) = ∑ i : Fin 1, 1 * (Tt 2 1 (n + i + 1) k : ℤ)
      simp [Tt_eq, hk, tilted_two_one]
    · refine ⟨⟨1, fun _ => 1⟩, fun k hk n => ?_⟩
      show (Tt 3 1 (n + 1 + 1) k : ℤ) = ∑ i : Fin 1, 1 * (Tt 3 1 (n + i + 1) k : ℤ)
      have := tilted_three_one n k hk
      simp [Tt_eq, hk, this]

/-! ## Theorem 2: a formula if `2 M < 3 s` -/

section Formula

variable {M s : ℕ}

/-- Residues allowed for the even rows, given the residues `c` of the columns. -/
def rowsA (M s : ℕ) [NeZero s] {k : ℕ} (c : Fin (k + 1) → ZMod (2 * s)) : Finset (ZMod (2 * s)) :=
  Finset.univ.filter fun u => ∀ j, (u + c j).val ≤ M

/-- Residues allowed for the odd rows: the odd columns are shifted by `s`. -/
def rowsB (M s : ℕ) [NeZero s] {k : ℕ} (c : Fin (k + 1) → ZMod (2 * s)) : Finset (ZMod (2 * s)) :=
  Finset.univ.filter fun u => ∀ j : Fin (k + 1),
    (u + c j + if (j : ℕ) % 2 = 1 then (s : ZMod (2 * s)) else 0).val ≤ M

lemma two_s_zero (s : ℕ) : (s : ZMod (2 * s)) + (s : ZMod (2 * s)) = 0 := by
  have := ZMod.natCast_self (2 * s)
  push_cast at this
  linear_combination this

lemma s_mul (s j : ℕ) : ((s * j : ℕ) : ZMod (2 * s))
    = if j % 2 = 1 then (s : ZMod (2 * s)) else 0 := by
  have h2 := two_s_zero s
  obtain ⟨m, hm⟩ : ∃ m, j = 2 * m + j % 2 := ⟨j / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [h] at hm
    rw [hm]
    push_cast
    simp only [Nat.mul_mod_right, zero_ne_one, ite_false, add_zero]
    linear_combination (m : ZMod (2 * s)) * h2
  · rw [h] at hm
    have h' : (2 * m + 1) % 2 = 1 := by omega
    rw [hm, h', ite_eq_left rfl]
    push_cast
    linear_combination (m : ZMod (2 * s)) * h2

/-- If `2 M < 3 s` the block condition follows from the residues alone. -/
lemma rel_iff [NeZero s] (h : 2 * M < 3 * s) {k : ℕ} (c : Fin (k + 1) → ZMod (2 * s)) (i : ℕ)
    (u v : ZMod (2 * s)) :
    Rel (Block s) M s c i u v ↔ (∀ j, ent s c i j u ≤ M) ∧ ∀ j, ent s c (i + 1) j v ≤ M := by
  constructor
  · intro hr
    exact ⟨fun j => (hr.1 j).1, fun j => (hr.1 j).2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ⟨h1 j, h2 j⟩, fun j => ?_⟩
    have hval : ∀ (i : ℕ) (j : Fin (k + 1)) (u : ZMod (2 * s)),
        ((ent s c i j u : ℕ) : ZMod (2 * s)) = u + c j + ((s * i * j : ℕ) : ZMod (2 * s)) := by
      intro i j u
      unfold ent
      exact ZMod.natCast_zmod_val _
    have e1 := hval i j.castSucc u
    have e2 := hval i j.succ u
    have e3 := hval (i + 1) j.castSucc v
    have e4 := hval (i + 1) j.succ v
    have b1 := h1 j.castSucc
    have b2 := h1 j.succ
    have b3 := h2 j.castSucc
    have b4 := h2 j.succ
    generalize ent s c i j.castSucc u = p at *
    generalize ent s c i j.succ u = q at *
    generalize ent s c (i + 1) j.castSucc v = r at *
    generalize ent s c (i + 1) j.succ v = t at *
    have hD : (((((p : ℤ) + t) - (q + r) - s : ℤ)) : ZMod (2 * s)) = 0 := by
      push_cast
      rw [e1, e2, e3, e4]
      simp only [Fin.val_castSucc, Fin.val_succ]
      push_cast
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hD
    obtain ⟨m, hm⟩ := hD
    have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
    have hs' : (0 : ℤ) < s := by exact_mod_cast hs
    push_cast at hm
    have u1 : m < 1 := by
      by_contra hc
      have : (2 * (s : ℤ)) * 1 ≤ (2 * s) * m := by
        apply mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have u2 : -2 < m := by
      by_contra hc
      have : (2 * (s : ℤ)) * m ≤ (2 * s) * (-2) := by
        apply mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have hm01 : m = 0 ∨ m = -1 := by omega
    unfold Block
    rcases hm01 with rfl | rfl
    · rw [abs_of_nonneg] <;> omega
    · rw [abs_of_nonpos] <;> omega

lemma prod_alternate (a b : ℤ) (n : ℕ) :
    ∏ i : Fin n, (if (i : ℕ) % 2 = 0 then a else b) = a ^ ((n + 1) / 2) * b ^ (n / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h1 : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      rw [h1, h2]
      simp only [h, ite_true]
      ring
    · have h1 : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [h1, h2]
      simp only [h, one_ne_zero, ite_false]
      ring

/-- **Theorem 2**, with the first column normalised to residue `0`. -/
theorem T_formula_normalised [NeZero s] (h : 2 * M < 3 * s) (n k : ℕ) (hn : 1 ≤ n) :
    (T M s n k : ℤ) = ∑ c : Fin (k + 1) → ZMod (2 * s), if c 0 = 0 then
      ((rowsA M s c).card : ℤ) ^ ((n + 2) / 2) * ((rowsB M s c).card : ℤ) ^ ((n + 1) / 2) else 0 := by
  classical
  have hM : M < 2 * s := by omega
  rw [T_eq]
  unfold count
  rw [Nat.card_congr (arrayEquiv hM (fun _ _ _ _ h => h) n k hn), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c 0 = 0
  · simp only [hc, true_and, ite_true]
    have hrows : ∀ (i : ℕ) (u : ZMod (2 * s)),
        (∀ j, ent s c i j u ≤ M) ↔ u ∈ (if i % 2 = 0 then rowsA M s c else rowsB M s c) := by
      intro i u
      have he : ∀ j : Fin (k + 1), ((s * i * j : ℕ) : ZMod (2 * s))
          = if i % 2 = 0 then 0 else if (j : ℕ) % 2 = 1 then (s : ZMod (2 * s)) else 0 := by
        intro j
        rw [mul_assoc, s_mul]
        rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
          rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> simp [Nat.mul_mod, hi, hj]
      unfold ent
      simp only [he]
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp [hi, rowsA, rowsB]
    have hiff : ∀ r : Fin (n + 1) → ZMod (2 * s),
        (∀ i : Fin n, Rel (Block s) M s c i (r i.castSucc) (r i.succ)) ↔
          r ∈ Fintype.piFinset fun i : Fin (n + 1) =>
            (if (i : ℕ) % 2 = 0 then rowsA M s c else rowsB M s c) := by
      intro r
      rw [Fintype.mem_piFinset]
      constructor
      · intro hr i
        rw [← hrows]
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · exact ((rel_iff h c i' _ _).1 (hr i')).1
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          exact ((rel_iff h c (Fin.last m) _ _).1 (hr (Fin.last m))).2
      · intro hr i
        rw [rel_iff h]
        exact ⟨(hrows i _).2 (hr i.castSucc), (hrows (i + 1) _).2 (hr i.succ)⟩
    simp only [hiff]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Fintype.card_piFinset]
    have hp := prod_alternate ((rowsA M s c).card : ℤ) ((rowsB M s c).card : ℤ) (n + 1)
    refine Eq.trans ?_ hp
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  · simp [hc]

lemma card_rowsA_add [NeZero s] {k : ℕ} (c : Fin (k + 1) → ZMod (2 * s)) (x : ZMod (2 * s)) :
    (rowsA M s fun j => c j + x).card = (rowsA M s c).card := by
  refine Finset.card_bij (fun u _ => u + x) (fun u hu => ?_) (fun a _ b _ h => add_right_cancel h)
    (fun u hu => ⟨u - x, ?_, sub_add_cancel u x⟩)
  · simp only [rowsA, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    intro j
    have := hu j
    rwa [show u + (c j + x) = u + x + c j by ring] at this
  · simp only [rowsA, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    intro j
    rw [show u - x + (c j + x) = u + c j by ring]
    exact hu j

lemma card_rowsB_add [NeZero s] {k : ℕ} (c : Fin (k + 1) → ZMod (2 * s)) (x : ZMod (2 * s)) :
    (rowsB M s fun j => c j + x).card = (rowsB M s c).card := by
  refine Finset.card_bij (fun u _ => u + x) (fun u hu => ?_) (fun a _ b _ h => add_right_cancel h)
    (fun u hu => ⟨u - x, ?_, sub_add_cancel u x⟩)
  · simp only [rowsB, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    intro j
    have := hu j
    rwa [show u + (c j + x) = u + x + c j by ring] at this
  · simp only [rowsB, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    intro j
    rw [show u - x + (c j + x) = u + c j by ring]
    exact hu j

/-- **Theorem 2** as stated in the paper: with `N = n + 1` rows,
`2 s T(n,k) = Σ_c A(c) ^ ⌈N/2⌉ B(c) ^ ⌊N/2⌋`. -/
theorem T_formula [NeZero s] (h : 2 * M < 3 * s) (n k : ℕ) (hn : 1 ≤ n) :
    (2 * s : ℤ) * (T M s n k : ℤ) = ∑ c : Fin (k + 1) → ZMod (2 * s),
      ((rowsA M s c).card : ℤ) ^ ((n + 2) / 2) * ((rowsB M s c).card : ℤ) ^ ((n + 1) / 2) := by
  classical
  have h1 : ∀ x : ZMod (2 * s), (T M s n k : ℤ) = ∑ c : Fin (k + 1) → ZMod (2 * s), if c 0 = x then
      ((rowsA M s c).card : ℤ) ^ ((n + 2) / 2) * ((rowsB M s c).card : ℤ) ^ ((n + 1) / 2) else 0 := by
    intro x
    rw [T_formula_normalised h n k hn]
    refine Fintype.sum_equiv (Equiv.addRight (fun _ => x)) _ _ fun c => ?_
    have e : (Equiv.addRight (fun _ : Fin (k + 1) => x)) c = fun j => c j + x := rfl
    rw [e, card_rowsA_add, card_rowsB_add]
    by_cases hc : c 0 = 0 <;> simp [hc]
  have h2 : ∑ _x : ZMod (2 * s), (T M s n k : ℤ) = (2 * s : ℤ) * T M s n k := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  rw [← h2, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp

end Formula

/-! ## The pairs of window sizes -/

section Pairs

variable {M s : ℕ}

/-- The set `P` of the paper. -/
def IsPair (M s a b : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧
    if M < s then a + b + s ≤ 2 * M + 2
    else if min a b ≤ 2 * (M - s) + 2 then max a b ≤ s + min a b / 2
    else a + b ≤ s + 2 * (M - s) + 2

instance (M s a b : ℕ) : Decidable (IsPair M s a b) := by unfold IsPair; infer_instance

/-- Two windows at distance `w` have at most this many residues in common. -/
lemma card_inter_le [NeZero s] (hM : M < 2 * s) (w : ZMod (2 * s)) :
    (Finset.univ.filter fun u : ZMod (2 * s) => u.val ≤ M ∧ (u + w).val ≤ M).card
      ≤ (M + 1 - w.val) + (M + 1 + w.val - 2 * s) := by
  have hw : w.val < 2 * s := ZMod.val_lt w
  have hsub : (Finset.univ.filter fun u : ZMod (2 * s) => u.val ≤ M ∧ (u + w).val ≤ M) ⊆
      (Finset.range (M + 1 - w.val)).image (fun m : ℕ => (m : ZMod (2 * s))) ∪
        (Finset.Ico (2 * s - w.val) (M + 1)).image (fun m : ℕ => (m : ZMod (2 * s))) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨h1, h2⟩ := hu
    rw [ZMod.val_add] at h2
    have hu' : u.val < 2 * s := ZMod.val_lt u
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    by_cases hc : u.val + w.val < 2 * s
    · left
      rw [Nat.mod_eq_of_lt hc] at h2
      exact ⟨u.val, by omega, ZMod.natCast_zmod_val u⟩
    · right
      exact ⟨u.val, by omega, ZMod.natCast_zmod_val u⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
  rw [Finset.card_range, Nat.card_Ico]
  omega

lemma card_shift_le [NeZero s] (hM : M < 2 * s) (S : Finset (ZMod (2 * s))) (x w : ZMod (2 * s))
    (h : ∀ u ∈ S, (u + x).val ≤ M ∧ (u + x + w).val ≤ M) :
    S.card ≤ (M + 1 - w.val) + (M + 1 + w.val - 2 * s) := by
  refine le_trans ?_ (card_inter_le hM w)
  refine Finset.card_le_card_of_injOn (fun u => u + x) (fun u hu => ?_)
    (fun a _ b _ hab => add_right_cancel hab)
  simpa using h u hu

lemma mem_rowsA [NeZero s] {k : ℕ} {c : Fin (k + 1) → ZMod (2 * s)} {u : ZMod (2 * s)} :
    u ∈ rowsA M s c ↔ ∀ j, (u + c j).val ≤ M := by simp [rowsA]

lemma mem_rowsB [NeZero s] {k : ℕ} {c : Fin (k + 1) → ZMod (2 * s)} {u : ZMod (2 * s)} :
    u ∈ rowsB M s c ↔ ∀ j : Fin (k + 1),
      (u + c j + if (j : ℕ) % 2 = 1 then (s : ZMod (2 * s)) else 0).val ≤ M := by simp [rowsB]

/-- Antipodal residues allowed for one kind of row are allowed for the other kind. -/
lemma antipodal [NeZero s] (S R : Finset (ZMod (2 * s)))
    (h : ∀ u, u ∈ S → u + (s : ZMod (2 * s)) ∈ S → u ∈ R) : 2 * S.card ≤ R.card + 2 * s := by
  classical
  have hinj : Function.Injective (fun u : ZMod (2 * s) => u + (s : ZMod (2 * s))) :=
    fun a b hab => add_right_cancel hab
  have h1 := Finset.card_union_add_card_inter S (S.image fun u => u + (s : ZMod (2 * s)))
  rw [Finset.card_image_of_injective _ hinj] at h1
  have h2 : (S ∪ S.image fun u => u + (s : ZMod (2 * s))).card ≤ 2 * s := by
    refine (Finset.card_le_univ _).trans ?_
    rw [ZMod.card]
  have h3 : (S ∩ S.image fun u => u + (s : ZMod (2 * s))).card ≤ R.card := by
    refine Finset.card_le_card fun u hu => ?_
    rw [Finset.mem_inter, Finset.mem_image] at hu
    obtain ⟨hu1, v, hv, hvu⟩ := hu
    refine h u hu1 ?_
    have : u + (s : ZMod (2 * s)) = v := by
      rw [← hvu]
      linear_combination two_s_zero s
    rw [this]
    exact hv
  omega

lemma val_add_s [NeZero s] (w : ZMod (2 * s)) :
    (w + (s : ZMod (2 * s))).val = if w.val < s then w.val + s else w.val - s := by
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hw : w.val < 2 * s := ZMod.val_lt w
  have h1 : ((s : ℕ) : ZMod (2 * s)).val = s := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ZMod.val_add, h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · have : w.val + s = (w.val - s) + 2 * s := by omega
    rw [this, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

/-- Every attained pair of window sizes lies in `P` (first half of Lemma 3). -/
lemma attained_isPair [NeZero s] (h : 2 * M < 3 * s) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin (k + 1) → ZMod (2 * s)) (hA : 1 ≤ (rowsA M s c).card) (hB : 1 ≤ (rowsB M s c).card) :
    IsPair M s (rowsA M s c).card (rowsB M s c).card := by
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hM : M < 2 * s := by omega
  have h2 := two_s_zero s
  let j1 : Fin (k + 1) := ⟨1, by omega⟩
  have a1 := card_shift_le hM (rowsA M s c) (c 0) (c j1 - c 0) (by
    intro u hu
    rw [mem_rowsA] at hu
    refine ⟨hu 0, ?_⟩
    have e : u + c 0 + (c j1 - c 0) = u + c j1 := by ring
    rw [e]
    exact hu j1)
  have b1 := card_shift_le hM (rowsB M s c) (c 0) (c j1 - c 0 + s) (by
    intro u hu
    rw [mem_rowsB] at hu
    refine ⟨by simpa using hu 0, ?_⟩
    have e : u + c 0 + (c j1 - c 0 + (s : ZMod (2 * s))) = u + c j1 + s := by ring
    rw [e]
    simpa [j1] using hu j1)
  rw [val_add_s] at b1
  have hw : (c j1 - c 0).val < 2 * s := ZMod.val_lt _
  have c1 := antipodal (rowsB M s c) (rowsA M s c) (by
    intro u hu hu'
    rw [mem_rowsB] at hu hu'
    rw [mem_rowsA]
    intro j
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · simpa [hj] using hu j
    · have := hu' j
      simp only [hj, ite_true] at this
      have e : u + (s : ZMod (2 * s)) + c j + s = u + c j := by linear_combination h2
      rwa [e] at this)
  have c2 := antipodal (rowsA M s c) (rowsB M s c) (by
    intro u hu hu'
    rw [mem_rowsA] at hu hu'
    rw [mem_rowsB]
    intro j
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · simpa [hj] using hu j
    · have := hu' j
      simp only [hj, ite_true]
      have e : u + c j + (s : ZMod (2 * s)) = u + s + c j := by ring
      rwa [e])
  generalize (c j1 - c 0).val = w at *
  generalize (rowsA M s c).card = a at *
  generalize (rowsB M s c).card = b at *
  unfold IsPair
  refine ⟨hA, hB, ?_⟩
  split_ifs at b1 ⊢ <;> omega

end Pairs

/-! ## Theorem 3: the recurrence itself -/

section Recurrence

open Polynomial

/-- The shift of a sequence. -/
def shift : Module.End ℤ (ℕ → ℤ) where
  toFun u := fun n => u (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The polynomial `Q` applied to a sequence: `Q = Σ q_i X^i` gives `n ↦ Σ q_i u (n + i)`. -/
lemma aeval_shift_apply (Q : ℤ[X]) (u : ℕ → ℤ) (n : ℕ) :
    aeval shift Q u n = Q.sum fun i q => q * u (n + i) := by
  have hpow : ∀ (i : ℕ) (n : ℕ), (shift ^ i) u n = u (n + i) := by
    intro i
    induction i with
    | zero => intro n; rfl
    | succ i ih =>
      intro n
      rw [pow_succ']
      show (shift ^ i) u (n + 1) = _
      rw [ih]
      congr 1
      ring
  rw [aeval_def, eval₂_eq_sum]
  unfold Polynomial.sum
  rw [LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((algebraMap ℤ (Module.End ℤ (ℕ → ℤ))) (Q.coeff i) * shift ^ i) u n = Q.coeff i * u (n + i)
  rw [← hpow]
  simp [Module.algebraMap_end_apply]

/-- The pairs `(a, b)` of `P`. All of them satisfy `a, b ≤ 2 s`. -/
def pairSet (M s : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (2 * s)) ×ˢ (Finset.Icc 1 (2 * s))).filter fun p => IsPair M s p.1 p.2

/-- The products `a b`. -/
def prods (M s : ℕ) : Finset ℕ := (pairSet M s).image fun p => p.1 * p.2

/-- The product `p` arises only as `a a`. -/
def Single (M s p : ℕ) : Prop := ∀ q ∈ pairSet M s, q.1 * q.2 = p → q.1 = q.2

instance (M s p : ℕ) : Decidable (Single M s p) := by unfold Single; infer_instance

/-- The characteristic polynomial of Theorem 3. -/
noncomputable def chi (M s : ℕ) : ℤ[X] :=
  (∏ p ∈ (prods M s).filter (Single M s), (X - C (Nat.sqrt p : ℤ))) *
    ∏ p ∈ (prods M s).filter (fun p => ¬ Single M s p), (X ^ 2 - C (p : ℤ))

lemma chi_monic (M s : ℕ) : (chi M s).Monic := by
  unfold chi
  refine Monic.mul (monic_prod_of_monic _ _ fun p _ => monic_X_sub_C _)
    (monic_prod_of_monic _ _ fun p _ => monic_X_pow_sub_C _ (by norm_num))

lemma ann_of_dvd {P Q : ℤ[X]} {u : ℕ → ℤ} (h : P ∣ Q) (hP : aeval shift P u = 0) :
    aeval shift Q u = 0 := by
  obtain ⟨R, rfl⟩ := h
  rw [mul_comm, map_mul]
  change aeval shift R (aeval shift P u) = 0
  rw [hP, map_zero]

/-- The contribution of one pair of window sizes. -/
def term (a b : ℕ) : ℕ → ℤ := fun n => (a : ℤ) ^ ((n + 3) / 2) * (b : ℤ) ^ ((n + 2) / 2)

lemma term_ann (a b : ℕ) : aeval shift (X ^ 2 - C ((a * b : ℕ) : ℤ)) (term a b) = 0 := by
  funext n
  simp only [map_sub, map_pow, aeval_X, aeval_C, LinearMap.sub_apply, Pi.sub_apply, Pi.zero_apply]
  show term a b (n + 1 + 1) - ((a * b : ℕ) : ℤ) * term a b n = 0
  unfold term
  have h1 : (n + 1 + 1 + 3) / 2 = (n + 3) / 2 + 1 := by omega
  have h2 : (n + 1 + 1 + 2) / 2 = (n + 2) / 2 + 1 := by omega
  rw [h1, h2]
  push_cast
  ring

lemma term_ann_single (a : ℕ) : aeval shift (X - C (a : ℤ)) (term a a) = 0 := by
  funext n
  simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Pi.sub_apply, Pi.zero_apply]
  show term a a (n + 1) - (a : ℤ) * term a a n = 0
  unfold term
  rw [← pow_add, ← pow_add]
  have h1 : (n + 1 + 3) / 2 + (n + 1 + 2) / 2 = ((n + 3) / 2 + (n + 2) / 2) + 1 := by omega
  rw [h1]
  ring

lemma chi_ann_term {M s a b : ℕ} (h : (a, b) ∈ pairSet M s) : aeval shift (chi M s) (term a b) = 0 := by
  have hp : a * b ∈ prods M s := Finset.mem_image.2 ⟨(a, b), h, rfl⟩
  by_cases hs : Single M s (a * b)
  · have hab : a = b := hs (a, b) h rfl
    subst hab
    refine ann_of_dvd ?_ (term_ann_single a)
    unfold chi
    refine Dvd.dvd.mul_right ?_ _
    have hd := Finset.dvd_prod_of_mem (fun p : ℕ => (X - C (Nat.sqrt p : ℤ) : ℤ[X]))
      (Finset.mem_filter.2 ⟨hp, hs⟩)
    simpa [Nat.sqrt_eq] using hd
  · refine ann_of_dvd ?_ (term_ann a b)
    unfold chi
    refine Dvd.dvd.mul_left ?_ _
    exact Finset.dvd_prod_of_mem (fun p : ℕ => (X ^ 2 - C (p : ℤ) : ℤ[X]))
      (Finset.mem_filter.2 ⟨hp, hs⟩)

/-- **Theorem 3 (the recurrence).** If `2 M < 3 s`, the recurrence with characteristic polynomial
`chi M s` holds for every width `k ≥ 1`. -/
theorem chi_annihilates {M s : ℕ} (h : 2 * M < 3 * s) (k : ℕ) (hk : 1 ≤ k) :
    aeval shift (chi M s) (fun n => (T M s (n + 1) k : ℤ)) = 0 := by
  classical
  haveI : NeZero s := ⟨by omega⟩
  have e : (fun n => (T M s (n + 1) k : ℤ)) = ∑ c : Fin (k + 1) → ZMod (2 * s),
      if c 0 = 0 then term (rowsA M s c).card (rowsB M s c).card else 0 := by
    funext n
    rw [T_formula_normalised h (n + 1) k (by omega), Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c 0 = 0
    · simp only [hc, ite_true]
      rfl
    · simp [hc]
  rw [e, map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with hc
  · by_cases hA : (rowsA M s c).card = 0
    · have : term (rowsA M s c).card (rowsB M s c).card = 0 := by
        funext n
        have : (n + 3) / 2 ≠ 0 := by omega
        simp [term, hA, this]
      rw [this, map_zero]
    · by_cases hB : (rowsB M s c).card = 0
      · have : term (rowsA M s c).card (rowsB M s c).card = 0 := by
          funext n
          have : (n + 2) / 2 ≠ 0 := by omega
          simp [term, hB]
        rw [this, map_zero]
      · refine chi_ann_term ?_
        have hle : ∀ S : Finset (ZMod (2 * s)), S.card ≤ 2 * s := fun S => by
          simpa [ZMod.card] using Finset.card_le_univ S
        simp only [pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, hle _⟩, ⟨by omega, hle _⟩⟩,
          attained_isPair h hk c (by omega) (by omega)⟩
  · exact map_zero _

/-- The same, written out: `Σ_i χ_i T (n + i) k = 0` for all `n ≥ 1`, `k ≥ 1`. -/
theorem chi_recurrence {M s : ℕ} (h : 2 * M < 3 * s) (n k : ℕ) (hk : 1 ≤ k) :
    ((chi M s).sum fun i q => q * (T M s (n + i + 1) k : ℤ)) = 0 := by
  have := congrFun (chi_annihilates h k hk) n
  rw [aeval_shift_apply] at this
  exact this

/-- Hardin's table A234227 (`M = 4`, `s = 3`): the common recurrence, of order 16. -/
theorem chi_A234227 : chi 4 3 = (X - C 1) * (X - C 2) * (X - C 3) * (X - C 4) *
    (X ^ 2 - C 2) * (X ^ 2 - C 3) * (X ^ 2 - C 6) * (X ^ 2 - C 8) * (X ^ 2 - C 12) * (X ^ 2 - C 20) := by
  have h1 : (prods 4 3).filter (Single 4 3) = {1, 4, 9, 16} := by decide +kernel
  have h2 : (prods 4 3).filter (fun p => ¬ Single 4 3 p) = {2, 3, 6, 8, 12, 20} := by decide +kernel
  have s1 : Nat.sqrt 1 = 1 := by norm_num
  have s4 : Nat.sqrt 4 = 2 := by norm_num
  have s9 : Nat.sqrt 9 = 3 := by norm_num
  have s16 : Nat.sqrt 16 = 4 := by norm_num
  unfold chi
  rw [h1, h2]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton, s1, s4, s9, s16]
  push_cast
  ring

/-- The length of the recurrence. -/
theorem chi_natDegree (M s : ℕ) : (chi M s).natDegree
    = ((prods M s).filter (Single M s)).card + 2 * ((prods M s).filter fun p => ¬ Single M s p).card := by
  unfold chi
  rw [Monic.natDegree_mul (monic_prod_of_monic _ _ fun p _ => monic_X_sub_C _)
      (monic_prod_of_monic _ _ fun p _ => monic_X_pow_sub_C _ (by norm_num)),
    natDegree_prod_of_monic _ _ fun p _ => monic_X_sub_C _,
    natDegree_prod_of_monic _ _ fun p _ => monic_X_pow_sub_C _ (by norm_num)]
  simp only [natDegree_X_sub_C, natDegree_X_pow_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  ring

/-- The lengths that Hardin found by experiment. -/
theorem hardin_orders :
    (chi 4 3).natDegree = 16 ∧ (chi 4 4).natDegree = 14 ∧ (chi 5 5).natDegree = 18 ∧
    (chi 6 5).natDegree = 29 ∧ (chi 7 7).natDegree = 30 ∧ (chi 3 4).natDegree = 6 := by
  simp only [chi_natDegree]
  decide +kernel

end Recurrence

/-! ## Sanity checks of the definitions, by counting all arrays -/

/-- There are 8 arrays of size `2 x 2` with entries `0..1` and difference `1`. -/
theorem T_1_1_1_1 : T 1 1 1 1 = 8 := by
  unfold T
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- `T(1,1) = 104` in Hardin's table A234227. -/
theorem T_4_3_1_1 : T 4 3 1 1 = 104 := by
  unfold T
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- `T(1,1) = 70` in Hardin's table A234564. -/
theorem T_4_4_1_1 : T 4 4 1 1 = 70 := by
  unfold T
  rw [Nat.card_eq_fintype_card]
  decide +kernel

end ConstantStress

#print axioms ConstantStress.cutoff
#print axioms ConstantStress.cutoff_complex
#print axioms ConstantStress.cutoff_tilted
#print axioms ConstantStress.T_formula
#print axioms ConstantStress.chi_recurrence
#print axioms ConstantStress.chi_monic
#print axioms ConstantStress.chi_A234227
#print axioms ConstantStress.hardin_orders
