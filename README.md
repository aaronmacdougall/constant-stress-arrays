# When does one recurrence count constant-stress arrays at every width?

Aaron MacDougall, 30 December 2026

## The question

Fill an $`(n+1)\times(k+1)`$ grid with whole numbers from $`0`$ to $`M`$ so that in every $`2\times2`$ block

```math
\begin{matrix}a&b\\c&d\end{matrix}\qquad |(a+d)-(b+c)|=s .
```

Let $`T(n,k)=T_{M,s}(n,k)`$ be the number of ways. Between December 2013 and January 2014 R. H. Hardin added many of these tables to the OEIS under the name "constant-stress tilings". For some pairs $`(M,s)`$ he noticed that a single recurrence appeared to work for every column of the table, however wide. His entry for entries $`0..4`$ and difference $`3`$ ([A234227](https://oeis.org/A234227)) says that "apparently the same order 16 recurrence works for all rows and columns". For other pairs, such as entries $`0..2`$ and difference $`1`$, no such recurrence showed up.

A claim about every width cannot be settled by computing. This note says exactly when one recurrence works for all widths, and writes it down explicitly for all $`2M<3s`$.

He also listed "tilted" versions, in which horizontally or vertically adjacent entries must differ. Write $`T^{*}(n,k)`$ for that count.

## Results

"One recurrence for all widths" means a fixed linear recurrence with constant coefficients that the sequence $`n\mapsto T(n,k)`$ satisfies for every $`k\ge1`$. The table is symmetric, so the same recurrence then works for rows.

**Theorem 1 (the cutoff).** Let $`M,s\ge1`$.

- $`T_{M,s}`$ has one recurrence for all widths **if and only if $`M<2s`$**.
- $`T^{*}_{M,s}`$ has one recurrence for all widths if and only if $`M<2s`$ or $`(M,s)`$ is $`(2,1)`$ or $`(3,1)`$.

If $`M<2s`$ then $`T(n,k)\le(2s)^{n+k+1}`$. If $`M\ge2s`$ then $`T(n,k)\ge2^{\lfloor (n+1)/2\rfloor\lfloor (k+1)/2\rfloor}`$.

**Theorem 2 (a formula).** Let $`2M<3s`$, $`N=n+1`$, $`K=k+1`$ and $`I=\{0,\dots,M\}\subset\mathbb Z/2s`$. Then

```math
T(n,k)=\frac1{2s}\sum_{c\in(\mathbb Z/2s)^K}A(c)^{\lceil N/2\rceil}\,B(c)^{\lfloor N/2\rfloor},
```

where $`A(c)`$ is the number of $`r\in\mathbb Z/2s`$ with $`r+c_j\in I`$ for all $`j`$, and $`B(c)`$ is the number of $`r`$ with $`r+c_j\in I`$ for even $`j`$ and $`r+c_j+s\in I`$ for odd $`j`$ (columns are numbered $`0,\dots,k`$).

**Theorem 3 (the recurrence itself).** Let $`s\ge2`$ and $`s/2\le M<3s/2`$, and put $`e=M-s`$. Let $`P`$ be the set of pairs $`(a,b)`$ of positive integers such that

- if $`M<s`$: $`\;a+b\le 2M+2-s`$;
- if $`M\ge s`$: $`\;\max(a,b)\le s+\lfloor\min(a,b)/2\rfloor`$ when $`\min(a,b)\le2e+2`$, and $`\;a+b\le s+2e+2`$ when $`\min(a,b)>2e+2`$.

Let $`\Pi=\{ab:(a,b)\in P\}`$, and let $`\Pi_1\subset\Pi`$ be the squares $`p`$ whose only representation $`p=ab`$ with $`(a,b)\in P`$ is $`a=b=\sqrt p`$. Then for every $`k\ge1`$ the sequence $`n\mapsto T(n,k)`$ satisfies the recurrence with characteristic polynomial

```math
\chi_{M,s}(x)=\prod_{p\in\Pi_1}(x-\sqrt p)\prod_{p\in\Pi\setminus\Pi_1}(x^2-p).
```

It is the shortest possible recurrence for that column whenever $`k\ge2`$ (if $`M\le s`$) or $`k\ge4`$ (if $`M>s`$).

(For $`s=1`$ the only case is $`M=1`$, where $`T(n,k)=2^{n+k+1}`$. For $`M<s/2`$ there are no arrays at all.)

**Example.** For A234227, $`M=4`$ and $`s=3`$, so $`e=1`$ and

```math
\chi_{4,3}(x)=(x-1)(x-2)(x-3)(x-4)(x^2-2)(x^2-3)(x^2-6)(x^2-8)(x^2-12)(x^2-20),
```

which has degree 16, as Hardin observed.

### Lengths of the common recurrence

| | $`M=s-2`$ | $`M=s-1`$ | $`M=s`$ | $`M=s+1`$ | $`M=s+2`$ | $`M=s+3`$ |
|---|---|---|---|---|---|---|
| $`s=3`$ | – | 3 | 10 | **16** (A234227) | | |
| $`s=4`$ | 1 | **6** (A235289) | **14** (A234564) | 23 | | |
| $`s=5`$ | 3 | 9 | **18** (A234681) | **29** (A234690) | 39 | |
| $`s=6`$ | 6 | 14 | 23 | 36 | 49 | |
| $`s=7`$ | 9 | 18 | **30** (A234728) | 43 | 57 | 71 |

Bold entries agree with the lengths Hardin found by experiment. Factored polynomials for more cases are printed by `python3 verify.py --tables`.

## What was already known

- Hardin's entries give the recurrences as empirical observations. The live OEIS pages of A234227 and A234564 contained no proof on 30 December 2026.
- Haobo Ma and Wenlin Zhang, *Hardin's recurrences for constant-stress arrays* ([10.5281/zenodo.24660343](https://doi.org/10.5281/zenodo.24660343)) and *Hardin's alphabet comparisons and sharp recurrences for constant-stress arrays* ([10.5281/zenodo.24667235](https://doi.org/10.5281/zenodo.24667235)), both November 2026, treat tables with $`M<s`$ (A235280, A235281, A235310, A235319 and others). They have priority for that range; the case $`M<s`$ is included here for completeness. Their recurrence lengths 9, 14 and 18 agree with Theorem 3. Only the abstracts of these two papers were read for this note.
- Three more Zenodo records from December 2026 (24798622, 24700829, 24700813) announced recurrences for individual tables, including A234227, A234681, A234690, A234728 and A235186. The first of them used the observation that $`2M<3s`$ turns the block condition into a congruence, which is also the starting point here. Zenodo removed all three on 18 December 2026, and only excerpts of their abstracts were available for this note.

No earlier statement was found of the cutoff in Theorem 1, or of the root description in Theorem 3 for general $`M\ge s`$. That is the outcome of a search, not a guarantee.

Theorem 3 proves Hardin's remarks about all rows and columns for A234227, A234564, A234681, A234690 and A234728 in one go. For the tilted tables A235098 and A235186, Theorem 1 proves that a common recurrence exists. The lengths 23 and 27 that Hardin gives for them were confirmed only by computation, at widths $`k=4`$ and $`k=5`$.

## Proofs

Rows are numbered $`i=0,\dots,N-1`$ and columns $`j=0,\dots,K-1`$, with $`N=n+1\ge2`$ and $`K=k+1\ge2`$. For an array $`(a_{ij})`$ put $`D_{ij}=a_{ij}+a_{i+1,j+1}-a_{i,j+1}-a_{i+1,j}`$. The condition is $`|D_{ij}|=s`$ for every block.

### 1. Passing to residues

**Lemma 1.** All $`D_{ij}\equiv s\pmod{2s}`$ if and only if there are $`r_i,c_j\in\mathbb Z/2s`$ with

```math
a_{ij}\equiv r_i+c_j+s\,ij\pmod{2s}.\tag{1}
```

If so, there are exactly $`2s`$ choices of $`(r,c)`$.

*Proof.* The array $`s\,ij`$ has $`D=s`$ in every block, because $`ij+(i+1)(j+1)-i(j+1)-(i+1)j=1`$. So all $`D_{ij}\equiv s`$ exactly when $`a_{ij}-s\,ij`$ has $`D\equiv0`$ in every block, that is, when it has the form $`r_i+c_j`$. The pair $`(r,c)`$ is determined up to $`(r+x,c-x)`$ with $`x\in\mathbb Z/2s`$. ∎

If $`M<2s`$, the entries $`0..M`$ are distinct modulo $`2s`$, so the array is determined by $`(r,c)`$. In particular $`T(n,k)\le(2s)^{N+K}/2s=(2s)^{n+k+1}`$.

### 2. Proof of Theorem 2

Let $`2M<3s`$. Since $`|D_{ij}|\le2M<3s`$, the condition $`|D_{ij}|=s`$ is the same as $`D_{ij}\equiv s\pmod{2s}`$. Also $`M<2s`$. So the arrays correspond to the pairs $`(r,c)`$ for which every residue in (1) lies in $`I`$, each array arising $`2s`$ times.

Fix $`c`$. Since $`s\,ij\equiv s`$ when $`i,j`$ are both odd and $`s\,ij\equiv0`$ otherwise, $`r_i`$ has $`A(c)`$ possible values when $`i`$ is even and $`B(c)`$ when $`i`$ is odd, independently of the other rows. There are $`\lceil N/2\rceil`$ even rows and $`\lfloor N/2\rfloor`$ odd rows. ∎

### 3. Proof of Theorem 3

Let $`W_k(a,b)`$ be the number of $`c\in(\mathbb Z/2s)^K`$ with $`A(c)=a`$, $`B(c)=b`$. Because $`N\ge2`$, both exponents in Theorem 2 are at least $`1`$, so only pairs with $`a,b\ge1`$ matter. Call such a pair *attained* at width $`k`$ if $`W_k(a,b)>0`$.

**Lemma 2.** Let $`\Pi(k)`$ be the set of products $`ab`$ of attained pairs, and $`\Pi_1(k)`$ those products $`p`$ for which every attained pair with $`ab=p`$ has $`a=b`$. The shortest recurrence of $`n\mapsto T(n,k)`$ has characteristic polynomial $`\prod_{p\in\Pi_1(k)}(x-\sqrt p)\prod_{p\in\Pi(k)\setminus\Pi_1(k)}(x^2-p)`$.

*Proof.* Adding $`s`$ to $`c_j`$ for all odd $`j`$ exchanges $`A(c)`$ and $`B(c)`$, so $`W_k(a,b)=W_k(b,a)`$. For a product $`p`$ put $`U=\sum_{ab=p}W_k(a,b)`$ and $`V=\sum_{ab=p}W_k(a,b)\,a=\sum_{ab=p}W_k(a,b)\frac{a+b}2`$. The terms of Theorem 2 with $`ab=p`$ add up to $`Up^{N/2}`$ for even $`N`$ and to $`Vp^{(N-1)/2}`$ for odd $`N`$. That equals $`\alpha\sqrt p^{\,N}+\beta(-\sqrt p)^N`$ with $`\alpha+\beta=U`$ and $`\alpha-\beta=V/\sqrt p`$. Here $`U,V>0`$, so $`\alpha>0`$. By the inequality between arithmetic and geometric means $`V\ge\sqrt p\,U`$, with equality exactly when $`a=b`$ in every attained pair with product $`p`$. So $`\beta=0`$ exactly when $`p\in\Pi_1(k)`$. The numbers $`\pm\sqrt p`$ for different $`p`$ are distinct and nonzero, and a sum of exponentials with distinct nonzero bases and nonzero coefficients has the product of the corresponding linear factors as its shortest recurrence. ∎

Since $`P`$ is symmetric, Theorem 3 follows from Lemma 2 and this statement:

**Lemma 3.** Every attained pair lies in $`P`$. Every pair in $`P`$ is attained when $`k\ge2`$ (if $`M\le s`$) or $`k\ge4`$ (if $`M>s`$).

Indeed, for every $`k`$ the roots given by Lemma 2 are then among the roots of $`\chi_{M,s}`$ (if $`p\in\Pi_1`$ is attained at all, it is attained only by $`a=b`$), and for the stated $`k`$ they are the same.

The rest of this section proves Lemma 3. Put $`L=M+1`$ and $`q=2s-L=2s-M-1`$. An *arc* is a set of consecutive residues modulo $`2s`$, and $`[x,y)`$ denotes the arc $`\{x,\dots,y-1\}`$. The residues $`r`$ with $`r+c_j\notin I`$ form an arc of length $`q`$, and every arc of length $`q`$ occurs for exactly one $`c_j`$. So choosing $`c`$ means choosing an arc of length $`q`$ for each column. Let $`E`$ be the union of the arcs of the $`\lceil K/2\rceil`$ even columns, and $`O`$ the union of those of the $`\lfloor K/2\rfloor`$ odd columns. Then

```math
a=2s-|E\cup O|,\qquad b=2s-|E\cup(O+s)|.\tag{2}
```

Both kinds of column exist because $`K\ge2`$. Exchanging $`E`$ and $`O`$ does not change (2), since $`|O\cup(E+s)|=|(O+s)\cup E|`$. Replacing $`O`$ by $`O+s`$ exchanges $`a`$ and $`b`$. An arc may be used for several columns, so a pair that is attained with at most $`x`$ arcs in $`E`$ and at most $`y`$ in $`O`$ is attained whenever there are at least $`x`$ even and $`y`$ odd columns.

#### 3a. The case $`M<s`$

Here $`L\le s`$. Use the complementary arcs of length $`L`$, the allowed ones. Take one even column and one odd column, and let $`y\in[0,s]`$ be the circular distance between the starts of their allowed arcs. The arcs meet in $`\max(0,L-y)`$ residues. After a shift of one of them by $`s`$ they meet in $`\max(0,L-(s-y))`$. If $`a,b\ge1`$ then both are positive, and $`a+b\le2L-s=2M+2-s`$. So $`(a,b)\in P`$.

Conversely let $`a,b\ge1`$ and $`\delta=2L-s-a-b\ge0`$. Let two even columns allow $`[0,L)`$ and $`[\delta,L+\delta)`$, and one odd column $`[L-a,2L-a)`$. Since $`L\le s`$ and $`b\ge1`$ we have $`\delta\le L-a`$ and $`a\le L`$. The even columns together allow $`[\delta,L)`$. Even rows are left with $`[\delta,L)\cap[L-a,2L-a)=[L-a,L)`$, which has $`a`$ elements. Odd rows are left with $`[\delta,L)\cap[L-a-s,2L-a-s)=[\delta,2L-a-s)`$, which has $`b`$ elements. So $`(a,b)`$ is attained when $`K\ge3`$.

#### 3b. The case $`M\ge s`$: attained pairs lie in $`P`$

Now $`0\le e<s/2`$ and $`q=s-1-e`$, so $`q\le s-1`$ and $`2q\ge s-1`$. Let $`(a,b)`$ be attained and $`R_0,R_1`$ the complements of $`E\cup O`$ and $`E\cup(O+s)`$, so $`|R_0|=a`$ and $`|R_1|=b`$.

*(i) $`b\le s+\lfloor a/2\rfloor`$.* There are $`s`$ antipodal pairs $`\{r,r+s\}`$, so at least $`b-s`$ of them lie entirely in $`R_1`$. If $`r,r+s\in R_1`$, then neither is in $`E`$, and neither is in $`O+s`$, so neither $`r+s`$ nor $`r`$ is in $`O`$. So $`r,r+s\in R_0`$. Therefore $`a\ge2(b-s)`$. By symmetry $`a\le s+\lfloor b/2\rfloor`$.

*(ii) If $`a,b>2e+2`$ then $`a+b\le s+2e+2`$.* Take one arc $`U`$ of $`E`$ and one arc $`V`$ of $`O`$, with starts at circular distance $`y\in[0,s]`$. As $`q<s`$, $`|U\cap V|=\max(0,q-y)`$ and $`|U\cap(V+s)|=\max(0,q-s+y)`$. So

```math
a\le2s-2q+\max(0,q-y),\qquad b\le2s-2q+\max(0,q-s+y),
```

and $`2s-2q=2e+2`$. If $`a,b>2e+2`$ then both maxima are positive, and $`a+b\le4e+4+2q-s=s+2e+2`$.

These two facts say that $`(a,b)\in P`$.

#### 3c. The case $`M\ge s`$: pairs in $`P`$ are attained

An arc of length $`\ell`$ with $`q\le\ell\le mq`$ is a union of $`m`$ arcs of length $`q`$. We show that every $`(a,b)\in P`$ with $`a\le b`$ is attained with at most 3 arcs in $`E`$ and 2 in $`O`$, which is possible once $`K\ge5`$. The pairs with $`a>b`$ follow by replacing $`O`$ with $`O+s`$. Note that $`s\ge2`$ gives $`q\ge1`$.

**Case 1: $`b\ge s`$.** Then $`a\le2e+2`$, since otherwise $`b\le s+2e+2-a<s`$. Let $`u=s-\lceil a/2\rceil`$, $`v=s-\lfloor a/2\rfloor`$ and $`w=b-a`$. Then $`u+v=2s-a`$ and $`u\ge s-e-1=q`$. From $`s\le b\le s+\lfloor a/2\rfloor`$ we get $`\max(0,s-a)\le w\le u`$. For $`0\le\tau\le\lceil a/2\rceil`$ let $`E=[0,u)`$ and $`O=[s-\tau,s-\tau+v)`$. They are disjoint, because $`s-\tau\ge u`$ and $`s-\tau+v\le2s`$. So $`2s-|E\cup O|=a`$. Further $`O+s=[-\tau,v-\tau)`$ meets $`E`$ in $`\min(u,\max(0,v-\tau))`$ residues. This is $`u`$ for $`\tau=0`$ and $`\max(0,s-a)`$ for $`\tau=\lceil a/2\rceil`$, and it changes by at most $`1`$ from each $`\tau`$ to the next. So some $`\tau`$ gives $`w`$, and then $`2s-|E\cup(O+s)|=a+w=b`$. If $`a\ge2`$ then $`u,v\le s-1\le2q`$ and two arcs suffice for each. If $`a=1`$ then $`v=s\le3q`$ and $`u=s-1\le2q`$, and we exchange $`E`$ and $`O`$. (Here $`s\le3q`$ follows from $`2q\ge s-1`$ if $`s\ge3`$, and for $`s=2`$ we have $`e=0`$, $`q=1`$.)

**Case 2: $`b<s`$, $`a\le e+1`$, $`b\ge2s-3q`$.** Let $`E=[b,2s)`$, of length $`2s-b\in[q,3q]`$, and $`O=[a,s)`$, of length $`s-a\in[q,2q]`$. Then $`R_0=[0,a)`$. Since $`a+s\ge b`$, $`O+s=[a+s,2s)\subset E`$ and $`R_1=[0,b)`$.

**Case 3: $`b<s`$, $`a\ge e+2`$.** Then $`a+b\le s+2e+2`$: this is the condition for membership in $`P`$ if $`a>2e+2`$, and is clear from $`b<s`$ if $`a\le2e+2`$. Let $`z=a+b-e-1`$, $`E=[z,2s)`$ and $`O=[a,a+q)`$. The length $`2s-z`$ is at least $`2s-(s+e+1)=q`$. It is at most $`3q`$, because $`z\ge e+3=s-q+2\ge2s-3q`$. From $`b\ge e+2`$ and $`b<s=q+e+1`$ we get $`a\le z\le a+q`$, so $`R_0=[0,a)`$. Next, $`O+s`$ is the union of $`[a+s,2s)`$, which lies in $`E`$ since $`z\le a+s`$, and $`[0,a+q-s)=[0,a-e-1)`$. So $`R_1=[a-e-1,z)`$, which has $`b`$ elements.

**Case 4: $`b<s`$, $`a\le e+1`$, $`b<2s-3q`$, and either $`a\ge2`$ or $`2q\ge s`$.** Let $`z=2s-3q`$, $`E=[z,2s)`$ and $`O=[a,a+q)\cup[b+s,b+s+q)`$. We have $`z\le s+1`$ from $`2q\ge s-1`$. Also $`a+q\ge z`$, that is $`a\ge2s-4q`$, because $`2s-4q\le2`$, and $`2s-4q\le0`$ if $`2q\ge s`$. Since $`b\ge a`$, also $`b+q\ge z`$. Finally $`a\le b\le z-1\le s-q`$. So the arcs $`[a+s,a+s+q)`$ and $`[b+s,b+s+q)`$ lie in $`[z,2s)=E`$. Then $`R_0=[0,z)\setminus[a,a+q)=[0,a)`$ and $`R_1=[0,z)\setminus[b,b+q)=[0,b)`$.

**Case 5: the rest, $`a=1`$, $`2q=s-1`$, $`b<2s-3q`$.** Then $`s=2q+1`$, $`2s=4q+2`$ and $`1\le b\le q+1`$.

- If $`b=1`$, let $`E=[0,q)\cup[1,q+1)\cup[s,s+q)`$ and $`O=[q+1,2q+1)\cup[3q+2,4q+2)`$. Then $`O+s=O`$, and $`E\cup O`$ misses only $`3q+1`$.
- If $`b\ge2`$, let $`E=[0,q)\cup[b-1,b-1+q)\cup[s,s+q)`$ and $`O=[b-1+q,b-1+2q)\cup[s+q,s+2q)`$. Then $`E\cup O=[0,4q+1)`$ misses one residue. And $`O+s=[3q+b,4q+b)\cup[q,2q)`$, so $`E\cup(O+s)`$ misses exactly $`2q`$ and the $`b-1`$ residues of $`[3q+1,3q+b)`$.

This proves the case $`M>s`$ of Lemma 3.

**The case $`M=s`$ with $`K\ge3`$.** Now $`e=0`$ and $`q=s-1`$, and we need at most 2 arcs in $`E`$ and 1 in $`O`$. In Case 1, $`a\le2`$ and $`u=s-1=q`$ is one arc, while $`v\le s\le2q`$ is two. Exchange $`E`$ and $`O`$. In Case 2, $`a=1`$, $`O`$ has length $`s-1=q`$, and $`E`$ has length $`2s-b\le2q`$ if $`b\ge2`$. In Case 3, $`O`$ is one arc and $`2s-z=2s-a-b+1\le2q`$. For $`a=b=1`$ take $`E=[0,s-1)\cup[s,2s-1)`$ and $`O=[s-1,2s-2)`$. Then $`E\cup O`$ misses only $`2s-1`$ and $`E\cup(O+s)`$ misses only $`s-1`$. This completes the proof of Lemma 3 and of Theorem 3. ∎

### 4. Proof of Theorem 1

**One recurrence exists if $`M<2s`$.** By Section 1 an array is given by residues $`(r,c)`$, each array $`2s`$ times. Fix $`c`$. Whether the entries of rows $`i,i+1`$ are allowed, meaning that they lie in $`I`$, that $`|D_{ij}|=s`$ for all $`j`$ and, for $`T^{*}`$, that adjacent entries differ, depends only on $`r_i`$, $`r_{i+1}`$ and the parity of $`i`$. So there are two $`2s\times2s`$ matrices $`X(c),Y(c)`$ with entries $`0,1`$ such that the number of valid $`r`$ is the sum of the entries of the product $`XYXY\cdots`$ with $`n`$ factors. With $`Z=\begin{pmatrix}0&X\\Y&0\end{pmatrix}`$, this is $`(\mathbf 1,\mathbf 0)^{\mathsf T}Z^n(\mathbf 1,\mathbf 1)`$. By the Cayley-Hamilton theorem it satisfies the recurrence given by the characteristic polynomial of $`Z`$.

There are only finitely many pairs of $`0,1`$ matrices of size $`2s`$, a number that does not depend on $`k`$. Let $`Q`$ be the least common multiple of the characteristic polynomials of all the matrices $`Z`$ they give. For every $`k`$, $`T(n,k)`$ is a linear combination, with coefficients that do not depend on $`n`$, of sequences satisfying the recurrence of $`Q`$. So it satisfies that recurrence too.

**No recurrence exists if $`M\ge2s`$.** Consider arrays of this form, with rows and columns numbered from $`0`$:

| | value |
|---|---|
| $`i`$ and $`j`$ both odd | $`0`$ or $`2s`$, chosen freely for each cell |
| $`i`$ odd, $`j`$ even | $`s`$ |
| $`i`$ even, $`j`$ odd | $`0`$ |
| $`i`$ and $`j`$ both even | $`0`$ |

Every $`2\times2`$ block has exactly one cell with $`i,j`$ both odd, and $`D=\pm(x+0-s-0)=\pm s`$ for $`x\in\{0,2s\}`$. So all these arrays are valid and $`T(n,k)\ge2^{\lfloor N/2\rfloor\lfloor K/2\rfloor}`$. Suppose one recurrence held for all $`k`$, and let $`\rho\geq 1`$ be at least the absolute value of all its roots. Then for each $`k`$ there would be a constant $`C_k`$ and a fixed $`d`$ with $`T(n,k)\le C_kn^d\rho^n`$. For $`k`$ with $`2^{\lfloor (k+1)/2\rfloor/2}>\rho`$ this contradicts the lower bound as $`n\to\infty`$.

**The tilted version for $`M\ge2s`$.** The same argument works as soon as there are values $`x_0\ne x_1`$ for the free cells and fixed values $`y,z,t`$ for the cells with ($`i`$ odd, $`j`$ even), ($`i`$ even, $`j`$ odd), ($`i`$, $`j`$ even) such that $`x_0+t-y-z=-s`$, $`x_1+t-y-z=s`$, and $`x_0,x_1,t`$ all differ from $`y`$ and $`z`$.

- If $`s\ge2`$, take $`x_0=0`$, $`x_1=2s`$, $`y=z=s+1`$, $`t=s+2`$. All are at most $`2s`$.
- If $`s=1`$ and $`M\ge4`$, take $`x_0=1`$, $`x_1=3`$, $`y=0`$, $`z=4`$, $`t=2`$.

There remain $`(M,s)=(2,1)`$ and $`(3,1)`$. Consider a block with rows $`a,b`$ and $`c,d`$ in a tilted array with $`s=1`$. Each of $`a,d`$ is adjacent to each of $`b,c`$, so $`\{a,d\}`$ and $`\{b,c\}`$ are disjoint.

- If $`a=d`$ and $`b=c`$, then $`D`$ is even, which is impossible.
- If $`a\ne d`$ and $`b\ne c`$, then four different values occur. So $`M=3`$, their sum is $`6`$, and $`D\equiv6\pmod2`$ is even, which is impossible.
- So exactly one diagonal is constant, with value $`x`$, and the other holds two different values $`y,z\ne x`$ with $`y+z=2x\pm1`$. For $`M=2`$ we would need $`y+z=3-x`$, so $`3-3x=\pm1`$, which is impossible. For $`M=3`$, checking $`x=0,1,2,3`$ leaves only $`x\in\{1,2\}`$ and $`\{y,z\}=\{0,3\}`$.

So $`T^{*}_{2,1}=0`$. For $`M=3`$, split the cells by the parity of $`i+j`$. Two blocks that share an edge share a cell of each class, so throughout the array one class carries the values $`1,2`$ and the other $`0,3`$. Each class is connected by diagonal steps. In the first class a diagonal step keeps the value, so the class is constant: 2 ways. In the second a diagonal step changes $`0`$ to $`3`$ and back, so the class is determined by the parity of the row: 2 ways. With the choice of class this gives $`T^{*}_{3,1}(n,k)=8`$ for all $`n,k`$. In both cases one recurrence works for all widths. ∎

## Checks

`python3 verify.py` uses only the Python standard library and takes under a minute. It counts arrays directly from the definition, by two separately written programs, and compares them with everything above:

- Theorem 2 against direct counts (1,197 values) and against 36 terms published by Hardin;
- the attained pairs of Lemma 3 for all $`s\le10`$, and the constructions of Cases 1 to 5 for all $`s\le40`$;
- the length of the shortest recurrence, measured from the numbers, for six of Hardin's tables;
- the recurrence of Theorem 3 at widths $`k=1,\dots,6`$ for all $`s\le7`$;
- the residue description for $`M<2s`$, plain and tilted, against direct counts (720 values);
- the lower bound for $`M\ge2s`$, and the exceptional cases $`(2,1)`$ and $`(3,1)`$.

These checks support the proofs and do not replace them.

## Formal verification

The file [`lean/ConstantStress.lean`](lean/ConstantStress.lean) contains proofs of the main results that the proof checker Lean 4 (version 4.37.1, with Mathlib) accepts. It has no `sorry`, and it uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| Result | Name in the file |
|---|---|
| Theorem 1, one recurrence for all widths if and only if $`M<2s`$ | `cutoff`, and `cutoff_complex` for complex coefficients |
| Theorem 1 for tilted arrays, with the exceptions $`(2,1)`$ and $`(3,1)`$ | `cutoff_tilted` |
| Theorem 2, the formula | `T_formula` |
| Theorem 3, the recurrence $`\chi_{M,s}`$ holds for every width | `chi_recurrence` |
| The recurrence of order 16 for A234227 | `chi_A234227` |
| The lengths 16, 14, 18, 29, 30 and 6 found by Hardin | `hardin_orders` |

Not formalised: the statement in Theorem 3 that $`\chi_{M,s}`$ is the *shortest* recurrence, which rests on the proof above, and the upper bound for $`T(n,k)`$ in Theorem 1.

To check it yourself, install [Lean](https://lean-lang.org) and run `lake exe cache get && lake build` in the folder `lean`.

## Open

For $`3s/2\le M<2s`$ Theorem 1 gives one recurrence for all widths, but blocks with $`D=\pm3s`$ have to be excluded and the simple formula of Theorem 2 fails. An explicit description of the roots there, and for the tilted version, would complete the picture.

## Status

The main results are checked by Lean as described above. The note has not yet been reviewed by a mathematician.
