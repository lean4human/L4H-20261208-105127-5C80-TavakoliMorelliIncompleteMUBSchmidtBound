# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tavakoli–Morelli Conjecture 3 on the Schmidt Number Bound for Incomplete Mutually Unbiased Bases

## Original statement

    Does the following bound hold for every choice of the two measurement families and every bipartite state of Schmidt number at most $r$ under the assumptions below?
    
    $$
    \|Q_m\|_{\mathrm{tr}}\le 1+\frac{(m-1)r}{d}.
    $$

## Source or original work

    Armin Tavakoli and Simon Morelli, Enhanced Schmidt number criteria based on correlation trace norms, arXiv:2402.09972v2 (17 December 2024), Phys. Rev. A 110, 062417 (2024), DOI 10.1103/PhysRevA.110.062417. §V.B, p. 7, Conjecture 3, equation (54).

## Definitions and assumptions

    Let $d,m,r$ be integers with $d\ge 1$, $1\le m<d+1$, and $1\le r\le d$. Both local Hilbert spaces are $\mathbb C^d$. Choose independently two families of $m$ orthonormal bases, $\{g_a^\ell\}_{a=1}^d$ for $\ell=1,\ldots,m$ and $\{h_b^k\}_{b=1}^d$ for $k=1,\ldots,m$. Within each family, distinct bases are mutually unbiased. For $\ell\ne\ell'$ and $k\ne k'$, respectively, their overlaps satisfy
    
    $$
    |\langle g_a^\ell,g_{a'}^{\ell'}\rangle|^2=\frac{1}{d},
    \qquad
    |\langle h_b^k,h_{b'}^{k'}\rangle|^2=\frac{1}{d}.
    $$
    
    A density matrix $\rho$ on $\mathbb C^d\otimes\mathbb C^d$ has Schmidt number at most $r$ if it is a finite convex combination of projectors onto unit vectors of Schmidt rank at most $r$. The Schmidt rank of a vector is the rank of its $d\times d$ coefficient matrix in product bases.
    
    The $md\times md$ matrix $Q_m$ records the joint Born probabilities for all pairs of bases and outcomes.
    
    $$
    [Q_m]_{(\ell,a),(k,b)}
    =\operatorname{tr}\!\left[\rho\bigl(
     |g_a^\ell\rangle\langle g_a^\ell|\otimes
     |h_b^k\rangle\langle h_b^k|
    \bigr)\right].
    $$
    
    The trace norm $\|Q_m\|_{\mathrm{tr}}=\operatorname{tr}\sqrt{Q_m^\dagger Q_m}$ is the sum of the singular values.
