# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gallardo–Rahavandrainy Conjecture 3.11 on binary polynomial Collatz lengths

## Original statement

    Work in $\mathbb{F}_2[x]$ and let $M=x^2+x+1$. A polynomial is odd if it is coprime to $x(x+1)$. For any nonzero $S\in\mathbb{F}_2[x]$, let $\operatorname{odd}(S)=S/(x^{v_x(S)}(x+1)^{v_{x+1}(S)})$ be its odd part, where the valuations are the multiplicities of the indicated factors.
    
    For a nonzero starting polynomial $A$, set $A_1=\operatorname{odd}(A)$ and $A_{2k+3}=\operatorname{odd}(1+M A_{2k+1})$ for $k\ge 0$. Let $\ell_A$ be the number of terms in the odd subsequence from $A_1$ through its first occurrence of $1$, including that occurrence.
    
    Prove that for every natural number $n\ge 2$, the starting polynomial $A=(M^2+M+1)^n$ has $\ell_A=n+1$.

## Source or original work

    Luis H. Gallardo and Olivier Rahavandrainy, On Collatz Conjecture for binary polynomials, arXiv:2308.01181v2 (2023). §3.9, Conjecture 3.11, p. 15. The polynomial M and the recurrence are defined in §1, p. 2. See Corollary 2.9, p. 5, for the odd subsequence and its length.

## Definitions and assumptions

    $n$ is a natural number with $n\ge 2$, and $A=(M^2+M+1)^n$ in $\mathbb{F}_2[x]$.
