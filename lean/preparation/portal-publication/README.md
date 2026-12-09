# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Joint variance rate for normalized arborescence counts (Gilman's Question 3.4)

## Original statement

    Is $V(n,m)$ of order $\Theta(1/\min(m,n))$ as both part sizes tend to infinity at arbitrary relative rates?
    
    That is, do there exist real constants $c,C>0$ and a single natural threshold $N$ such that every pair of positive even integers $n,m\ge N$ satisfies
    
    $$\frac{c}{\min(m,n)}\le V(n,m)\le\frac{C}{\min(m,n)}.$$

## Source or original work

    Pico Gilman, Ratios of Bounds on Arborescences, arXiv:2612.00800v1 (1 December 2026). DOI 10.48550/arXiv.2612.00800. §3, Question 3.4, second sentence, printed p. 14. The preceding paragraph defines f(G). The notation on p. 4 allows arbitrary relative growth.

## Definitions and assumptions

    For positive even $n,m$, sample $G$ uniformly from the labeled Eulerian orientations of $K_{n,m}$. Each edge receives exactly one direction, and every vertex has equal indegree and outdegree. Label the part of size $n$ by $0,\ldots,n-1$ and fix its vertex $0$ as the root. Let $\operatorname{arb}(G)$ count spanning trees directed toward this root. Define
    
    $$f(G)=\operatorname{arb}(G)\left(\frac{2}{m}\right)^{n-1}\left(\frac{2}{n}\right)^{m-1},\qquad V(n,m)=\operatorname{Var}(f(G)).$$
