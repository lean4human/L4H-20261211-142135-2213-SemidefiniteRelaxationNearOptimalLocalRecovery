# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does semidefinite relaxation give uniformly near-optimal local recovery?

## Original statement

    Does there exist a single constant $C\ge 1$ such that, for every instance below and every regularizer $f_{\tilde c,\tilde d}$ selected by an optimal solution of the semidefinite program, the following inequality holds?
    
    $$
    \sup_{f\in F_y}\bigl\|Qf-Qf_{\tilde c,\tilde d}\bigr\|_Z
    \le C \inf_{z\in Z}\sup_{f\in F_y}\bigl\|Qf-z\bigr\|_Z
    $$

## Source or original work

    Simon Foucart and Chunyang Liao, S-Procedure Relaxation: a Case of Exactness Involving Chebyshev Centers, in Explorations in the Mathematics of Data Science, Springer, 2024. Section Five, Question Four, page fourteen of the first arXiv version. Theorem Two and Equations Twelve and Fourteen are on pages six and seven. Equation Twenty-Five is on page thirteen.

## Definitions and assumptions

    Let $H$ and $Z$ be finite-dimensional real Hilbert spaces. Let $P:H\to H$, $\Lambda:H\to\mathbb R^m$ and $Q:H\to Z$ be linear maps with $\ker P\cap\ker\Lambda=\{0\}$. Take $\varepsilon>0$ and $y\in\mathbb R^m$ for which the consistency set
    $$
    F_y=\{f\in H:\ \|Pf\|_H\le\varepsilon,\quad \|y-\Lambda f\|_2\le\varepsilon\}
    $$
    is nonempty. The common-kernel condition makes this set bounded. Use the Hilbert norms and their adjoints throughout.
    
    The semidefinite program in Theorem Two specializes to
    
    $$
    \begin{aligned}
    \text{minimize}_{c,d\ge0,\ t\in\mathbb R}\quad
     & c\varepsilon^2+d\varepsilon^2-d\|y\|_2^2+t\\
    \text{subject to}\quad
     & cP^*P+d\Lambda^*\Lambda\succeq Q^*Q,\\
     & \begin{pmatrix}
           cP^*P+d\Lambda^*\Lambda & d\Lambda^*y\\
           (d\Lambda^*y)^* & t
       \end{pmatrix}\succeq 0 .
    \end{aligned}
    $$
    
    For an optimal triple $(\tilde c,\tilde d,\tilde t)$, the selected regularizer is any point satisfying
    
    $$
    f_{\tilde c,\tilde d}\in
    \operatorname*{arg\,min}_{g\in H}
    \left(\tilde c\|Pg\|_H^2+\tilde d\|y-\Lambda g\|_2^2\right).
    $$
    
    The comparison concerns the actual local worst-case error at data $y$ whenever an exact optimal triple is available.
