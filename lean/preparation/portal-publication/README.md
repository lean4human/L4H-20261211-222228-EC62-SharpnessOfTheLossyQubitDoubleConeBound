# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharpness of the double-cone efficiency bound for lossy qubits

## Original statement

    Is the bound $b(\theta)=1/(1+\sin(\theta/2))$ sharp uniformly over finite families in the following sense? For every aperture $0\le \theta<\pi$ and every efficiency $b(\theta)<\eta\le 1$, does there exist a nonempty finite family of unit Bloch vectors whose measurement axes have minimum double-cone aperture exactly $\theta$ and whose lossy measurements at common efficiency $\eta$ fail to be $G$-jointly measurable when $G_y=\{+,-\}$ for every setting $y$?

## Source or original work

    Edwin Peter Lobo, Maria Balanzó-Juandó and Stefano Pironio, Generalized measurement incompatibility, arXiv first version, 2026. Section Four, subsection B, case c, pages seven and eight, Equations Twenty and Twenty-One and the final paragraph of case c.

## Definitions and assumptions

    Let $n\ge 1$ be a finite number of settings and let $r_y\in S^2\subset\mathbb{R}^3$ for $1\le y\le n$. The unoriented measurement axis at setting $y$ is $\{\pm r_y\}$. Its family aperture is
    
    $$\Theta(r)=2\min_{m\in S^2}\max_{1\le y\le n}\arccos |m\cdot r_y|.$$
    
    The minimum is attained. Every finite family has $\Theta(r)<\pi$, and $\pi$ is a limiting aperture.
    
    Write $\sigma=(X,Y,Z)$ for the Pauli matrices and $I_2$ for the identity matrix. The effects at common efficiency $\eta\in[0,1]$ are
    
    $$B^\eta_{\pm\mid y}=\frac{\eta}{2}\bigl(I_2\pm r_y\cdot\sigma\bigr),\qquad B^\eta_{\varnothing\mid y}=(1-\eta)I_2.$$
    
    Let $\beta\in\{+,-\}^n$ range over complete sign tuples, and let $b\in\{+,-,\varnothing\}$ range over the two conclusive outcomes and the no-click outcome. The family is $G$-jointly measurable exactly when there exist positive semidefinite complex two-by-two matrices $E_{\beta,b\mid y}$ and complex two-by-two matrices $W_\beta$ satisfying the following identities and inequality for all free indices.
    
    $$\begin{aligned}
    \sum_{\beta,b} E_{\beta,b\mid y}&=I_2,&
    \sum_b E_{\beta,b\mid y}&=W_\beta,\\
    \sum_\beta E_{\beta,b\mid y}&=B^\eta_{b\mid y},&
    T_{\beta,y}&=W_\beta-E_{\beta,\varnothing\mid y}\succeq 0,\\
    E_{\beta,s\mid y}&=\delta_{s,\beta_y}\,T_{\beta,y}&& (s\in\{+,-\}).
    \end{aligned}$$
