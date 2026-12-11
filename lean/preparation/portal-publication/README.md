# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A run formula for subsequence occurrences over finite alphabets

## Original statement

    Generalize Bruda's run formula for \(c_p(w)\) to arbitrary finite alphabets. Prove the following identity, indexed by the host runs that contain the last selected position of each successive pattern run.
    
    Let \(G\) be the set of tuples \(g=(g_1,\ldots,g_r)\) satisfying \(1\le g_1<\cdots<g_r\le R\) and \(y_{g_i}=x_i\) for every \(1\le i\le r\). For each \(g\in G\), set \(g_0=0\) and define
    \[
    M_i(g)=\sum_{\substack{g_{i-1}< j<g_i\\ y_j=x_i}} v_j\qquad(1\le i\le r).
    \]
    Show that
    \[
    c_p(w)=\sum_{g\in G}\prod_{i=1}^{r}
    \left(\binom{M_i(g)+v_{g_i}}{u_i}-\binom{M_i(g)}{u_i}\right).
    \]
    Use \(\binom{a}{b}=0\) for \(b>a\), with the usual empty sum and product conventions. When \(r=0\), the index set contains the single empty tuple.

## Source or original work

    Glenn Bruda, Enumerating binary words restricted by subsequence frequency, 2026. The proposed extension appears in the opening sentences of subsection four point three on page nineteen. Proposition three point four gives the binary formula on page twelve.

## Definitions and assumptions

    Let \(m\ge 2\) be any integer and let \(\Sigma=\{0,\ldots,m-1\}\). Take any two finite words \(p,w\) over \(\Sigma\), with maximal runs
    \[
    p=x_1^{u_1}\cdots x_r^{u_r},\qquad w=y_1^{v_1}\cdots y_R^{v_R}.
    \]
    Each run length is a positive integer, and consecutive run letters within each word are distinct. Write \(p=p_1\cdots p_\ell\) and \(w=w_1\cdots w_n\) in letters. Let \(c_p(w)\) be the number of choices of positions \(1\le a_1<\cdots<a_\ell\le n\) with \(w_{a_t}=p_t\) for every \(1\le t\le\ell\). Different choices of positions are counted separately. The empty pattern has one occurrence, and the empty host has no occurrence of a nonempty pattern.
