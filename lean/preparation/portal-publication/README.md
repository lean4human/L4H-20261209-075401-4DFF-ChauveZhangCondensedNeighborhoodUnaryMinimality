# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chauve–Zhang question on unary minimality for condensed neighborhoods

## Original statement

    For a word $w$ over a finite alphabet $\Sigma$ and an integer $d\ge 0$, let $N(w,d)$ consist of the words $x$ with Levenshtein distance $d_{\mathrm{lev}}(x,w)\le d$. Let $CN(w,d)$ consist of the words in $N(w,d)$ with no proper prefix in $N(w,d)$.
    
    Does a unary word have the smallest condensed $d$-neighborhood among all words of the same length over the same alphabet? More precisely, is
    $$
    |CN(a^n,d)|\le |CN(w,d)|
    $$
    for every finite alphabet $\Sigma$, all integers $n,d\ge 0$, every $a\in\Sigma$, and every $w\in\Sigma^*$ with $|w|=n$?

## Source or original work

    Cedric Chauve and Louxin Zhang, On the size of the neighborhoods of a word, arXiv:2505.13796v2 (2025), DOI 10.48550/arXiv.2505.13796.

## Definitions and assumptions

    Words include the empty word, and $a^n$ is the word obtained by repeating $a$ exactly $n$ times. The distance $d_{\mathrm{lev}}$ counts the minimum number of single-letter insertions, deletions, and substitutions. Equivalently, as stated in Section 2, it is the minimum alignment cost. Each alignment column contains two letters or one letter and one gap, and costs one if it contains a gap or two different letters, and zero otherwise. A proper prefix $y$ of $x$ satisfies $x=yz$ for a nonempty word $z$. Every $x\in N(w,d)$ has length at most $|w|+d$, so the cardinalities in the question are finite.
