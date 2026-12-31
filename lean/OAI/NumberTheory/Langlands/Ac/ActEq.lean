module

public import OAI.NumberTheory.Langlands.AcReassociation
public import OAI.NumberTheory.Langlands.AbelConcrete

/-!
# Elementwise equation transformation

Inspired by Mathlib's CategoryTheory `elementwise_of%`.
-/

public section

namespace OAI.NumberTheory.Langlands.Ac

theorem actRule {C : Ac} {X Y : C} {f g : Mor X Y} (h : f = g) [Abel C] (x : El X) :
    f x = g x := by rw [h]

meta section

/--
Transform a morphism equation `f = g` (possibly universally quantified) into
`∀ [Abel C] (x : El _), f x = g x`. Simplifies application of compositions
(and identities, zeros, +, -, neg).

Usage: `rw [act% my_lemma]`, `simp only [act% my_lemma]`.
-/
scoped elab "act% " t:term : term =>
  elabReassoc ``actRule
    [``Mor.seq_apply, ``Mor.aid_apply, ``Mor.zero_apply,
      ``Mor.add_apply, ``Mor.sub_apply, ``Mor.neg_apply] t

end

end OAI.NumberTheory.Langlands.Ac
