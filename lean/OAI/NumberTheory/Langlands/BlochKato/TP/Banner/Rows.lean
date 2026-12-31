module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

/-!
# A utility on sums
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Scale Filter

lemma rep_chorus_sum {t : Unit} [Epoch t] {E : Point} (U : Zoom E) {α : Type} (s : Finset α)
    {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
    (f : α → U.Obj X) :
    ∀ᶠ ω in U.env, U.rep (∑ i ∈ s, f i) ω = ∑ i ∈ s, U.rep (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using U.rep_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [ih, U.rep_add (f i) (∑ j ∈ s, f j)] with ω v w
    rw [w,v]

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
