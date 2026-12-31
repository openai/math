module

public import OAI.NumberTheory.Langlands.DelayDef

/-!
# Sending phases jointly at approximants
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.DelayData

open CategoryTheory

variable {C E : TriCat.{0}} (d : DelayData C) (e : DelayData E)

/-- Can simultaneously approximate respecting some relation. -/
def Joint (good : Price C → Price E → Prop) : Prop :=
  ∀ (S : Set C), S.Finite → ∀ (T : Set E), T.Finite → ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ P Q, good P Q ∧ d.Fits P ∧ e.Fits Q ∧
      (∀ X ∈ S, P.mass X ≤ d.mass X + ε) ∧
      (∀ Y ∈ T, Q.mass Y ≤ e.mass Y + ε)

/-- An exact functor respects bands at simultaneous approximants,
with bounded mass cost. -/
structure Moves (F : C ⥤ E) (δ k : ℝ) : Prop where
  exact : TriCat.Exact F
  joint : d.Joint e fun P Q => P.Sends Q F δ ∧ ∀ X, Q.mass (F.obj X) ≤ k * P.mass X

end OAI.NumberTheory.Langlands.DelayData
