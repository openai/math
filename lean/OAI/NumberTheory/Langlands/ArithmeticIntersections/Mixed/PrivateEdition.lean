module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AssemblyAPI.AssemblyAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Plus

/-!
# Synchronizing final systems even with the BX ordinary systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith BX

/-- Full comparison marking of an edition. -/
abbrev editionMark [HaveSun] {B : Base} [Full B.R] {T C u} (D : Edition B T C u) :
    Marking B :=
  literal D.archive ⊔ D.physical.marking ⊔ (⨆ o, (D.ordinary o).marking)

/-- A private pool to carry editions through spindle assembly.
Only requires publishing an edition when the pool marking is already joint. -/
class EditionPoolAPI : Prop where
  pool [HaveSun] :
    ∃ C : GField → ℝ, (∀ F, 0 ≤ C F) ∧
      ∀ (B : Base) [B.Valid] (T : PlaceTower) (u : Basis),
        ∃ P : Pool B, P.Gathers ∧ (∃ m ∈ P, Marking.Joint m) ∧
          ∀ m ∈ P, Marking.Joint m →
            ∃ D : Edition B T C u, D.Valid ∧ (∀ o, (D.ordinary o).Plus) ∧ editionMark D ≤ m

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
