module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPVector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.RestrictionImpl

/-!
# Restriction to a bead at the base

For scalars, sections at the base equal the unit. Hence a map from
the unit to the scalar of a bead.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log SharedCat

/-- Restriction in VP at fixed geometry. -/
public noncomputable def restrictionVP (C : Context) (s : Spec) (τ : ℕ) :
    vunit (Hub C) ⟶ (family C s).word 1 τ 0 := by
  exact RestrictionImpl.restrictionVP C s τ

@[expose] public noncomputable section

variable {C : Context} (B : Bead C)

/-- Restriction at a bead. -/
def restriction (τ : ℕ := 1) : Raw.unit C.R.A ⟶ B.S τ :=
  B.peek.map (restrictionVP C B.toSpec τ)

lemma Spec.shows_restriction (s : Spec) (C : Context) (τ : ℕ := 1) :
    Shows C (fun x => (s.on C x).restriction τ) :=
  VP.Hom.shows (restrictionVP C s τ)
    VP.unit_isConcrete ((family C s).word_concrete ..)

lemma restriction_over (τ : ℕ := 1) :
    (B.restriction τ).over (C.R.palette.live B.support) :=
  (B.toSpec.shows_restriction C τ).over B.x

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
