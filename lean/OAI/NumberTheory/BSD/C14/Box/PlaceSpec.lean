module

public import OAI.NumberTheory.BSD.C14.Box.Place
import OAI.NumberTheory.BSD.C03.PlaceSpecCross

/-!
# Specialization of dual boxes
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual

namespace OAI.NumberTheory.BSD.AC.Place

variable {A : AC} [A.Tensor] (v : A.Place) (t : ℝ) (B D : A.Bundle)

private theorem dspec_wrap (X : B.DCut) :
    v.dspec t B X = v.dwrapR t B (toDual (v.spec t B (ofDual X))) := rfl

theorem dspec_tens (X : B.DCut) (Y : D.DCut) :
    v.dspec t (B ⊗ᵦ D) (X ⊗ᵈ Y) =
      v.dbox t B D (v.dspec t B X) (v.dspec t D Y) := by
  rw [dspec_wrap, dspec_wrap, dspec_wrap, BarePlace.dbox_wrap]
  have h : (v.redTens t B.obj D.obj).hom.dcomap
        (toDual (v.spec t (B ⊗ᵦ D) (ofDual (X ⊗ᵈ Y)))) =
      toDual (v.spec t B (ofDual X)) ⊗ᵈ toDual (v.spec t D (ofDual Y)) :=
    congrArg toDual (v.map_spec_cross t B D (ofDual X) (ofDual Y))
  rw [← h, Iso.dmap_dcomap]

end OAI.NumberTheory.BSD.AC.Place
