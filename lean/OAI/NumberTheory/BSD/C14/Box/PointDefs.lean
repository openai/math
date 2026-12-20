module

public import OAI.NumberTheory.BSD.Central.Point.Core
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs

/-!
# Specialization of dual cuts; boxes

`P.dspec` is specialization in annihilator convention. `P.dbox` is dual tensor box
transported back to specialization of bundle product. It behaves particularly simply
when one side is itself a specialization.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor]

namespace Point

variable (P : A.Point) (B C : A.Bundle)

def dspec (X : B.DCut) : (P.obj B).DCut := toDual (P.spec B (ofDual X))

@[simp] theorem ofDual_dspec (X : B.DCut) :
    ofDual (P.dspec B X) = P.spec B (ofDual X) := rfl

@[simp] theorem len_dspec (X : B.DCut) : len (P.dspec B X) = len X := by
  rw [DCut.len_def, ofDual_dspec, len_spec, vol_obj]; rfl

/-- Compatibility with images, in inequality form. -/
theorem drespect {B C : A.Bundle} (f : B ⟶ᵦ C) {X : B.DCut} {Y : C.DCut}
    (h : f.fiber.dmap Y ≤ X) :
    (P.map f).dmap (P.dspec C Y) ≤ P.dspec B X := by
  rw [Hom.dmap_le_iff_le_dcomap] at *
  exact P.respect f h

def dbox (U : (P.obj B).DCut) (V : (P.obj C).DCut) :
    (P.obj (B ⊗ᵦ C)).DCut :=
  (P.tensIso B C).hom.dmap (U ⊗ᵈ V)

@[simp] theorem dcomap_dbox (U : (P.obj B).DCut) (V : (P.obj C).DCut) :
    (P.tensIso B C).hom.dcomap (P.dbox B C U V) = U ⊗ᵈ V :=
  Iso.dcomap_dmap ..

end Point

variable (B C : A.Bundle)

theorem genPoint_dspec (X : B.DCut) : A.genPoint.dspec B X = X := rfl

theorem genPoint_dbox (X : B.DCut) (Y : C.DCut) :
    A.genPoint.dbox B C X Y = X ⊗ᵈ Y := rfl

end OAI.NumberTheory.BSD.AC
