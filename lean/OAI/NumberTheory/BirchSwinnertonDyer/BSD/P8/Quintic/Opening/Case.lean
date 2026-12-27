module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Opening
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CrossPolar
public import OAI.NumberTheory.BirchSwinnertonDyer.BiLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.CaseField
import OAI.NumberTheory.BirchSwinnertonDyer.Polarization

/-!
# Shared data of the example
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open CategoryTheory Common BSDSpec.Conductor
open BSDSpec.Quintic (Case base eleven two)
open P6.Three89 (F1 R)

def start : base →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift

def PF : Biext F1.toGS F1.toGS := F1.exists_seal.choose
lemma PF_seal : EC.Seal F1 PF := F1.exists_seal.choose_spec

@[instance_reducible]
def actual : Case where
  F := F1.spec
  M := Fiber.shape
  y := R
  P := PF.spec
  χ := χ
  hub := Wheel.hub F1.toAV χ.κ start
  av := F1.spec_isAV
  coord := Fiber.coord_R
  dual := (Biext.spec_isDuality ..).mpr PF_seal.dual
  polar := by
    apply (Biext.spec_isPolarization_linear (A := F1.toAV) (B := F1.toAV)
      PF (-𝟙 _) PF.linear_isAdjoint).mpr
    simpa using PF_seal.polar
  orientation := orient

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
