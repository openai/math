module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Formula

/-!
# The trace class in two ways
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open Common CategoryTheory BSDSpec.Quintic.Theta
open P6.Three89 (F1 R)

attribute [local instance] field

def bead := (slot 0).onBase R5

lemma bead_values (i) :
    Fiber.coords F1 (.id ℚ H) bead i = if 0=i then R5 else 0 := by
  change (slot 0 ≫ pr i).onBase R5 = _
  rw [slot_pr]
  split <;> rfl

lemma load_eq : X5.mapPts c.emb bead = load := by
  apply setup.full.injective
  rw [load, setup.full_carrier, one_smul]
  ext1 i
  refine (Fiber.natural F1 (.id ℚ H) c.emb c.emb 0
    (by intro; rw [Fiber.rot_zero]; rfl) bead i).trans ?_
  rw [bead_values, sub_zero,Fiber.single,Pi.single_apply]
  simp only [eq_comm (a:=i)]
  split
  · exact F1.mapPts_extend c.emb R
  · exact map_zero _

lemma minD_load : A.mapPts c.emb (day 0) = minD.onGalPts load :=
  (minD.onPts_mapPts _ bead).symm.trans (congrArg _ load_eq)

abbrev basePoint : A.galPts := A.mapPts c.emb (day 0)

lemma bounce (σ) :
    Λ.onGalPts (setup.z traceCode σ) =
      A.galPts.ρ σ basePoint - basePoint := by
  rw [←i_minD]
  change minD.onGalPts (Fiber.Setup.inc _ _) = _
  rw [traceCode,setup.carrier_delta,map_sub,basePoint,minD_load]
  exact congrArg (· - _) (minD.onGalPts.comm _ _)

lemma detects (sync v) : Detects b T (height sync v) := by
  intro σ
  change Λ.onGalPts (setup.z traceCode σ) =
    A.galPts.ρ σ (A.mapPts c.emb (D unitVector)) - (show A.galPts from
      A.mapPts c.emb (D unitVector))
  rw [unit_spike,D_spike]
  exact bounce σ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
