module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSwap

/-!
# Real structures on spatial fields

Spatial analog of `cbar`, `cbarMat`, `cbra`.

Complex conjugation in physical space, optionally involving
an involution of the field components ("swap").
In particular one can exchange the two signs of signed fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro
open scoped ComplexConjugate

variable {I J : Type} [Swap I] [Swap J]

def scbarSigned : Signed (S3.Freq × I) where
  idx p := (sbarIdx p.1, Swap.rev p.2)
  idx_idx _ := by simp
  sign p := sbarSign p.1
  sign_idx _ := sbarSign_sbarIdx _
  conj_sign _ := conj_sbarSign _
  sign_self _ := sbarSign_mul_self _

/-- Real involution on fields. -/
def scbar : SField I →ₗ⋆[ℂ] SField I :=
  scbarSigned.bar

theorem scbar_apply (x : SField I) (p) :
    scbar x p = sbarOp x (p.1, Swap.rev p.2) :=
  (sbarOp_apply x (p.1, Swap.rev p.2)).symm

@[simp] theorem scbar_scbar (x : SField I) : scbar (scbar x) = x :=
  Signed.bar_bar ..

attribute [irreducible] scbar

/-- Real involution on operators. -/
def scbarMat : SOp I J →ₗ⋆[ℂ] SOp I J :=
  scbarSigned.bars scbarSigned

theorem scbarMat_get (T : SOp I J) (q p) :
    (scbarMat T).get q p = (sbarMat T).get (q.1, Swap.rev q.2) (p.1, Swap.rev p.2) := by
  rw [scbarMat, Signed.bars_get, sbarMat, Signed.bars_get]
  rfl

@[simp] theorem scbarMat_one : scbarMat 1 = (1 : SOp I I) :=
  Signed.bars_one _

@[simp] theorem scbarMat_scbarMat (T : SOp I J) : scbarMat (scbarMat T) = T :=
  Signed.bars_bars ..

theorem dag_scbarMat (T : SOp I J) :
    (scbarMat T)† = scbarMat T† :=
  Signed.dag_bars ..

attribute [irreducible] scbarMat

/-- Bilinear (no conjugation on real physical components) pairing. -/
def scbra (x y : SField I) : ℂ :=
  pair (scbar x) y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
