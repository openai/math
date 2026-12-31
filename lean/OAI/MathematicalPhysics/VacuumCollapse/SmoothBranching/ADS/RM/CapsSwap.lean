module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseDefs

/-!
# Real structures on cylinder fields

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

class Swap (I : Type) where
  rev : I → I
  involutive (i : I) : rev (rev i) = i

@[instance_reducible] def Swap.trivial {I : Type} : Swap I := ⟨id, fun _ => rfl⟩

instance : Swap Unit := .trivial
instance {n : ℕ} : Swap (Fin n) := .trivial

attribute [simp] Swap.involutive

variable {I J : Type} [Swap I] [Swap J]

@[instance_reducible] def Swap.sum : Swap (I ⊕ J) where
  rev := Sum.map Swap.rev Swap.rev
  involutive := by
    rintro (_|_) <;> simp

def cbarSigned : Signed (CIdx × I) where
  idx p := ((-p.1.1, sbarIdx p.1.2), Swap.rev p.2)
  idx_idx _ := by simp
  sign p := sbarSign p.1.2
  sign_idx _ := sbarSign_sbarIdx _
  conj_sign _ := conj_sbarSign _
  sign_self _ := sbarSign_mul_self _

/-- Real involution on fields. -/
def cbar : CField I →ₗ⋆[ℂ] CField I :=
  cbarSigned.bar

theorem cbar_apply (x : CField I) (p) :
    cbar x p = barOp x (p.1, Swap.rev p.2) :=
  (barOp_apply x (p.1, Swap.rev p.2)).symm

@[simp] theorem cbar_cbar (x : CField I) : cbar (cbar x) = x :=
  Signed.bar_bar ..

attribute [irreducible] cbar

/-- Real involution on operators. -/
def cbarMat : COp I J →ₗ⋆[ℂ] COp I J :=
  cbarSigned.bars cbarSigned

theorem cbarMat_get (T : COp I J) (q p) :
    (cbarMat T).get q p = (barMat T).get (q.1, Swap.rev q.2) (p.1, Swap.rev p.2) := by
  rw [cbarMat, Signed.bars_get, barMat, Signed.bars_get]
  rfl

@[simp] theorem cbarMat_one : cbarMat 1 = (1 : COp I I) :=
  Signed.bars_one _

@[simp] theorem cbarMat_cbarMat (T : COp I J) : cbarMat (cbarMat T) = T :=
  Signed.bars_bars ..

theorem dag_cbarMat (T : COp I J) :
    (cbarMat T)† = cbarMat T† :=
  Signed.dag_bars ..

attribute [irreducible] cbarMat

/-- Bilinear (no conjugation on real physical components) pairing. -/
def cbra (x y : CField I) : ℂ :=
  pair (cbar x) y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
