module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoRigid

/-!
# Covariant operators

For symmetry calculations such as the stationary Hessian in ADS xlocal.
A Cov proof means intertwining actions of the reflections as well as
the real structures; we include regularity (Rigid) in the definition
so that the products associate.

Tag specialized lemmas for your atoms with charge_rule (preferably
locally or scoped, especially if different choices of signs coexist).
Then charge can prove covariance through compositions, adjunction
and linear combinations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Micro Ultra

variable {I J K : Type} [Period]

structure TurnsRigid (R : Reflection → COp I I) : Prop where
  rigid (r : Reflection) : Rigid (R r)
  dag (r : Reflection) : (R r)† = R r

lemma MirrorAction.rigid [Fintype I] [DecidableEq I] [Swap I] [BaseAPI]
    {R : Reflection → COp I I} {d M} (h : MirrorAction d M R)
    (r : Reflection) : Rigid (R r) := by
  rw [h.factor]
  let : HPeriod := ⟨inferInstanceAs Period⟩
  have c := h.coef r
  exact (rigid_matrixOp (ev_const.mp c.per) (cm_infty.mpr fun n => ev_const.mp (c.cm n))).mul
    (.of_maps_zero fun s => (mbd_flipOp (radial_full s) _).maps)

lemma MirrorAction.turnsRigid [Fintype I] [DecidableEq I] [Swap I] [BaseAPI]
    {R : Reflection → COp I I} {d M} (h : MirrorAction d M R) :
    TurnsRigid R := ⟨h.rigid, h.dag⟩
lemma TurnsRigid.smul {R : Reflection → COp I I} (h : TurnsRigid R) (c : Reflection → ℝ) :
    TurnsRigid (fun r => c r • R r) where
  rigid r := (h.rigid r).rsmul _
  dag r := by rw [MatOp.dag_rsmul, h.dag]

variable [Swap I] [Swap J] [Swap K]
variable {X : Reflection → COp I I} {Y : Reflection → COp J J} {Z : Reflection → COp K K}
variable {S T : COp I J} {A : COp J K}

structure Cov (X : Reflection → COp I I) (Y : Reflection → COp J J) (T : COp I J) : Prop where
  left : TurnsRigid X
  right : TurnsRigid Y
  rigid : Rigid T
  bar : cbarMat T = T
  reflect (r : Reflection) : T ⊚ X r = Y r ⊚ T

lemma rigid_cbar_mul [BaseAPI] (h : Rigid A) (k : Rigid T) :
    cbarMat (A ⊚ T) = cbarMat A ⊚ cbarMat T := by
  simp only [cbarMat]
  exact Signed.bars_mul _ _ _ (h.compOK k)

namespace Cov
open scoped RM.Charge

@[charge_rule]
lemma one (hx : TurnsRigid X) : Cov X X 1 where
  left := hx
  right := hx
  rigid := .one
  bar := cbarMat_one
  reflect r := by rw [MatOp.mul_one, MatOp.one_mul]

@[charge_rule]
lemma add (h : Cov X Y S) (k : Cov X Y T) : Cov X Y (S + T) where
  left := h.left
  right := h.right
  rigid := h.rigid.add k.rigid
  bar := by rw [map_add, h.bar, k.bar]
  reflect r := by rw [MatOp.add_mul, MatOp.mul_add, h.reflect, k.reflect]

@[charge_rule]
lemma neg (h : Cov X Y T) : Cov X Y (-T) where
  left := h.left
  right := h.right
  rigid := h.rigid.neg
  bar := by rw [map_neg, h.bar]
  reflect r := by rw [MatOp.neg_mul, MatOp.mul_neg, h.reflect]

@[charge_rule]
lemma sub (h : Cov X Y S) (k : Cov X Y T) : Cov X Y (S - T) :=
  sub_eq_add_neg S T ▸ h.add k.neg

@[charge_rule]
lemma dag (h : Cov X Y T) : Cov Y X T† where
  left := h.right
  right := h.left
  rigid := h.rigid.dag
  bar := by rw [← dag_cbarMat, h.bar]
  reflect r := by
    simpa only [MatOp.dag_mul, h.left.dag, h.right.dag] using
      congrArg (·†) (h.reflect r).symm

lemma smul_both (h : Cov X Y T) (c : Reflection → ℝ) :
    Cov (fun r => c r • X r) (fun r => c r • Y r) T where
  left := h.left.smul c
  right := h.right.smul c
  rigid := h.rigid
  bar := h.bar
  reflect r := by rw [MatOp.smul_mul, MatOp.mul_smul, h.reflect]

variable [BaseAPI]

@[charge_rule]
lemma mul (h : Cov Y Z A) (k : Cov X Y T) : Cov X Z (A ⊚ T) where
  left := k.left
  right := h.right
  rigid := h.rigid.mul k.rigid
  bar := by rw [rigid_cbar_mul h.rigid k.rigid, h.bar, k.bar]
  reflect r := by
    rw [h.rigid.mul_assoc k.rigid (k.left.rigid r), k.reflect,
      ← h.rigid.mul_assoc (k.right.rigid r) k.rigid, h.reflect,
      (h.right.rigid r).mul_assoc h.rigid k.rigid]

lemma inverse (h : Cov X Y T) {B : COp J I} (k : Rigid B)
    (hl : B ⊚ T = 1) (hr : T ⊚ B = 1) : Cov Y X B where
  left := h.right
  right := h.left
  rigid := k
  bar := by
    have he : cbarMat B ⊚ T = 1 := by
      rw [← h.bar, ← rigid_cbar_mul k h.rigid, hl, cbarMat_one]
    rw [← MatOp.mul_one (cbarMat B), ← hr, ← k.cbar.mul_assoc h.rigid k, he, MatOp.one_mul]
  reflect r := by
    rw [← MatOp.mul_one (Y r), ← hr, ← (h.right.rigid r).mul_assoc h.rigid k, ← h.reflect,
      h.rigid.mul_assoc (h.left.rigid r) k,
      ← k.mul_assoc h.rigid ((h.left.rigid r).mul k), hl, MatOp.one_mul]

end Cov

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
