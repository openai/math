module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Err
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SlabMajor
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level.Level

/-!
# Low output of stability estimates

The derivatives are mostly conormal. We include two full derivatives
on the frame deviation (the second with a mild weight). Frame and
dilation differences also satisfy a weighted ℓ² bound stronger than
time integrability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.CEFE SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Solder component of the connection one-form. -/
def legsL : Frm TAlg →L[ℝ] Frm (V 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := legs
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Dilation component. -/
def lamL : Frm TAlg →L[ℝ] Frm ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a i => (a i).lam
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem legsL_apply (a : Frm TAlg) : legsL a = legs a := rfl
@[simp] theorem lamL_apply (a : Frm TAlg) (i : Fin 4) : lamL a i = (a i).lam := rfl

namespace Err

variable {d : Drum}

def legs (e : Err d) : Jet d.zone (Frm (V 4)) := e.a.map legsL
def lam (e : Err d) : Jet d.zone (Frm ℝ) := e.a.map lamL

@[simp] theorem run_legs (e : Err d) [UIdx] (z : d.zone.Loc) : e.legs z = CEFE.legs (e.a z) := rfl
@[simp] theorem run_lam (e : Err d) [UIdx] (z : d.zone.Loc) (i : Fin 4) :
    e.lam z i = (e.a z i).lam := rfl

/-- Estimate in the interior (x appreciable), sufficient as an input
there for deriving `Receipt`. -/
def Central (e : Err d) (k : ℕ) (ε : Hy ℝ) : Prop :=
  Often fun n B =>
    ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ∈ slab d.top n) → 1 ≲ x z →
      Jet.PCap z (k + 2) true e.a (ε * B / ((2 : Level).weight (z.val 0)))

structure Receipt (e : Err d) (k : ℕ) (ε : Hy ℝ) : Prop where
  point (z : ∀ [UIdx], d.zone.Loc) :
    Jet.ZCap z k true e.a (ε * (1 + z.val 0) ^ (-0.01 : ℝ)) ∧
    Jet.ZCap z k true e.legs.jac (ε * (1 + z.val 0) ^ (-0.01 : ℝ)) ∧
    Jet.ZCap z k true e.legs.jac.jac
      (ε * (1 + z.val 0) ^ (-0.01 : ℝ) * x z ^ (-0.875 : ℝ))
  slab : Often fun n B =>
    ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ∈ slab d.top n) →
      Jet.ZCap z k true e.legs (ε * B / ((2 : Level).weight (z.val 0))) ∧
      Jet.ZCap z k true e.lam (ε * B / ((2 : Level).weight (z.val 0)))

end Err

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
