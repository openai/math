module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level.Level
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SlabMajor

/-!
# Unknowns for the end system

`p` is the instantaneous model parameter, `q` its derivative (we only
use bounds on the two). `u` curvature error and `a` connection error,
both after subtracting that instantaneous reference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable (d : Drum) (P W A : Type)
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

@[ext] structure Wave where
  p : Jet d.zone P
  q : Jet d.zone P
  u : Jet d.zone W
  a : Jet d.zone A

namespace Wave
variable {d P W A}

instance : Zero (Wave d P W A) := ⟨⟨0, 0, 0, 0⟩⟩

instance : Sub (Wave d P W A) :=
  ⟨fun f g => ⟨f.p - g.p, f.q - g.q, f.u - g.u, f.a - g.a⟩⟩

variable (f g : Wave d P W A)

@[simp] theorem zero_p : (0 : Wave d P W A).p = 0 := rfl
@[simp] theorem zero_q : (0 : Wave d P W A).q = 0 := rfl
@[simp] theorem zero_u : (0 : Wave d P W A).u = 0 := rfl
@[simp] theorem zero_a : (0 : Wave d P W A).a = 0 := rfl

@[simp] theorem sub_p : (f - g).p = f.p - g.p := rfl
@[simp] theorem sub_q : (f - g).q = f.q - g.q := rfl
@[simp] theorem sub_u : (f - g).u = f.u - g.u := rfl
@[simp] theorem sub_a : (f - g).a = f.a - g.a := rfl

/-- Bounds on the parameters and their derivatives.
The majorant needn't work for all orders simultaneously. -/
structure Param (f : Wave d P W A) (ε : Hy ℝ) (θ : Bool) (t : d.Time) : Prop where
  p (n : ℕ) (z : ∀ [UIdx], d.zone.Loc) :
    Ev (z.val 0 ≤ t.val) → Jet.ZCap z n θ f.p ε
  q (n : ℕ) : Often fun k B =>
    ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ∈ slab t.val k) →
      Jet.ZCap z n θ f.q (ε * B / (3 : Level).weight (z.val 0))

end Wave
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
