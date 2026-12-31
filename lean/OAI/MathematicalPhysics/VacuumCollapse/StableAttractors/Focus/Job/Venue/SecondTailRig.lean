module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailIncoming
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady

/-!
# Incoming transport problems

[V] K2. Operators in reference event coordinates, bounds after
composition with `fly`, as for incoming incidence. See `Transport`
for the solution operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue

set_option autoImplicit false

public section
noncomputable section

open Veil ER Set

variable {c : Source.Config} {j : Job c}

@[expose] section
variable (v : Venue j)

/-- Phase transport (eikonal linearization). -/
def eOp (j : Job c) (i : j.Id) (g : ScalF) : ScalF := fun x =>
  Raw.det (j.base.pull x) *
    (2 * Raw.bil (invTen (j.base.pull x)) (grad4 (j.beam i).phase x) (grad4 g x))

/-- Amplitude transport. -/
def aOp (j : Job c) (i : j.Id) (g : Pt → Ten ℂ) : Pt → Ten ℂ := fun x =>
  Raw.det (j.base.pull x) ^ 3 • j.base.ice.cfront j.base.pull (j.beam i).phase g x

/-- Events through the cut. -/
def rigEvents (i : j.Id) (width : ℝ) : Set Pt :=
  v.fly i '' v.rig univ i 0 width

def rigTop (i : j.Id) (width : ℝ) : Set Pt :=
  v.rigEvents i width ∩ {x | x 0 = v.cut i}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounds through echoes. In particular the `classic` part of `Both`
ensures smoothness: eventually, for every echo, all orders through
the closed rig (on the `fly`-composed field). -/
def RigTest (K : Scale) (i : j.Id) (width b : ℝ) (f : ℋ (ℤ → Pt → E)) : Prop :=
  Both K (fun G I (f : ℋ (ℤ → Pt → E)) =>
    ∀ n : ℋ ℤ, v.RigBd G I i n width b (f n ∘ v.fly i)) f

/-- Analogous bounds for a phase. -/
def RigEik (K : Scale) (i : j.Id) (width : ℝ) (g : ℋ (ℤ → ScalF)) : Prop :=
  Both K (fun G I (g : ℋ (ℤ → ScalF)) =>
    ∀ n : ℋ ℤ, v.RigPhase G I i n width (g n)) g

/-- Past events on the ray of z, for z in the rig. -/
def rigPast (i : j.Id) (z : Pt) : Set Pt :=
  Set.range fun t : Iic (z 0) => v.fly i (X.cons (t : ℝ) (X.tail z))

/-- Solves the transport problem on width `3.9w`. -/
structure RigSolved {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : j.Id) (op : (Pt → F) → Pt → E)
    (f : Pt → E) (g : Pt → F) : Prop where
  smooth : COn ⊤ g (v.rigEvents i (3.9*j.w))
  eq : EqOn (op g) f (v.rigEvents i (3.9*j.w))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue
