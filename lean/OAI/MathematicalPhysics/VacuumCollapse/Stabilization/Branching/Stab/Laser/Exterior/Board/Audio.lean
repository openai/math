module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Lilt
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Capsule
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

open scoped Names

open_stabilization_methods

/-!
# Slow exterior backgrounds

A criterion (`Medium`) for slow modulations over which we build high
frequency waves. This includes regularity at two orders: the natural
decay order of the cusp, and a higher one for the field minus the cusp.

The capsule groups together the core sector (around the red ray), radius
of cusp insertion, and period. Its input packet describes a smooth stem
and the cusp, leaving just a regular high-order remainder in the sector.
For the slow field this remainder is `short`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances

open Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Laser.Next Branching.Wedge SmoothBranching.Wedge

variable {θ : Turf}
variable (B : Board θ)

/-- Twist parameters used for the exterior expansion. -/
structure Allowed (pin : Bool) (z : Hy ℂ) : Prop where
  unit : pin = false → Ev (‖z‖ = 1)
  limited : ‖z‖ ≲ 1
  lower : Ev (Real.exp (-2 * B.τ.γ * B.P) ≤ ‖z‖)

def capsule : Capsule :=
  ⟨B.S, B.τ.cut, B.P⟩

variable (l dl : Lilt θ)

/-- A take with the new slots and smooth understudy (tape not changed). -/
def stage : Take θ :=
  { B.τ with u := Ground.curry l.under, slots := l.slots }

def stem : Cusp.Input θ := (B.stage l).tip

def dStem (_ : Board θ) (dl : Lilt θ) : Cusp.Input θ :=
  (0, 0, Ground.curry dl.under, dl.slots)

def packet (pages : RunList) : Capsule.Packet θ :=
  ⟨B.stem l, fun j => Page.long θ (pages j)⟩

def pvar (pages : RunList) : Capsule.Packet θ :=
  ⟨B.dStem dl, fun j => Page.long θ (pages j)⟩

abbrev muted := B.packet l l.pages

abbrev muteVar := B.pvar dl dl.pages

def sectorAt : Set Sp := l.Y '' B.sector

def tail (u c : TenField) : TenField :=
  (u ∘ l.Y - c ∘ l.Y - l.under ∘ l.Y) ∘ B.X

def dTail (u c du dc : TenField) : TenField :=
  (l.follow dl u du - l.follow dl c dc - l.follow dl l.under dl.under) ∘ B.X

/-- Slow sector remainder, in moving slot coordinates. -/
def short : TenField := B.tail l l.g l.cusp

def dshort : TenField := B.dTail l dl l.g l.cusp dl.g dl.cusp

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [Cusp.Engine]

local notation "H" => (θ.prominence : ℝ)

structure Medium (U : Set X) (l : Hy (X → Lilt θ)) : Prop where
  proper : Ev (∀ p ∈ U, B.LiltProper (l p))
  lilt : B.LiltGrade .base 1 1 U (H + 4) (fun p => (l p).film)
  valid : ∃ K : Set (Ten ℝ), IsCompact K ∧ (∀ x ∈ K, Reduced.Good x) ∧
    Ev (∀ p ∈ U, ∀ x ∈ B.now (l p), (l p).g x ∈ K)
  cusp : Ev (∀ p ∈ U, B.capsule.cusp (B.muted (l p)) = (l p).cusp)
  ready : B.capsule.Ready .base U (fun p => B.muted (l p))
  foot : Ev (∀ p ∈ U, (B.stage (l p)).Foot Set.univ)

/-- Variational criterion, paired to realize complex echoes.
This is used in addition to `Medium`. -/
structure MediumPair (z : Hy ℂ) (U : Set X) (l : Hy (X → Lilt θ))
    (dl : Hy (X → Duo (Lilt θ))) : Prop where
  proper : Ev (∀ p ∈ U, B.LiltPair (l p) z (dl p))
  lilt (i) : B.LiltGrade .base 1 z U H (fun p => (l p).dfilm (dl p i))
  cusp : Ev (∀ p ∈ U, ∀ i, B.capsule.dcusp (B.muted (l p)) (B.muteVar (dl p i)) = (dl p i).cusp)
  variation (i) : B.capsule.Variation .base U (fare B.P z)
    (fun p => B.muted (l p)) (fun p => B.muteVar (dl p i))

variable {B} {U : Set X} {z : Hy ℂ}

omit [Cusp.Engine] in
theorem SoftOn.jointPure {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {β : Budget} {A : Hy ℝ} {d : ℝ} {g f : Hy (X → Sp → R)}
    (h : B.SoftOn β A z U d g f) :
    JointPure β U B.S (fun t => A * fare B.P z t) d
      (fun p => (g p - f p) ∘ B.X) where
  band p hp x hx := by
    simpa only [feeBand, fee, ← mul_assoc] using! h.band p hp x hx
  lower := h.lower.mono fun h p hp _ hx => sub_eq_zero.mpr (h p hp hx)

section

variable {l : Hy (X → Lilt θ)} {dl : Hy (X → Duo (Lilt θ))}

theorem Medium.short (h : B.Medium U l) :
    JointPure .base U B.S 1 (H + 4) (fun p => B.short (l p)) := by
  simpa only [one_mul, fare_one] using! h.lilt.rem.jointPure

theorem MediumPair.dshort (h : B.MediumPair z U l dl) (i : Bool) :
    JointPure .base U B.S (fare B.P z) θ.prominence (fun p => B.dshort (l p) (dl p i)) := by
  simpa only [one_mul] using! (h.lilt i).rem.jointPure

end

section

omit [Cusp.Engine]

variable (B)

theorem packet_stem (p : RunList) : (B.packet l p).stem = l.under :=
  Ground.uncurry_curry _

theorem pvar_stem (p : RunList) : (B.pvar dl p).stem = dl.under :=
  Ground.uncurry_curry _

theorem packet_env (p : RunList) : (B.packet l p).i.env = B.τ.tip.env :=
  rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
