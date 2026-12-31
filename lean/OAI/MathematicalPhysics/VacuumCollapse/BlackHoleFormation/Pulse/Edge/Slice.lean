module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Basic

/-!
# Slice through a front

At spacelike handoff we need the edge as viewed on a slice. Near the edge:

* slice coordinates are x=w (inverse radius), n (angle);
* AP coordinates are v=1.5−x, w, angle = R(x,n) (`turn`).

This file defines the edge shape x as a function of n, and the address
mapping n to the label of the generator at that point.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Data defining a slice through the front.
Only the track at times 1.5−x is used. -/
structure Slice where
  track : ℝ → Front
  turn : ℝ × V 3 → V 3

namespace Slice

def band : Set ℝ := Icc 0.4 0.6

def time (x : ℝ) : ℝ := 1.5 - x

variable (s : Slice)

/-- Positive on the inside (larger x). -/
def gap (x : ℝ) (n : V 3) : ℝ :=
  x - (s.track (time x)).depth (s.turn (x,n))

def edge (n : V 3) : ℝ :=
  Classical.epsilon fun x => x ∈ band ∧ s.gap x (hat n) = 0

def address (n : V 3) : V 3 :=
  (s.track (time (s.edge n))).label (s.turn (s.edge n, hat n))

/-- Auxiliary front for phrasing regularity of the address map. -/
def addresses : Front := .of fun n => (s.address n, 0, 0)

def post : Set ℝ := Icc 0.01 5

def OnSphere : Prop :=
  ∀ x ∈ band, ∀ n, rad n = 1 → rad (s.turn (x,n)) = 1

/-- Track is regular in the late region of interest;
slice reaches the track once and transversely; address is regular.
A width bound for late times is included. -/
structure Good (δ : ℝ) : Prop where
  regular : ∀ v ∈ post, (s.track v).Regular
  depth : ∀ v ∈ post, ∀ y,
    (s.track v y).2.1⁻¹ ∈ Ioo 0.4 0.6 ∧ |(s.track v y).2.1⁻¹ - 0.5| < δ
  turn : s.OnSphere
  transverse : ∀ x ∈ band, ∀ n, rad n = 1 →
    0 < deriv (fun u => s.gap u n) x
  address : s.addresses.Regular

variable {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint convergence hypothesis. -/
structure Tends (k : ℕ∞ω) (l : Filter ι) (S : ι → P → Slice)
    (S₀ : P → Slice) (p : P) : Prop where
  track : ∀ v ∈ post, Front.Tends k l
    (fun i z => (S i z.1).track z.2) (fun z => (S₀ z.1).track z.2) (p,v)
  turn : ∀ x ∈ band, ∀ n, rad n = 1 → TendsCAt k l
    (fun i z => (S i z.1).turn z.2) (fun z => (S₀ z.1).turn z.2) (p,x,n)

end Slice

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
