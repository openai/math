module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.CoreFlight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Data for the pulse placement theorem

The construction (Mj to Mq, Xh to Xk) will be used on compact parameter
sets. A `Kit` holds all pointwise placement data at one parameter. Besides
strong and weak arrays, we allow the focusing reading packet of Ap as part
of the weak placement (for capped placements).

Frames act on column vectors; time comes first. Metric comparisons at a
vertex are in that frame without scale factors. Frequencies use
`exp(i(t|ξ| - x·ξ))`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.EAlg Set SmoothBranching.Cyl
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

/-- Parameter space; subsets suffice to index arbitrary compact metrizable families. -/
abbrev Param := ℕ → ℝ

/-- Site slot and lift number, positive lift expanding. -/
abbrev Lift := ℕ × ℤ

/-- Two round caps (in vertex sky); centers may coincide. -/
structure Beam where
  c1 : V 3
  c2 : V 3
  aperture : ℝ
deriving Inhabited

def Beam.area (w : Beam) : Set (V 3) :=
  {n | min (rad (n - w.c1)) (rad (n - w.c2)) ≤ w.aperture}

def Beam.strong : Beam := ⟨-axis, -axis, 0.002⟩

/-- Polarization data for the focus packet. -/
structure Flash where
  ξ : V 3
  re : Ten ℝ
  im : Ten ℝ
deriving Inhabited

def Flash.wave (c : Flash) (z : V 4) : Ten ℝ :=
  let phase := tx (rad c.ξ) (-c.ξ) ⬝ᵥ z
  Real.cos phase • c.re - Real.sin phase • c.im

/-- Placement prescription. `amp` does not include the factor √b or the
corresponding power of r; the phases in strong placement may depend on the
resulting signed amplitude. -/
structure Kit where
  period : ℕ
  /-- Latitude threshold for the old stress cap -/
  cap0 : ℝ
  /-- Latitude threshold for the new stress cap -/
  cap : ℝ
  g : Fabric
  slots : Finset ℕ
  v : ℕ → Vertex
  profile : ℕ → V 3 → Ten ℂ
  amp : ℕ → ℝ
  /-- Clock, strong array -/
  Y : V 4 → V 4 := 0
  /-- Which half quiet near axis, strong array -/
  quiet : ℕ → Half := fun _ => .future
  tiny : Finset ℕ := ∅
  beam : ℕ → Beam := fun _ => .strong
  /-- Fake comparison metric -/
  f : Fabric := g
  /-- Cutoff for the new fake, weak array -/
  mask : V 4 → ℝ := 0
  /-- Focus data, weak capped placement (cap < 1) -/
  red : Vertex := default
  flash1 : Flash := default
  flash2 : Flash := default
  ramp : ℝ := 0
deriving Inhabited

namespace Kit

variable (d : Kit)

def vertex (i : Lift) : Vertex := (d.v i.1).scale ((2 : ℝ) ^ (i.2 * d.period))

@[simp] theorem vertex_zero (i : ℕ) : d.vertex (i,0) = d.v i := by
  simp [vertex, Vertex.scale]

def has (i : Lift) : Prop := i.1 ∈ d.slots

def big (i : Lift) : Prop := d.has i ∧ i.1 ∉ d.tiny

def zero : Prop := (∀ i ∈ d.slots, d.amp i = 0) ∧ d.ramp = 0

/-- Amplitude to use in strong placement. -/
def strongAmp (b : ℝ) (i : ℕ) : ℝ := Real.sqrt b * d.amp i

/-- Amplitude to use in weak placement. -/
def weakAmp (r : ℝ) (i : ℕ) : ℝ :=
  (if i ∈ d.tiny then r ^ (1.463 : ℝ) else Real.sqrt r) * d.amp i

/-- Intermediate latitude for flight tests. -/
def mid : ℝ := (d.cap + d.cap0) / 2

end Kit

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous family of fields on the punctured cylinder. -/
def Tracks (J : ℕ) (K : Set X) (f : X → V 4 → E) : Prop :=
  ∀ t ∈ K, TendsCOn J (𝓝[K] t) f (f t) Cyl.X

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
