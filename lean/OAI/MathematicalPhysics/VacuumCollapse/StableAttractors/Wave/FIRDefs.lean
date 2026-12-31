module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs

/-!
# Linear wave blocks

[V, E2]. One period/slab of coefficients with finitely many
feedback channels. Fields are ambient extensions, in fixed spacetime coordinates.
Acceleration is the full RHS for the second time derivative.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

noncomputable section

/-- Linear finite-channel feedback term. -/
structure LF (ι : Type) where
  sensor : X 4 → Option (Fin 4) → ι → ℝ
  act : X 4 → ι → ℝ

structure LinearBlock (ι : Type) where
  eqn : LinearEq ι
  channels : List (LF ι)

variable {ι : Type} [Fintype ι]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sensor reading of the first jet (including velocity `v` as an independent input). -/
def LF.read (f : LF ι) (u v : X 4 → ι → E) : E :=
  ∫ x, ∑ j, ∑ i, f.sensor x j i • jet u v x j i

def LF.force (f : LF ι) (u v : X 4 → ι → E) (x : X 4) (i : ι) : E :=
  f.act x i • f.read u v

def LinearBlock.force (b : LinearBlock ι) (u v : X 4 → ι → E) : X 4 → ι → E :=
  (b.channels.map fun f => f.force u v).sum

def LinearBlock.vel (b : LinearBlock ι) (u v : X 4 → ι → E) (x : X 4) : ι → E :=
  (b.eqn x).vel u v x + b.force u v x

/-- Full acceleration: local + feedback, specialization to actual velocity. -/
def LinearBlock.acc (b : LinearBlock ι) (u : X 4 → ι → E) : X 4 → ι → E :=
  b.vel u (pd 0 u)
end

/-- LF on closed slab region D. Sensor as an actual spacetime function (not periodized).
Forces with amplitude determined by reading sensor. Strictly delayed. -/
structure LF.Valid (f : LF ι) (k : ℕ∞) (D : Set (X 4)) : Prop where
  sensorCD : ContDiff ℝ k f.sensor
  sensorCompact : HasCompactSupport f.sensor
  sensorSupp : tsupport f.sensor ⊆ interior D
  actCD : COn k f.act D
  delay : ∀ x ∈ tsupport f.sensor, ∀ y ∈ D, f.act y ≠ 0 → x 0 < y 0

structure LinearBlock.Valid (b : LinearBlock ι) (k : ℕ∞) (D : Set (X 4)) : Prop where
  eqnCD : COn k b.eqn D
  good : ∀ x ∈ D, (b.eqn x).p.Good
  channels : ∀ f ∈ b.channels, f.Valid k D

/-- Extra support condition for the inflow case with supported spaces. -/
def LinearBlock.Internal (b : LinearBlock ι) (D : Set (X 4)) : Prop :=
  ∀ f ∈ b.channels, closure ({x | f.act x ≠ 0} ∩ D) ⊆ interior D

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
