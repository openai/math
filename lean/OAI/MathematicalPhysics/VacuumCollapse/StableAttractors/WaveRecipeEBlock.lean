module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WaveQSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings

/-!
# Compiling Einstein feedback (V E1, E5)

Convert one block of ER settings into a nonlinear `Recipe`; linearize to
a `LinearBlock` including the feedback. The latter is `Settings.eBlock`,
with local coefficients definitionally those of the local (frozen) metric
equation.

The constraint sensor seems to depend on all other readings, which may be
ill-suited to linearization or a nonlinear Cauchy prescription. But
`C = C_base + gauge - 2 d log` where "gauge" and "log" are respective actuator
outputs (conformal Christoffel formula in dimension 4). So the recipe can
measure the **local** constraint `C_base` instead and account for the rest
explicitly inside the lower order term. This compiles to flat readings, and
preserves a strictly positive delay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace Wave

/-!
## Causal nonlinear finite impulse response (FIR)

Single-block prescription as in [V] E1. A reading vector is obtained from local sensors
by spacetime integration; it enters the *lower* terms of a quasilinear wave symbol.
Require dependence on each reading to start strictly after it can be computed (`Delay`).
On intervals shorter than the delay, the equation is therefore just a local one with fixed
parameters determined by the past. Kept separate from the local-only wave theory.

The integral is on the whole spacetime, with sensors to be compactly supported in the block.
-/

/-- Quasilinear wave recipe; `ι` indexes fields, `χ` readings. -/
structure Recipe (ι χ : Type) where
  wp : X 4 × (ι → ℝ) → WP
  low : (X 4 × (Option (Fin 4) → ι → ℝ)) × (χ → ℝ) → (ι → ℝ)
  sensor : X 4 × (Option (Fin 4) → ι → ℝ) → (χ → ℝ)

namespace Recipe

section
variable {ι χ : Type} (R : Recipe ι χ)

/-- Frozen local law. -/
def freeze (r : χ → ℝ) : QEq ι where
  wp := R.wp
  low p := R.low (p, r)

/-- Reading given first-jet slots. `none`: field value; `some i`: its i-partial. -/
def readJet (g : X 4 → Option (Fin 4) → ι → ℝ) (j : χ) : ℝ :=
  ∫ x, R.sensor (x, g x) j

section
variable [Fintype ι]

/-- Reading on a classical field. -/
def read (u : X 4 → ι → ℝ) : χ → ℝ :=
  R.readJet (jet u (pd 0 u))

/-- Right-hand side of the equation for `∂₀ ∂₀ u`. -/
def acc (u : X 4 → ι → ℝ) (x : X 4) : ι → ℝ :=
  (R.freeze (R.read u)).acc u x

/-- Local part of the linearization (freeze readings). -/
def linear (u : X 4 → ι → ℝ) : LinearEq ι :=
  (R.freeze (R.read u)).linear u

end

/-- Base support of the j-th sensor. -/
def supp (j : χ) : Set (X 4) :=
  closure {x | ∃ g, R.sensor (x, g) j ≠ 0}

/-- Dependence on readings has delay `d`: at `x` the acceleration is the same if we change
any readings not yet available. Readings with empty sensors count as always available. -/
def Delay (D : Set (X 4)) (d : ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ D → ∀ g r s, (∀ j, (∀ y ∈ R.supp j, y 0 + d ≤ x 0) → r j = s j) →
    R.low ((x, g), r) = R.low ((x, g), s)

/-- Independence from readings. -/
def Quiet (D : Set (X 4)) : Prop :=
  ∀ x ∈ D, ∀ g r s, R.low ((x, g), r) = R.low ((x, g), s)

/-- Coefficient regularity on an admissible set of points and field values.
For the lower terms and sensors derivative slots can be arbitrary. -/
structure Reg [Fintype ι] [Fintype χ] (k : ℕ∞) (K : Set (X 4 × (ι → ℝ))) : Prop where
  wp : COn k R.wp K
  low : COn k R.low {p | (p.1.1, p.1.2 none) ∈ K}
  sensor : COn k R.sensor {p | (p.1, p.2 none) ∈ K}

end

variable {ι χ : Type} [Fintype ι] [Fintype χ]

/-- Acceleration residual, including all readings. -/
def resid (R : Recipe ι χ) (g : X 4 → ι → ℝ) (x : X 4) : ι → ℝ :=
  pds [0, 0] g x - R.acc g x

/-- Encode a linear form on first jets as an LF sensor value. -/
def row (A : (Option (Fin 4) → ι → ℝ) →L[ℝ] ℝ) (k : Option (Fin 4)) (i : ι) : ℝ := by
  classical
  exact A (Pi.single k (Pi.single i 1))

/-- Encode a linear map on readings as an LF actuator value for each reading index. -/
def column (A : (χ → ℝ) →L[ℝ] (ι → ℝ)) (j : χ) : ι → ℝ := by
  classical
  exact A (Pi.single j 1)

variable (R : Recipe ι χ) (g : X 4 → ι → ℝ)

/-- Differential of the sensor paired with differential in the reading argument. -/
def lf (j : χ) : LF ι where
  sensor x := row (fderiv ℝ (fun b => R.sensor (x, b) j) (jet g (pd 0 g) x))
  act x := column (fderiv ℝ (fun r => R.low ((x, jet g (pd 0 g) x), r)) (R.read g)) j

/-- Linearization of a recipe. -/
def block : LinearBlock ι where
  eqn := R.linear g
  channels := Finset.univ.toList.map (R.lf g)

end Recipe
end Wave

namespace ER
open Wave

/-! ## Compilation of Einstein settings -/

/-- Regularity and support assumptions for compiling to a wave block. -/
structure BlockOK (k : ℕ∞) (D : Set (X 4)) (s : Settings) (g : TenF) : Prop where
  base : s.RegBase k D
  channels : ∃ d > 0, s.Channels k (interior D) d
  field : COn k g D
  temporal : ∀ x ∈ D, Temporal (unpack (g x))

namespace Ports

/-- Packaged actuator outputs: (auxiliary gain, log-scale gain, stress gain). -/
abbrev Drive := AuxF × ScalF × TenF

/-- One wire of the feedback: sensors on metric and local constraint (in practice
at least one sensor is zero), plus a drive to be multiplied by the reading. -/
structure Port where
  m : TenF
  c : VecF
  drive : Drive

def gauge (ch : Channel IdS (X 4)) : Port where
  m := ch.sensor
  c := 0
  drive := (fun x => Raw.aux 0 0 0 (ch.act x), 0, 0)

def scale (ch : Channel IdS ℝ) : Port where
  m := ch.sensor
  c := 0
  drive := (fun x => Raw.aux (grad4 ch.act x) 0 0 0, ch.act, 0)

def cap (ch : Channel IdS (Ten ℝ)) : Port where
  m := ch.sensor
  c := 0
  drive := (0, 0, ch.act)

def constraint (ch : Channel (Fin 4) (Ten ℝ)) : Port where
  m := 0
  c := ch.sensor
  drive := (0, 0, -ch.act)

def ports (s : Settings) : List Port :=
  s.gauge.map gauge ++ s.scale.map scale ++ s.cap.map cap ++ s.constraint.map constraint

def port (s : Settings) (j : ℕ) : Port :=
  (ports s)[j]?.getD ⟨0, 0, 0⟩

/-- Read metric or local constraint (given base auxiliary data). -/
def senseRaw (p : Port) (x : X 4) (a : Aux ℝ) (J : Option (Fin 4) → Ten ℝ) : ℝ :=
  let c := Raw.C (J none) (invTen (J none)) (fun i => J (some i)) a
  (∑ i, p.m x i * J none i) + ∑ i, p.c x i * c i

def sense (s : Settings) (p : Port) (x : X 4) (J : Option (Fin 4) → Ten ℝ) : ℝ :=
  senseRaw p x (s.base.a x) J

/-- Drive requested by a vector of readings. -/
def drive (s : Settings) {n : ℕ} (r : Fin n → ℝ) : Drive :=
  ∑ j, r j • (port s j.val).drive

def constraintGain (a : AuxF) : VecF :=
  fun x => Raw.b (a x) - (2 : ℝ) • Raw.z (a x)

/-- Fire a given drive. Subtract the constraint-channel response to the extra
constraint produced by the drive. (Negative response to the base constraint will
already be in the drive.) -/
def frozen (s : Settings) (d : Drive) : Frozen where
  a := s.base.a + d.1
  lam x := s.base.lam x * Real.exp (2 * d.2.1 x)
  f := s.base.f + d.2.2 - s.law.ic (constraintGain d.1)

end Ports

/-- Number of ports (reading slots). -/
def Settings.portCount (s : Settings) : ℕ := (Ports.ports s).length

/-- Compiled nonlinear recipe. Pass `n` equal to `s.portCount`. -/
def Settings.recipe (s : Settings) (n : ℕ) : Recipe IdS (Fin n) where
  wp i := wp i.2
  low i := (Ports.frozen s (Ports.drive s i.2)).qeq.low i.1
  sensor i j := Ports.sense s (Ports.port s j.val) i.1 i.2

/-- Linearized Einstein block. -/
def Settings.eBlock (s : Settings) (g : TenF) : LinearBlock IdS where
  eqn := (s.law.freeze g).eWave g
  channels := ((s.recipe s.portCount).block g).channels

end ER

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
