module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Region
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Subexponential estimates in the gate: definitions

For approximate solutions on finite time bands, we formulate two notions of slow growth:
`SlowOn` (pointwise), `SlowSq` (spatial mean square, locally away from the edges). The
constants here are uniform over the bands and times; no uniformity in the gate margin
or the derivative order is needed. We formulate the data (`Tame`) and energy induction
step (`Step`) used by the regularity bootstrap in `Gate.Boot`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology ContDiff

/-- Closed bottom times varying with approximation number; common (excluded) top time. -/
structure Band where
  lo : ℕ → ℝ
  hi : ℝ

def Band.times (b : Band) (n : ℕ) : Set ℝ :=
  Ico (b.lo n) b.hi

/-- Points of the nth slab with gate margin at least `r`. -/
def Band.zone (b : Band) (R : Region) (r : ℝ) (n : ℕ) : Set (V 4) :=
  {x | x 0 ∈ b.times n ∧ r ≤ R.rho x}

/-- Incoming (and bottom) buffer of the nth slab. -/
def Band.feed (b : Band) (R : Region) (n : ℕ) : Set (V 4) :=
  {x ∈ b.zone R 0 n | x ∈ R.inflow ∨ x 0 = b.lo n}

/-- Spatial slice of the gate with margin at least `r`. -/
def Region.slice (R : Region) (r t : ℝ) : Set (V 3) :=
  {z | r ≤ R.rho (tx t z)}

/-- Ancient gate with margin at least `r`. -/
def Region.band (R : Region) (t r : ℝ) : Set (V 4) :=
  {x | x 0 < t ∧ r ≤ R.rho x}

/-- Ancient open gate. -/
def Region.target (R : Region) (t : ℝ) : Set (V 4) :=
  {x | x 0 < t ∧ 0 < R.rho x}

/-- Pointwise slow growth, uniform over the indicated sets. -/
def SlowOn (d : ℕ → Set (V 4)) (f : ℕ → V 4 → ℝ) : Prop :=
  Slow (principal {p : ℕ × V 4 | p.2 ∈ d p.1}) (fun p => p.2 0) (fun p => f p.1 p.2)

/-- Slow growth of squared spatial L² norm on gate slices, for each positive margin. -/
structure SlowSq (b : Band) (R : Region) (f : ℕ → V 4 → ℝ) : Prop where
  cont : ∀ n, ∀ x ∈ b.zone R 0 n, ContinuousAt (f n) x
  slow (r : ℝ) (hr : 0 < r) :
    Slow (principal {p : ℕ × ℝ | p.2 ∈ b.times p.1}) Prod.snd
      (fun p => ∫ z in R.slice r p.2, f p.1 (tx p.2 z) ^ 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularity and growth assumptions on approximants: low norm in the full gate,
every norm in the feed. -/
structure Tame (b : Band) (R : Region) (u : ℕ → V 4 → E) : Prop where
  smooth : ∀ n, ∀ x ∈ b.zone R 0 n, ContDiffAt ℝ ∞ (u n) x
  base : SlowOn (b.zone R 0) (fun n => jnorm 12 (u n))
  feed (m : ℕ) : SlowOn (b.feed R) (fun n => jnorm m (u n))

/-- The energy bootstrap step. -/
def Step (b : Band) (R : Region) (u : ℕ → V 4 → E) : Prop :=
  ∀ m : ℕ, 12 ≤ m →
    SlowSq b R (fun n => jnorm m (u n)) →
    (∀ r : ℝ, 0 < r → SlowOn (b.zone R r) (fun n => jnorm (m - 3) (u n))) →
    SlowSq b R (fun n => jnorm (m + 1) (u n))

/-- Smoothness and slow jet growth in the ancient open gate. -/
structure Smooth (R : Region) (t : ℝ) (v : V 4 → E) : Prop where
  smooth : ∀ x ∈ R.target t, ContDiffAt ℝ ∞ v x
  slow (m : ℕ) (r : ℝ) (hr : 0 < r) :
    Slow (principal (R.band t r)) (fun x => x 0) (jnorm m v)

/-- Bootstrap: the energy induction step suffices for regularity of the ancient limit. -/
class BootAPI : Prop where
  boot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {b : Band} {R : Region} {u : ℕ → V 4 → E} {v : V 4 → E}
      (tame : Tame b R u) (step : Step b R u)
      (lo : Tendsto b.lo atTop atBot)
      (lim : ∀ x ∈ R.target b.hi, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Smooth R b.hi v

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
