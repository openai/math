module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The universal limiting phase space and random series

Standalone definitions for sharp-cutoff laws.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar

open MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

def waves : Multiplicative ℝ →* (ℝ → Circle) where
  toFun y t := Circle.exp (t * y.toAdd)
  map_one' := funext fun _ => by simp
  map_mul' x y := funext fun t => by simp [mul_add, Circle.exp_add]

def phaseGroup : Subgroup (ℝ → Circle) := waves.range.topologicalClosure

/-- Closure of simultaneous phases, in the full product of circles. -/
def Ω : Type := phaseGroup

instance : CommGroup Ω := inferInstanceAs (CommGroup phaseGroup)
instance : TopologicalSpace Ω := inferInstanceAs (TopologicalSpace phaseGroup)
instance : IsTopologicalGroup Ω := (inferInstance : IsTopologicalGroup phaseGroup)
instance : T2Space Ω := (inferInstance : T2Space phaseGroup)
instance : CompactSpace Ω :=
  isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact
instance : MeasurableSpace Ω := borel Ω
instance : BorelSpace Ω := ⟨rfl⟩

def phase (y : ℝ) : Ω :=
  ⟨waves (.ofAdd y), Subgroup.le_topologicalClosure waves.range ⟨_, rfl⟩⟩

/-- Phase in coordinate `t`. -/
def coord (t : ℝ) (ω : Ω) : ℂ := (ω.1 t : Circle)

/-- Haar probability measure (Borel sets). -/
def μ : Measure Ω := Measure.haarMeasure ⊤

/-- Term in the critical-line random series. At zero this is always zero. -/
def lineTerm (m : ℂ → ℝ) (t : ℝ) (ω : Ω) : ℂ :=
  (m (t * Complex.I) : ℂ) / (t * Complex.I) * coord t ω

def shell (z : ℂ) : ℕ := ⌊Real.log ‖z‖⌋₊

/-- Random-series value. Shell grouping and taking real parts specify a
particular representative; for the conclusions the key characterization
is unconditional convergence in every finite `Lp` (below). -/
def Z (m : ℂ → ℝ) (ω : Ω) : ℝ :=
  ∑' n : ℕ, ∑' t : ℝ, if shell (t * Complex.I) = n then (lineTerm m t ω).re else 0

structure Phases (m : ℂ → ℝ) : Prop where
  measurable : Measurable (Z m)
  odd (ω : Ω) : Z m ω⁻¹ = -Z m ω
  moments (p : ℝ≥0∞) (hp : 1 ≤ p) (hq : p ≠ ∞) : MemLp (Z m) p μ
  series (p : ℝ≥0∞) (hp : 1 ≤ p) (hq : p ≠ ∞) :
    Tendsto (fun s : Finset ℝ => eLpNorm (fun ω => Z m ω - ∑ t ∈ s, lineTerm m t ω) p μ)
      atTop (𝓝 0)

/-- Law with convergence of all finite moments and mixed moments, formulated
by testing against continuous functions with at most polynomial growth.
Sampling is over long intervals starting anywhere at or after 1. -/
structure Samples {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (x : ℝ → E) (z : Ω → E) : Prop where
  left : Measurable x
  right : Measurable z
  tests (f : E → ℝ) (hf : Continuous f)
      (h : ∃ (c : ℝ) (n : ℕ), ∀ v, |f v| ≤ c * (1 + ‖v‖)^n) :
    (∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable (fun y => f (x y)) volume a b) ∧
    Integrable (fun ω => f (z ω)) μ ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ a : ℝ, 1 ≤ a →
      |(∫ y in a..a+L, f (x y))/L - ∫ ω, f (z ω) ∂μ| < ε

/-- Full support of the law. -/
def Full (z : Ω → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → 0 < μ {ω | z ω ∈ Set.Ioo a b}

def increment (z : Ω → ℝ) (h : ℝ) (ω : Ω) : ℝ :=
  z (ω * phase h) - z ω

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar
