module
public import OAI.NumberTheory.BSD.RADCOM.ST.Z
public import OAI.NumberTheory.BSD.RADCOM.LogPrime

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Function Filter Topology Set
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

/-- Vague convergence, via continuous compactly supported real test functions.
Used for locally finite measures on locally compact spaces. -/
def VagueTendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ι : Type*} (μ : ι → Measure X) (l : Filter ι) (ν : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun i ↦ ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν))

/-- Evaluation spaces at a cofinite set of primes. -/
structure EvalBase where
  good : Set Nat.Primes
  cofinite : goodᶜ.Finite
  Ω : good → Type*
  [measurableSpace : ∀ p, MeasurableSpace (Ω p)]
  μ : ∀ p, Measure (Ω p)
  prob : ∀ p, IsProbabilityMeasure (μ p)

attribute [instance] EvalBase.measurableSpace EvalBase.prob

/-- A measurable crossing rotation at each prime of the evaluation base. -/
structure Rotation (B : EvalBase) (G : QGroup) where
  h : ∀ p, B.Ω p → G
  measurable : ∀ p, Measurable (h p)

namespace EvalBase
variable (B : EvalBase)

/-- Pairs (prime, evaluation). -/
abbrev Site := Σ p, B.Ω p

/-- The measure $\beta = \sum \delta_p \mathbb{P}_p$. -/
def β : Measure B.Site :=
  Measure.sum fun p ↦ ENNReal.ofReal (pWeight p.val) • Measure.map (Sigma.mk p) (B.μ p)

end EvalBase

namespace Rotation
variable {B : EvalBase} {G : QGroup} (R : Rotation B G)

/-- Crossing displacement. -/
def α (x : B.Site) : Z G := ⟨logPrime x.1, R.h x.1 x.2⟩

def θ (n : ℝ) (x : B.Site) : Z G := ⟨logPrime x.1 - n, R.h x.1 x.2⟩

/-- The window measure $\mu_n$. -/
def window (n : ℝ) : Measure (Z G) := Measure.map (R.θ n) B.β

def Haar : Prop := VagueTendsto R.window atTop (kappa G)

structure Germ where
  u : Ultrafilter (ℝ × B.Site)
  z : Z G
  time : Tendsto Prod.fst u.toFilter atTop
  tendsto : Tendsto (fun i ↦ R.θ i.1 i.2) u.toFilter (𝓝 z)
  avoid (A : ℝ → Set B.Site) :
    Tendsto (fun n ↦ B.β (A n)) (u.map Prod.fst) (𝓝 0) → ∀ᶠ i in u.toFilter, i.2 ∉ A i.1

end Rotation
end OAI.NumberTheory.BSD.RADCOM
