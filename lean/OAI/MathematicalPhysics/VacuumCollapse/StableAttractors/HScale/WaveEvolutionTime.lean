module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleBasic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Raw scale continuity, measurability, integration

For ambient data (membership predicate `S.Has s`), we give definitions avoiding
bundling or totalization into `S.Space s`. The convergence, continuity, and measurability
predicates are equivalent to the classical ones with such bundling plus the relevant
membership conditions (eventual or almost everywhere when appropriate). `Prim` and
`intv` are defined coordinatewise, level-independent, for use at levels where the
integrand is integrable.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

variable {α : Type*} {E : Type} [AddCommGroup E] [Module ℂ E] (S : HScale E)

/-- Strong limit at level s. -/
structure Lim (s : ℝ) (f : α → E) (l : Filter α) (x : E) : Prop where
  has : S.Has s x
  ev : ∀ᶠ i in l, S.Has s (f i)
  tendsto : Tendsto (fun i => S.norm s (f i - x)) l (𝓝 0)

/-- Continuous on a set, including membership. -/
def ContOn [TopologicalSpace α] (s : ℝ) (f : α → E) (D : Set α) : Prop :=
  ∀ x ∈ D, S.Lim s f (𝓝[D] x) (f x)

variable [MeasurableSpace α]

/-- AE strong measurability. -/
structure Mble (s : ℝ) (f : α → E) (μ : Measure α) : Prop where
  ae : ∀ᵐ x ∂μ, S.Has s (f x)
  meas (i : S.Idx) : AEMeasurable (fun x => S.read (f x) i) μ

/-- Bochner integrability. -/
structure Intble (s : ℝ) (f : α → E) (μ : Measure α) : Prop where
  mble : S.Mble s f μ
  int : Integrable (fun x => S.norm s (f x)) μ

/-- L¹ norm. -/
def lOne (s : ℝ) (f : α → E) (μ : Measure α) : ℝ :=
  ∫ x, S.norm s (f x) ∂μ

structure Mass (s : ℝ) (f : α → E) (μ : Measure α) (r : ℝ) : Prop where
  intble : S.Intble s f μ
  bound : S.lOne s f μ ≤ r

/-- Interval integral (oriented). -/
def intv (a b : ℝ) (f : ℝ → E) : E :=
  S.write fun i => ∫ x in a..b, S.read (f x) i

/-- Coordinatewise weak derivative equation with traces, on an interval. -/
def Prim (u f : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ i, ∀ a ∈ I, ∀ b ∈ I,
    IntervalIntegrable (fun t => S.read (f t) i) volume a b ∧
    S.read (u b) i = S.read (u a) i + ∫ t in a..b, S.read (f t) i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale
