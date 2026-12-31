module

public import OAI.NumberTheory.Langlands.TimeGroup.Polar
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.MeasureTheory.Langlands.CircleMeasurableSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Archimedean model kernels

The two sheets in the local contact measure of P2
(fc:contact:local) and P3 §27. We use **symmetric normalization**,
i.e. we include a factor of exp(-x/2) at time x.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.ArchKernel

open NumberTheory.Langlands

open _root_.MeasureTheory

/-- Density on the plus sheet; set to zero at the singularity. -/
def plusDensity (x : ℝ) (u : Circle) : ℝ :=
  Real.exp (-x / 2) / ‖(1 : ℂ) - Real.exp (-x / 2) * (u : ℂ)‖ ^ 2

/-- Density on the minus sheet. -/
def minusDensity (x : ℝ) : ℝ :=
  Real.exp (-x / 2) / (1 + Real.exp (-x))

/-- Plus sheet; full kernel at a complex place. -/
def plus : Measure (TimeGroup Circle) :=
  (TimeGroup.kappa Circle).withDensity fun z ↦ ENNReal.ofReal (plusDensity z.1.toAdd z.2)

/-- Minus sheet; combine with the plus sheet and take half of each for a real place. -/
def minus : Measure (TimeGroup Circle) :=
  (TimeGroup.kappa Circle).withDensity fun z ↦ ENNReal.ofReal (minusDensity z.1.toAdd)

lemma plusDensity_nonneg (x u) : 0 ≤ plusDensity x u := by unfold plusDensity; positivity

lemma minusDensity_pos (x) : 0 < minusDensity x := by unfold minusDensity; positivity

@[fun_prop]
lemma measurable_plusDensity {α : Type*} [MeasurableSpace α] {x : α → ℝ} {u : α → Circle}
    (hx : Measurable x) (hu : Measurable u) : Measurable (fun a ↦ plusDensity (x a) (u a)) := by
  unfold plusDensity; fun_prop

@[fun_prop] lemma continuous_minusDensity : Continuous minusDensity := by
  unfold minusDensity; fun_prop (disch := intro; positivity)

end OAI.ArithmeticGeometry.Langlands.ArchKernel
