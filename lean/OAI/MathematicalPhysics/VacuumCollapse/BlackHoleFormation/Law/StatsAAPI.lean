module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsACoupling

/-!
A few interfaces for manipulating the Brownian couplings.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

set_option autoImplicit false

@[expose] public section

structure PathGood (w : WPath) : Prop where
  growth : ∀ᶠ t in atTop, |w.val t| ≤ t ^ (0.52 : ℝ)
  modulus : ∀ᶠ t in atTop, ∀ s, |s - t| ≤ t ^ (0.9 : ℝ) →
    |w.val s - w.val t| ≤ t ^ (0.47 : ℝ)

/-- Rescale a path in time by a square, in space by signed inverse. -/
def WPath.scale (w : WPath) (c : ℝ) : WPath :=
  ⟨fun t => w ((c ^ 2).toNNReal * t) / c, by fun_prop⟩

lemma WPath.scale_val (w : WPath) (c t : ℝ) :
    (w.scale c).val t = w.val (c ^ 2 * t) / c := by
  rw [val, val, Real.toNNReal_mul (sq_nonneg _)]
  rfl

class WienerAPI : Prop where
  good {μ : Measure WPath} : Wiener μ → ∀ᵐ w ∂μ, PathGood w
  /-- Consequences on the labels from an almost-sure coupling conclusion. No
  measurability requirement on the predicate. -/
  consequence {α : Type} [MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} {G : α → WPath → Prop} {P : α → Prop} :
    Coupling μ G → (∀ x w, PathGood w → G x w → P x) → ∀ᵐ x ∂μ, P x

  /-- Change of labels and units in a coupling. -/
  transport {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [StandardBorelSpace β]
    {μ : Measure α} {G : α → WPath → Prop}
    {f : α → β} {H : β → WPath → Prop} :
    Coupling μ G → ∀ (c : ℝ), c ≠ 0 → Measurable f →
    (∀ᵐ x ∂μ, ∀ w, PathGood w → G x w → H (f x) (w.scale c)) →
    Coupling (μ.map f) H

lemma WPath.scale_one (w : WPath) : w.scale 1 = w := by
  ext; simp [scale]

namespace Coupling

variable [WienerAPI] {α : Type} [MeasurableSpace α] [StandardBorelSpace α]
  {μ : Measure α} {G H : α → WPath → Prop}

lemma rescale (g : Coupling μ G) (c : ℝ) (hc : c ≠ 0)
    (h : ∀ᵐ x ∂μ, ∀ w, PathGood w → G x w → H x (w.scale c)) :
    Coupling μ H :=
  μ.map_id ▸ WienerAPI.transport g c hc measurable_id h

lemma weaken (g : Coupling μ G) (h : ∀ᵐ x ∂μ, ∀ w, PathGood w → G x w → H x w) :
    Coupling μ H :=
  g.rescale 1 one_ne_zero (by simpa only [WPath.scale_one])

end Coupling

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
