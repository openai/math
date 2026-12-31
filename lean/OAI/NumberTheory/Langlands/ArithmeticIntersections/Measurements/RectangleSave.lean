module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI

/-!
# Branch saving: rectangular integral box
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory NumberField
open scoped ENNReal RealInnerProductSpace

/-- Version of `Window.SaveLaws.save_box` for unequal sides. -/
class RectangleSave [semiOutParam VerticalSystem] : Prop where
  save_rectangle {p : ℕ} [Fact p.Prime] {N L X : Type} [Nontrivial N] [Finite X]
      [Finite L] [Nonempty L]
      (w : Window p N)
      {s : w.State L} {t} {x : L → X} (hx : w.Held s (0,t) x)
      (a : Apt N) (v : Plane) {u : Plane} (hu : u ≠ 0) {r : ℝ} (hr : 0 < r)
      {K : Type} [Field K] [NumberField K] (σ : K →+* Cp p)
      {ι : Type} [Finite ι] (e : Module.Basis ι ℤ (𝓞 K))
      (m : ℕ) {M : ι → ℕ} (hM : ∀ j, M j ≠ 0)
      (hp : ∀ j, p^m ∣ M j) (y : X → 𝓞 K)
      (hbox : ∀ j, ∃ c : ℤ, ∀ i, e.repr (y i) j ∈ Set.Ico c (c + M j))
      {Y : Type} [Finite Y] (z : L → Y) (hz : ∀ i j, y (x i) = y (x j) → z i = z j) :
    w.gap s (w.record (a.atTime t v) z) ≤
    ∫⁻ q in slab u r (p*r),
      ENNReal.ofReal ((∑ᶠ j, Real.log (M j)) / Real.log p - m) *
        (ENNReal.ofReal ⟪v,q⟫ - ⨅ j, (w.spectrum s).full a t x
          (fun i => e.repr (y i) j) q) +
      (m : ℝ≥0∞) *
        (ENNReal.ofReal ⟪v,q⟫ - (w.spectrum s).profile a t x (Reading.arith σ m y) q)
      ∂Λ Plane

namespace Window
export RectangleSave (save_rectangle)
end Window
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
