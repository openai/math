module

public import OAI.NumberTheory.Langlands.Bose.Nu
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Plane
public import OAI.NumberTheory.Langlands.Tensor.WidthDefs

@[expose] public section
noncomputable section

/-! # Bose measure integration API -/

namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory Filter Topology ArithmeticIntersections.Measurements
open scoped RealInnerProductSpace

structure NuLaw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop where
  mono : Monotone (nu E)
  le : ∀ b, nu E b ≤ Λ E
  tendsto : ∀ {f : E → ℝ}, Integrable f (Λ E) →
    Tendsto (fun b => ∫ z, f z ∂(nu E b)) atTop (𝓝 (∫ z, f z ∂(Λ E)))
  tendsto_zero : ∀ {b}, 0 < b → ∀ {f : E → ℝ}, Integrable f (nu E b) →
    Tendsto (fun b => ∫ z, f z ∂(nu E b)) (𝓝 0) (𝓝 0)
  integrable_sq : ∀ b, Integrable (fun z => ‖z‖ ^ 2) (nu E b)
  integrable_linear : ∀ b {s : Set E}, 0 ∉ closure s →
    IntegrableOn (fun z => 1 + ‖z‖) s (nu E b)
  integrable_call : ∀ b (v : E) {c : ℝ}, 0 < c →
    Integrable (fun z => max (⟪v, z⟫ - c) 0) (nu E b)

class NuAPI : Prop where
  law : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], NuLaw E

end OAI.NumberTheory.Langlands.Bose

/-! ## Slab integration API, cf. Paper I §Y -/

namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory ArithmeticIntersections.Measurements Tensor
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure SlabLaw (u : E) : Prop where
  integrable_linear : ∀ (a : ℝ) {s : Set E}, 0 ∉ closure s →
    IntegrableOn (fun z => 1 + ‖z‖) (s ∩ {z | |⟪u, z⟫| ≤ a}) (Λ E)
  integrable_call : ∀ (v : E) (a : ℝ) {c}, 0 < c →
    IntegrableOn (fun z => max (⟪v, z⟫ - c) 0) {z | |⟪u, z⟫| ≤ a} (Λ E)
  call_le : ‖u‖ = 1 → ∀ (v : E) {a c : ℝ}, 0 ≤ a → 0 < c →
    (∫ z in {z | |⟪u, z⟫| ≤ a}, max (⟪v, z⟫ - c) 0 ∂(Λ E))
      ≤ 4 * ‖v‖ ^ 2 * a / c
  width : ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ s : Finset E,
    (∫ z in {z | |⟪u, z⟫| ∈ Set.Ioo a b}, suppFun s z ∂(Λ E))
      = Real.log (b/a) * meanWidth s
  integrable_norm : ∀ {a b : ℝ}, 0 < a →
    IntegrableOn (fun z => ‖z‖) {z | |⟪u, z⟫| ∈ Set.Ioo a b} (Λ E)
  integrable_supp : ∀ {a b : ℝ}, 0 < a → ∀ s : Finset E,
    IntegrableOn (suppFun s) {z | |⟪u, z⟫| ∈ Set.Ioo a b} (Λ E)

class SlabAPI : Prop where
  law : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u : E},
      u ≠ 0 → SlabLaw u

end OAI.NumberTheory.Langlands.Bose
