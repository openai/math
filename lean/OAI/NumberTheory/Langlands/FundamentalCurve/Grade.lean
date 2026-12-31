module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.LocallyConstant.Basic

/-! Integrate compactly supported profiles against a family of measures,
one supported on each fiber of a locally constant labeling. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Grade

open MeasureTheory
open scoped CompactlySupported

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {I : Type} {𝕜 : Type} [RCLike 𝕜]
  (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]

/-- Label compatible with measures. -/
structure Labels (a : X → I) : Prop where
  lc : IsLocallyConstant a
  mem (i) : ∀ᵐ x ∂(μ i), a x = i

variable {μ} {a : X → I} (h : Labels μ a)

omit [MeasurableSpace X] [BorelSpace X] in
lemma finite_labels (lc : IsLocallyConstant a) {s : Set X} (hs : IsCompact s) :
    (a '' s).Finite := by
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  exact (hs.image lc.continuous).finite_of_discrete

include h

omit [BorelSpace X] [∀ i, IsFiniteMeasure (μ i)] in
lemma Labels.off {i} (f : C_c(X, 𝕜)) (hi : i ∉ a '' tsupport f) :
    ∫ x, f x ∂(μ i) = 0 :=
  (integral_congr_ae (g := fun _ => (0 : 𝕜)) ((h.mem i).mono fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hx' => hi ⟨x,hx',hx⟩))).trans
      (integral_zero _ _)

omit [BorelSpace X] [∀ i, IsFiniteMeasure (μ i)] in
lemma Labels.summable (f : C_c(X, 𝕜)) :
    Summable (fun i => ∫ x, f x ∂(μ i)) :=
  summable_of_hasFiniteSupport ((finite_labels h.lc f.hasCompactSupport).subset
    (fun _ hi => by_contra fun hn => hi (h.off f hn)))

/-- Degree on compactly supported profiles. -/
def Labels.degree : C_c(X, 𝕜) →ₗ[𝕜] 𝕜 where
  toFun f := ∑' i, ∫ x, f x ∂(μ i)
  map_add' f g := by
    rw [← (h.summable f).tsum_add (h.summable g)]
    exact tsum_congr (fun i => integral_add
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport))
  map_smul' c f := by
    change (∑' i, ∫ x, c * f x ∂(μ i)) = c * _
    simp_rw [integral_const_mul, tsum_mul_left]

lemma Labels.degree_sum (f : C_c(X, 𝕜)) {s : Finset I}
    (hs : a '' tsupport f ⊆ s) :
    h.degree f = ∑ i ∈ s, ∫ x, f x ∂(μ i) :=
  tsum_eq_sum fun _ hi => h.off f (fun hj => hi (hs hj))

lemma Labels.degree_mono : Monotone (h.degree (𝕜 := ℝ)) := by
  intro f g le
  exact (h.summable f).tsum_le_tsum
    (fun i => integral_mono
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
      le)
    (h.summable g)

lemma Labels.degree_complex {f : C_c(X, ℝ)} {g : C_c(X, ℂ)}
    (e : ∀ x, g x = f x) :
    h.degree g = h.degree f := by
  change (∑' i, ∫ x, g x ∂(μ i)) = Complex.ofReal (∑' i, ∫ x, f x ∂(μ i))
  rw [Complex.ofReal_tsum]
  simp_rw [e, integral_complex_ofReal]

end OAI.NumberTheory.Langlands.FundamentalCurve.Grade
