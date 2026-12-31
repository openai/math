module

public import OAI.NumberTheory.Langlands.CAT0Mean
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.Langlands.MeanHilbert
import OAI.NumberTheory.Langlands.MeanProduct

/-!
# Jensen's inequality in CAT(0)

Via closed convex epigraphs as in Paper 7 wave-spaces. We allow real
bounds rather than requiring finite values.
-/

public section

namespace OAI.NumberTheory.Langlands

variable {ι X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]
  {s : Finset ι} {w : ι → ℝ} {x : ι → X} {p : X}

lemma IsGeoMean.rel_real (hp : IsGeoMean s w x p)
    (R : X → ℝ → Prop) (hc : IsClosed {z : X × ℝ | R z.1 z.2})
    (hr : ∀ a b, R a b → ∀ c d, R c d → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      R (interp a c t) ((1 - t) * b + t * d))
    (y : ι → ℝ) (h : ∀ i ∈ s, 0 < w i → R (x i) (y i)) :
    R p ((∑ i ∈ s, w i * y i) / ∑ i ∈ s, w i) := by
  apply hp.rel (y := y) (isGeoMean_innerProductSpace hp.weights _) R hc _ h
  · exact mul_div_cancel₀ _ hp.weights.pos.ne'
  · intro a b hab c d hcd t ht ht'
    rw [interp_real _ _ ht ht']
    exact hr a b hab c d hcd t ht ht'

lemma GeoConvexOn.jensen {S : Set X} {f : X → ℝ} (hf : GeoConvexOn S f)
    (hc : LowerSemicontinuousOn f S) (hS : IsClosed S)
    (hp : IsGeoMean s w x p) (hx : ∀ i ∈ s, 0 < w i → x i ∈ S) :
    (∑ i ∈ s, w i) * f p ≤ ∑ i ∈ s, w i * f (x i) := by
  rw [mul_comm, ← le_div_iff₀ hp.weights.pos]
  refine (hp.rel_real (fun a b => a ∈ S ∧ f a ≤ b)
    ((lowerSemicontinuousOn_iff_isClosed_epigraph hS).mp hc) ?_
    (fun i => f (x i)) (fun i hi hi' => ⟨hx i hi hi', le_rfl⟩)).2
  rintro a b ⟨ha, hab⟩ c d ⟨hc, hcd⟩ t ht ht'
  exact ⟨hf.1 ha hc ht ht', (hf.2 ha hc ht ht').trans
    (add_le_add (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left hcd ht))⟩

lemma EGeoConvex.jensen {f : X → EReal} (hf : EGeoConvex f) (hc : LowerSemicontinuous f)
    (hp : IsGeoMean s w x p) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 < w i → f (x i) ≤ y i) :
    f p ≤ ((∑ i ∈ s, w i * y i) / (∑ i ∈ s, w i) : ℝ) :=
  hp.rel_real (fun a b => f a ≤ b)
    (hc.isClosed_epigraph.preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)))
    (fun _ _ ha _ _ hb _ ht => hf ha hb ht) y hy

lemma GeoConcaveOn.jensen {S : Set X} {f : X → ℝ} (hf : GeoConcaveOn S f)
    (hc : UpperSemicontinuousOn f S) (hS : IsClosed S)
    (hp : IsGeoMean s w x p) (hx : ∀ i ∈ s, 0 < w i → x i ∈ S) :
    (∑ i ∈ s, w i) * f p ≥ ∑ i ∈ s, w i * f (x i) := by
  rw [ge_iff_le, mul_comm, ← div_le_iff₀ hp.weights.pos]
  refine (hp.rel_real (fun a b => a ∈ S ∧ f a ≥ b)
    ((upperSemicontinuousOn_iff_isClosed_hypograph hS).mp hc) ?_
    (fun i => f (x i)) (fun i hi hi' => ⟨hx i hi hi', le_rfl⟩)).2
  rintro a b ⟨ha, hab⟩ c d ⟨hc, hcd⟩ t ht ht'
  exact ⟨hf.1 ha hc ht ht', le_trans
    (add_le_add (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left hcd ht)) (hf.2 ha hc ht ht')⟩

lemma EGeoConcave.jensen {f : X → EReal} (hf : EGeoConcave f) (hc : UpperSemicontinuous f)
    (hp : IsGeoMean s w x p) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 < w i → f (x i) ≥ y i) :
    f p ≥ ((∑ i ∈ s, w i * y i) / (∑ i ∈ s, w i) : ℝ) :=
  hp.rel_real (fun a b => f a ≥ b)
    (hc.IsClosed_hypograph.preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)))
    (fun _ _ ha _ _ hb _ ht => hf ha hb ht) y hy

end OAI.NumberTheory.Langlands
