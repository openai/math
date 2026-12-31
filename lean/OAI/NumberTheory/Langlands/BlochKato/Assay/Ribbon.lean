module

public import OAI.NumberTheory.Langlands.BlochKato.Assay
public import OAI.NumberTheory.Langlands.UFrame.SpotRates

/-! # Recording derivatives of integrated responses -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Assay

open Filter _root_.MeasureTheory
open scoped Topology RealInnerProductSpace

variable {I V : Type} {U : UFrame I}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Ribbon matching raw responses and their gradient records. -/
@[expose] def Ribbon (U : UFrame I) (f r : I → V → ℝ) : Prop :=
  ∃ g : V, Deriv U f g ∧ ∀ x, Tendsto (fun i => r i x) U.f (𝓝 ⟪g,x⟫)

namespace Ribbon

variable {f r g s : I → V → ℝ}

lemma congr (h : Ribbon U f r)
    (hf : ∀ x, ∀ᶠ i in U.f, f i x = g i x)
    (hr : ∀ x, ∀ᶠ i in U.f, r i x = s i x) :
    Ribbon U g s := by
  obtain ⟨w,d,l⟩ := h
  refine ⟨w,fun x => (d x).congr' (small.eventually_prod.mpr (Eventually.of_forall fun t => ?_)),
    fun x => (l x).congr' (hr x)⟩
  filter_upwards [hf (t • x), hf 0] with i hi hj
  rw [hi,hj]

lemma add (h : Ribbon U f r) (k : Ribbon U g s) :
    Ribbon U (fun i x => f i x + g i x) (fun i x => r i x + s i x) := by
  obtain ⟨w,d,l⟩ := h
  obtain ⟨v,e,m⟩ := k
  refine ⟨w+v,fun x => ?_,fun x => ?_⟩
  · rw [inner_add_left]
    exact ((d x).add (e x)).congr fun i => by ring
  · rw [inner_add_left]; exact (l x).add (m x)

lemma mul (h : Ribbon U f r) (a : ℝ) :
    Ribbon U (fun i x => a * f i x) (fun i x => a * r i x) := by
  obtain ⟨w,d,l⟩ := h
  refine ⟨a • w,fun x => ?_,fun x => ?_⟩
  · rw [real_inner_smul_left]
    exact ((d x).const_mul _).congr fun i => by ring
  · rw [real_inner_smul_left]; exact (l x).const_mul _

lemma neg (h : Ribbon U f r) : Ribbon U (fun i x => -f i x) (fun i x => -r i x) := by
  simpa only [neg_one_mul] using h.mul (-1)

lemma zero : Ribbon U (fun _ (_ : V) => 0) (fun _ _ => 0) := by
  refine ⟨0,fun x => ?_,fun x => ?_⟩ <;> simp

lemma sum {ι : Type} {f r : ι → I → V → ℝ} (d : Finset ι)
    (h : ∀ j, Ribbon U (f j) (r j)) :
    Ribbon U (fun i x => ∑ j ∈ d, f j i x) (fun i x => ∑ j ∈ d, r j i x) := by
  classical
  induction d using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (zero (V := V) (U := U))
  | @insert j d hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

lemma avg (L : Lottery) {f r : L → I → V → ℝ} (h : ∀ j, Ribbon U (f j) (r j)) :
    Ribbon U (fun i x => L.avg fun j => f j i x) (fun i x => L.avg fun j => r j i x) :=
  sum Finset.univ fun j => (h j).mul _

end Ribbon

variable {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}

/-- A pair of integrands giving a ribbon by integration. -/
structure Patch (U : UFrame I) (μ : ∀ i, Measure (Ω i))
    (f r : ∀ i, V → Ω i → ℝ) : Prop where
  raw : ∀ x, ∀ᶠ i in U.f, Integrable (f i x) (μ i)
  recd : ∀ x, ∀ᶠ i in U.f, Integrable (r i x) (μ i)
  ribbon : Ribbon U (fun i x => ∫ z, f i x z ∂μ i) (fun i x => ∫ z, r i x z ∂μ i)

namespace Patch

variable {f r g s : ∀ i, V → Ω i → ℝ}

lemma congr (h : Patch U μ f r)
    (hf : ∀ x, ∀ᶠ i in U.f, ∀ z, f i x z = g i x z)
    (hr : ∀ x, ∀ᶠ i in U.f, ∀ z, r i x z = s i x z) : Patch U μ g s where
  raw x := ((h.raw x).and (hf x)).mono fun _ hi => funext hi.2 ▸ hi.1
  recd x := ((h.recd x).and (hr x)).mono fun _ hi => funext hi.2 ▸ hi.1
  ribbon := h.ribbon.congr
    (fun x => (hf x).mono fun _ e => by rw [funext e])
    (fun x => (hr x).mono fun _ e => by rw [funext e])

lemma add (h : Patch U μ f r) (k : Patch U μ g s) :
    Patch U μ (fun i x z => f i x z + g i x z) (fun i x z => r i x z + s i x z) where
  raw x := ((h.raw x).and (k.raw x)).mono fun _ hi => hi.1.add hi.2
  recd x := ((h.recd x).and (k.recd x)).mono fun _ hi => hi.1.add hi.2
  ribbon := (h.ribbon.add k.ribbon).congr
    (fun x => ((h.raw x).and (k.raw x)).mono fun _ hi => (integral_add hi.1 hi.2).symm)
    (fun x => ((h.recd x).and (k.recd x)).mono fun _ hi => (integral_add hi.1 hi.2).symm)

lemma neg (h : Patch U μ f r) :
    Patch U μ (fun i x z => -f i x z) (fun i x z => -r i x z) where
  raw x := (h.raw x).mono fun _ hi => hi.neg
  recd x := (h.recd x).mono fun _ hi => hi.neg
  ribbon := by simp only [integral_neg]; exact h.ribbon.neg

lemma zero : Patch U μ (fun _ (_ : V) _ => 0) (fun _ _ _ => 0) where
  raw _ := Eventually.of_forall fun _ => integrable_zero ..
  recd _ := Eventually.of_forall fun _ => integrable_zero ..
  ribbon := by simp only [integral_zero]; exact Ribbon.zero

lemma sum {ι : Type} {f r : ι → ∀ i, V → Ω i → ℝ} (d : Finset ι)
    (h : ∀ j, Patch U μ (f j) (r j)) :
    Patch U μ (fun i x z => ∑ j ∈ d, f j i x z) (fun i x z => ∑ j ∈ d, r j i x z) := by
  classical
  induction d using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j d hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

private lemma nested {f : ℝ → I → ℝ} {g : ℝ → ℝ} {h : ℝ}
    (hf : ∀ t, Tendsto (f t) U.f (𝓝 (g t))) (hg : Tendsto g (𝓝[≠] 0) (𝓝 h)) :
    Tendsto (fun p : ℝ × I => f p.1 p.2) (zoom U).f (𝓝 h) := by
  intro s hs
  obtain ⟨u,hu,o,hh⟩ := mem_nhds_iff.mp hs
  refine small.eventually_prod.mpr ?_
  filter_upwards [(hg.mono_left (small_le.trans (nhdsGT_le_nhdsNE _))).eventually (o.mem_nhds hh)]
    with t ht using hf t (mem_of_superset (o.mem_nhds ht) hu)



/-- Patch construction from rates of increments. -/
lemma rates [FiniteDimensional ℝ V] {p : ∀ i, Ω i → ℝ} {R : ∀ i, Ω i → V}
    (hm : U.Thick μ) (hp : U.Tame μ p)
    (h : U.Rates μ (fun x i z => f i x z - f i 0 z) R)
    (hi : ∀ x, ∀ᶠ i in U.f, Integrable (fun z => p i z * f i x z) (μ i)) :
    Patch U μ (fun i x z => p i z * f i x z) (fun i x z => p i z * ⟪R i z,x⟫) := by
  let w (i) (z) := p i z • R i z
  have hw : U.Tame μ w := hp.smul h.rates
  have lim (x) : Tendsto (fun i => ∫ z, p i z * ⟪R i z,x⟫ ∂μ i)
      U.f (𝓝 ⟪U.mean μ w,x⟫) := by
    rw [real_inner_comm]
    refine ((tendsto_const_nhds (x := x)).inner (hw.tendsto_mean hm)).congr' ?_
    filter_upwards [hw.integrable hm] with i hi
    change innerSL ℝ x (∫ z, w i z ∂μ i) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hi]
    simp only [w, map_smul, innerSL_apply_apply, smul_eq_mul, real_inner_comm x]

  refine ⟨hi, fun x => (hp.mul (h.rates.comp (continuous_id'.inner continuous_const))).integrable hm,
    U.mean μ w, fun x => ?_, lim⟩
  rw [← UFrame.mean_eq (lim x)]
  refine nested (U := U)
    (f := fun t i => ((∫ z, p i z * f i (t • x) z ∂μ i) - ∫ z, p i z * f i 0 z ∂μ i) / t)
    ?_ (h.weighted hm hp x).tendsto_slope
  let m (x) := U.mean μ (fun i z => p i z * (f i x z - f i 0 z))
  have zero : m ((0:ℝ) • x) = 0 := UFrame.mean_eq (by simp)
  intro t
  rw [slope_def_field]
  change Tendsto _ U.f (𝓝 ((m (t • x) - m ((0:ℝ) • x)) / (t - 0)))
  rw [zero, sub_zero, sub_zero]
  refine (((hp.mul (h.tame (t • x))).tendsto_mean hm).div_const t).congr' ?_
  filter_upwards [hi (t • x), hi 0] with i hi hj
  simp only [mul_sub, integral_sub hi hj]

end Patch
end OAI.NumberTheory.Langlands.BlochKato.Assay
