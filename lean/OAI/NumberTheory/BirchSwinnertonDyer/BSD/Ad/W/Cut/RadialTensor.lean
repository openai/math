module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Cut.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Primitive.Local.LocalLimit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Trace

/-!
# Naturality of radial primitives

Use recovery by cuts with a common cutoff factor.
-/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate

namespace W.Cut

section
variable {M N O : Type*} [MetricSpace M] [MetricSpace N] [MetricSpace O]
  [CAT0 M] [CAT0 N] [CAT0 O]
variable {S : Type} [TopologicalSpace S] [Surface S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]

lemma dir_add {f : S → M} {g : S → N} {k : S → O} {s : Set S} (hs : MeasurableSet s)
    (hf : ∀ z ∈ s, NiceAt f z) (hg : ∀ z ∈ s, NiceAt g z) (hk : ∀ z ∈ s, NiceAt k z)
    (hd : ∀ z w, dist (k z) (k w)^2 = dist (f z) (f w)^2 + dist (g z) (g w)^2) :
    (dir O).mass k s = (dir M).mass f s + (dir N).mass g s := by
  rw [← Measure.add_apply]
  refine measure_eq_chart hs fun c t ht hc h => ?_
  have hf' z (hz : z ∈ t) := (niceAt_chart c (hc hz)).mp (hf _ (h hz))
  have hg' z (hz : z ∈ t) := (niceAt_chart c (hc hz)).mp (hg _ (h hz))
  have hk' z (hz : z ∈ t) := (niceAt_chart c (hc hz)).mp (hk _ (h hz))
  rw [Measure.add_apply,(dir O).patch c k ht hc,(dir M).patch c f ht hc,(dir N).patch c g ht hc,
    dir_mass ht hk',dir_mass ht hf',dir_mass ht hg',
    ← lintegral_add_left' (aemeasurable_dirDensity hf').ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [ae_hasSpeed_of_lip hf',ae_hasSpeed_of_lip hg',ae_hasSpeed_of_lip hk'] with z a b d
  have he v : speed (k ∘ c) z v ^ 2 = speed (f ∘ c) z v ^ 2 + speed (g ∘ c) z v ^ 2 := by
    rw [← sub_zero v]
    refine tendsto_nhds_unique_of_eventuallyEq ((d.tendsto_pair ..).pow 2)
      (((a.tendsto_pair ..).pow 2).add ((b.tendsto_pair ..).pow 2))
      (.of_forall fun _ => ?_)
    simp only [div_pow,Function.comp_apply,hd,add_div]
  rw [← ENNReal.ofReal_add (dirDensity_nonneg ..) (dirDensity_nonneg ..),d.trace,a.trace,b.trace,
    he,he,add_add_add_comm,add_div]

lemma tensor_mix {p : M → N → O}
    (hd : ∀ x x' y y', dist (p x y) (p x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2)
    {t} (ht : t ∈ dom) (x x' y y') :
    p (mix t x x') (mix t y y') = mix t (p x y) (p x' y') := by
  refine IsMix.eq_mix ⟨?_,?_⟩ ht
  · rw [← sq_le_sq₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg),hd,mul_pow,hd,
      dist_mix_left ht,dist_mix_left ht,mul_add,mul_pow,mul_pow]
  · rw [← sq_le_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg),hd,mul_pow,hd,
      dist_mix_right ht,dist_mix_right ht,mul_add,mul_pow,mul_pow]

end

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
variable {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
    [MeasurableSpace S] [BorelSpace S]

omit [Surface S] [GoodMetric S] [ConnectedSpace S] in
lemma measure_ext {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ K, IsCompact K → μ.real K = ν.real K) : μ = ν := by
  ext s hs
  rw [hs.measure_eq_iSup_isCompact,hs.measure_eq_iSup_isCompact]
  refine iSup_congr fun K => iSup_congr fun _ => iSup_congr fun hc => ?_
  rw [← ofReal_measureReal (μ:=μ),h K hc,ofReal_measureReal]

lemma iso_closed {p : X → Y} (hp : Preserves p) (hd : Isometry p) (o : X)
    {f : S → X} (hf : ∀ z, NiceAt f z) :
    (radial (p o)).mass (p ∘ f) = (radial o).mass f := by
  have hg z := hd.lipschitzWith.lipAt.comp_nice (hf z)
  have := finite o hf
  have := finite (p o) hg
  refine measure_ext fun K hK => ?_
  obtain ⟨ι,l,_,φ,h⟩ := exists_cuts hK
  refine tendsto_nhds_unique_of_eventuallyEq (h.recover (p o) hK hg) (h.recover o hK hf)
    (.of_forall fun i => ?_)
  have he : field (p o) (p ∘ f) (φ i) = p ∘ field o f (φ i) :=
    funext fun z => (mix_of_isometry hd ((h.shade i).mem z) _ _).symm
  have hn := nice o hf (h.shade i)
  dsimp only
  rw [dir_eq_of_dist_eq (show ∀ z w, dist ((p ∘ f) z) ((p ∘ f) w) = dist (f z) (f w) from
      fun _ _ => hd.dist_eq ..),
    he,hp.energy_eq hd hn,Function.comp_assoc,hp.energy_eq hd (mirror_nice hn)]

variable {R : Type} [TopologicalSpace R] [Surface R] [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]

lemma iso {p : X → Y} (hp : Preserves p) (hd : Isometry p)
    (o : X) (f : R → X) :
    (radial (p o)).mass (p ∘ f) = (radial o).mass f := by
  have h : (Primitive.Store.pull (radial (p o)) hp hd).toCharge = (radial o).toCharge :=
    charge_ext_torus fun _ hf => iso_closed hp hd o hf
  exact congrArg (fun c : Charge X => c.mass f) h

lemma tensor_closed {p : X → Y → Z} (hp : Preserves₂ p)
    (hd : ∀ x x' y y', dist (p x y) (p x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2)
    (x : X) (y : Y) {f : S → X} {g : S → Y} (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z) :
    (radial (p x y)).mass (fun z => p (f z) (g z)) = (radial x).mass f + (radial y).mass g := by
  have hk z : NiceAt (fun z => p (f z) (g z)) z :=
    (tensor_lip hd).lipAt.comp_nice ((hf z).prodMk (hg z))
  have := finite (p x y) hk
  have := finite x hf
  have := finite y hg
  refine measure_ext fun K hK => ?_
  unfold Measure.real
  rw [Measure.add_apply,ENNReal.toReal_add (by finiteness) (by finiteness)]
  obtain ⟨ι,l,_,φ,h⟩ := exists_cuts hK
  refine tendsto_nhds_unique_of_eventuallyEq (h.recover (p x y) hK hk)
    ((h.recover x hK hf).add (h.recover y hK hg)) (.of_forall fun i => ?_)
  dsimp only
  have : IsFiniteMeasure ((dir X).mass f) := ⟨dir_finite hf⟩
  have : IsFiniteMeasure ((dir Y).mass g) := ⟨dir_finite hg⟩
  have he : field (p x y) (fun z => p (f z) (g z)) (φ i) =
      fun z => p (field x f (φ i) z) (field y g (φ i) z) :=
    funext fun z => (tensor_mix hd ((h.shade i).mem z) ..).symm
  have h1 := nice x hf (h.shade i)
  have h2 := nice y hg (h.shade i)
  unfold Measure.real
  rw [dir_add hK.measurableSet (fun z _ => hf z) (fun z _ => hg z) (fun z _ => hk z)
    (fun _ _ => hd ..),ENNReal.toReal_add (by finiteness) (by finiteness),he,hp.energy_eq hd h1 h2,
    show energy ((fun z => p (field x f (φ i) z) (field y g (φ i) z)) ∘ ofMirror) = _
      from hp.energy_eq hd (mirror_nice h1) (mirror_nice h2),add_sub_add_comm,add_div,add_add_add_comm]
  rfl

lemma tensor {p : X → Y → Z} (hp : Preserves₂ p)
    (hd : ∀ x x' y y', dist (p x y) (p x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2)
    (x : X) (y : Y) {s : Set R} (hs : MeasurableSet s) {f g}
    (hf : ∀ z ∈ s, NiceAt f z) (hg : ∀ z ∈ s, NiceAt g z) :
    (radial (p x y)).mass (fun z => p (f z) (g z)) s =
      (radial x).mass f s + (radial y).mass g s := by
  rw [← Measure.add_apply]
  refine measure_eq_local hs fun z hz => ?_
  obtain ⟨q,hq⟩ := patch_exists (T:=Torus) z
  obtain ⟨F,hF,rf⟩ := extend_one q isCompact_singleton (singleton_subset_iff.mpr hq)
    (by simpa using hf z hz) x
  obtain ⟨G,hG,rg⟩ := extend_one q isCompact_singleton (singleton_subset_iff.mpr hq)
    (by simpa using hg z hz) y
  obtain ⟨u,hu,ru⟩ := rf.exists_nhds
  obtain ⟨v,hv,rv⟩ := rg.exists_nhds
  refine ⟨_,inter_mem hu hv,fun t ht _ ht' => ?_⟩
  have r1 := ru.mono (ht'.trans inter_subset_left)
  have r2 := rv.mono (ht'.trans inter_subset_right)
  rw [(r1.post₂ r2 p).mass _ ht,tensor_closed hp hd x y hF hG,Measure.add_apply,Measure.add_apply,
    r1.mass _ ht,r2.mass _ ht]

end W.Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
