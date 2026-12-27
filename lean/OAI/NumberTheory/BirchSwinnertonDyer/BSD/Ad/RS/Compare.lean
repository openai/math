module
import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Trace

/-! # Comparing sums of energies directly via squared distances

See `Cost.Attained.le`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

variable {X : Type} [TopologicalSpace X] [Surface X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {s : Set X}
  {M : Type*} [MetricSpace M] {f : X → M}

open Complex (I)

structure Cost (X : Type) [MeasurableSpace X] where
  dsq : X → X → ℝ
  mass : Measure X

def cost (f : X → M) : Cost X := ⟨fun x y ↦ dist (f x) (f y)^2, (dir M).mass f⟩
@[simp] lemma cost_dsq (f : X → M) (x y : X) : (cost f).dsq x y = dist (f x) (f y)^2 := rfl
@[simp] lemma cost_mass (f : X → M) : (cost f).mass = (dir M).mass f := rfl

namespace Cost

section
variable {Y : Type} [MeasurableSpace Y] (e e' : Cost Y) (k : ℝ≥0) (x y : Y)

instance : Zero (Cost Y) := ⟨⟨fun _ _ ↦ 0, 0⟩⟩
instance : Add (Cost Y) := ⟨fun e e' ↦ ⟨e.dsq + e'.dsq, e.mass + e'.mass⟩⟩
instance : SMul ℝ≥0 (Cost Y) := ⟨fun k e ↦ ⟨fun x y ↦ k * e.dsq x y, (k:ℝ≥0∞) • e.mass⟩⟩

@[simp] lemma zero_dsq : (0 : Cost Y).dsq x y = 0 := rfl

@[simp] lemma zero_mass : (0 : Cost Y).mass = 0 := rfl
@[simp] lemma add_dsq : (e + e').dsq x y = e.dsq x y + e'.dsq x y := rfl
@[simp] lemma add_mass : (e + e').mass = e.mass + e'.mass := rfl
@[simp] lemma smul_dsq : (k • e).dsq x y = k * e.dsq x y := rfl
@[simp] lemma smul_mass : (k • e).mass = (k:ℝ≥0∞) • e.mass := rfl

end

def Has (e : Cost X) (s : Set X) (P : ℝ → (ℂ → ℝ) → Prop) : Prop :=
  ∀ (c : Chart X) (u : Set ℂ), MeasurableSet u → u ⊆ c.source → MapsTo c u s →
    ∃ m : ℂ → ℝ, AEMeasurable m (volume.restrict u) ∧
      e.mass (c '' u) = (∫⁻ z in u, ENNReal.ofReal (m z)) ∧
      ∀ᵐ z ∂volume.restrict u, 0 ≤ m z ∧ ∃ q : ℂ → ℝ,
        (∀ (v : ℂ) (g : ℝ → ℂ), Tendsto g (𝓝[>] 0) (𝓝 v) →
          Tendsto (fun r ↦ e.dsq (c (z+r • g r)) (c z) / r^2) (𝓝[>] 0) (𝓝 (q v))) ∧
        (∀ v, ‖v‖ = 1 → (q v + q (I*v))/2 ≤ m z) ∧
        P (m z) (fun v ↦ (q v + q (I*v))/2)

def Ready (e : Cost X) (s : Set X) : Prop := Has e s fun _ _ ↦ True
def Attained (e : Cost X) (s : Set X) : Prop := Has e s fun m q ↦ ∃ v, ‖v‖ = 1 ∧ q v = m
def Exact (e : Cost X) (s : Set X) : Prop := Has e s fun m q ↦ ∀ v, ‖v‖ = 1 → q v = m

variable {e e' : Cost X} {P Q R : ℝ → (ℂ → ℝ) → Prop}

section
omit [BorelSpace X] [SecondCountableTopology X]

lemma Has.imp (he : Has e s P) (h : ∀ m q, P m q → Q m q) : Has e s Q := by
  intro c u hu hc hs
  obtain ⟨m,hm,hμ,hq⟩ := he c u hu hc hs
  refine ⟨m,hm,hμ,?_⟩
  filter_upwards [hq] with z hz
  obtain ⟨hm',q,hq,hle,hp⟩ := hz
  exact ⟨hm',q,hq,hle,h _ _ hp⟩

lemma Exact.attained (he : Exact e s) : Attained e s :=
  Has.imp he (fun _ _ h ↦ ⟨1,norm_one,h _ norm_one⟩)

lemma Attained.ready (he : Attained e s) : Ready e s :=
  Has.imp he (fun _ _ _ ↦ trivial)

lemma Exact.ready (he : Exact e s) : Ready e s := he.attained.ready

lemma exact_zero : Exact (0 : Cost X) s := by
  intro c u hu hc hs
  refine ⟨fun _ ↦ 0,aemeasurable_const,by simp,?_⟩
  exact .of_forall fun _ ↦ ⟨le_rfl,fun _ ↦ 0,fun _ _ _ ↦ by simp, by simp, by simp⟩


lemma Has.add (he : Has e s P) (he' : Has e' s Q)
    (h : ∀ m q m' q', P m q → Q m' q' → R (m+m') (q+q')) : Has (e+e') s R := by
  intro c u hu hc hs
  obtain ⟨m,hm,hμ,hq⟩ := he c u hu hc hs
  obtain ⟨m',hm',hμ',hq'⟩ := he' c u hu hc hs
  refine ⟨fun z ↦ m z + m' z, hm.add hm', ?_, ?_⟩
  · rw [add_mass,Measure.add_apply,hμ,hμ',← lintegral_add_left' hm.ennreal_ofReal]
    exact lintegral_congr_ae ((hq.and hq').mono fun _ hz ↦ (ENNReal.ofReal_add hz.1.1 hz.2.1).symm)
  filter_upwards [hq,hq'] with z hz hz'
  obtain ⟨hm,q,hq,hle,hp⟩ := hz
  obtain ⟨hm',q',hq',hle',hp'⟩ := hz'
  refine ⟨add_nonneg hm hm', fun v ↦ q v + q' v, fun v g hg ↦ ?_, fun v hv ↦ ?_, ?_⟩
  · simp_rw [add_dsq,add_div]
    exact (hq _ _ hg).add (hq' _ _ hg)
  · linarith [hle v hv,hle' v hv]
  · convert h _ _ _ _ hp hp' using 1
    funext; simp only [Pi.add_apply]; ring


lemma Ready.add (he : Ready e s) (he' : Ready e' s) : Ready (e+e') s :=
  Has.add he he' (fun _ _ _ _ _ _ ↦ trivial)

lemma Attained.add (he : Attained e s) (he' : Exact e' s) : Attained (e+e') s :=
  Has.add he he' (by rintro _ _ _ _ ⟨v,hv,h⟩ h'; exact ⟨v,hv,congrArg₂ _ h (h' v hv)⟩)

lemma Exact.add_attained (he : Exact e s) (he' : Attained e' s) : Attained (e+e') s :=
  Has.add he he' (by rintro _ _ _ _ h ⟨v,hv,h'⟩; exact ⟨v,hv,congrArg₂ _ (h v hv) h'⟩)

lemma Exact.add (he : Exact e s) (he' : Exact e' s) : Exact (e+e') s :=
  Has.add he he' (fun _ _ _ _ h h' v hv ↦ congrArg₂ _ (h v hv) (h' v hv))

lemma Has.smul (he : Has e s P) (k : ℝ≥0)
    (h : ∀ m q, P m q → Q (k*m) (fun v ↦ k * q v)) : Has (k • e) s Q := by
  intro c u hu hc hs
  obtain ⟨m,hm,hμ,hq⟩ := he c u hu hc hs
  refine ⟨fun z ↦ k*m z, aemeasurable_const.mul hm, ?_, ?_⟩
  · rw [smul_mass,Measure.smul_apply,smul_eq_mul,hμ,← lintegral_const_mul' _ _ (by simp)]
    simp_rw [ENNReal.ofReal_mul k.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  filter_upwards [hq] with z hz
  obtain ⟨hm,q,hq,hle,hp⟩ := hz
  refine ⟨mul_nonneg k.coe_nonneg hm, fun v ↦ k * q v, fun v g hg ↦ ?_, fun v hv ↦ ?_, ?_⟩
  · simp_rw [smul_dsq,mul_div_assoc]
    exact (hq _ _ hg).const_mul _
  · rw [← mul_add, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hle v hv) k.coe_nonneg
  · simp_rw [← mul_add,mul_div_assoc]
    exact h _ _ hp

lemma Ready.smul (he : Ready e s) (k : ℝ≥0) : Ready (k • e) s :=
  Has.smul he k (fun _ _ _ ↦ trivial)

lemma Attained.smul (he : Attained e s) (k : ℝ≥0) : Attained (k • e) s :=
  Has.smul he k (by rintro _ _ ⟨v,hv,h⟩; exact ⟨v,hv,congrArg ((k:ℝ) * ·) h⟩)

lemma Exact.smul (he : Exact e s) (k : ℝ≥0) : Exact (k • e) s :=
  Has.smul he k (fun _ _ h v hv ↦ congrArg ((k:ℝ) * ·) (h v hv))

end

private lemma has_cost (hf : ∀ x ∈ s, NiceAt f x)
    (h : ∀ (g : ℂ → M) z, HasSpeed g z → P (dirDensity g z) (frameSq g z)) :
    Has (cost f) s P := by
  intro c u hu hc hs
  have hl z (hz : z ∈ u) : LipAt (f ∘ c) z := (niceAt_chart c (hc hz)).mp (hf _ (hs hz))
  refine ⟨_,aemeasurable_dirDensity hl,((dir M).patch c f hu hc).trans (dir_mass hu hl),?_⟩
  filter_upwards [ae_hasSpeed_of_lip hl] with z hz
  refine ⟨dirDensity_nonneg _ _,fun v ↦ speed (f ∘ c) z v ^ 2,fun v g hg ↦ ?_,
    fun v hv ↦ hz.frame_unit_le hv,h _ _ hz⟩
  simpa [div_pow,Function.comp_def] using
    (hz.tendsto tendsto_id hg (tendsto_const_nhds (x:=(0:ℂ)))).pow 2

lemma attained_cost (hf : ∀ x ∈ s, NiceAt f x) : Attained (cost f) s :=
  has_cost hf (fun _ _ hz ↦ hz.exists_frame)

lemma ready_cost (hf : ∀ x ∈ s, NiceAt f x) : Ready (cost f) s := (attained_cost hf).ready

lemma exact_cost [CAT0 M] (hf : ∀ x ∈ s, NiceAt f x) : Exact (cost f) s :=
  has_cost hf (fun _ _ hz v hv ↦ by rw [hz.frame,hv,hz.trace,frameSq]; simp)


private lemma tangent {u : Set ℂ} (hu : MeasurableSet u) :
    ∀ᵐ z ∂volume.restrict u, ∀ v : ℂ, ∃ g : ℝ → ℂ, Tendsto g (𝓝[>] 0) (𝓝 v) ∧
      ∀ᶠ r in 𝓝[>] 0, z + r • g r ∈ u := by
  rw [ae_restrict_iff' hu]
  filter_upwards [(lipschitz_infDist_pt u).ae_differentiableAt] with z hz hzu v
  have hm : IsLocalMin (infDist · u) z :=
    Eventually.of_forall fun _ ↦ (infDist_zero_of_mem hzu).le.trans infDist_nonneg
  have hd : HasFDerivAt (infDist · u) (0 : ℂ →L[ℝ] ℝ) z :=
    hm.fderiv_eq_zero ▸ hz.hasFDerivAt
  have ht := tangent_fderiv hd tendsto_id (tendsto_const_nhds (x:=v))
  simp only [infDist_zero_of_mem hzu, sub_zero, zero_apply,id_eq,smul_eq_mul] at ht

  have hex r (hr : (0:ℝ) < r) : ∃ y ∈ u, dist (z+r • v) y < infDist (z+r • v) u + r*r :=
    (infDist_lt_iff ⟨z,hzu⟩).mp (lt_add_of_pos_right _ (by positivity))
  choose! y hy hy' using hex
  refine ⟨fun r ↦ r⁻¹ • (y r-z), tendsto_iff_dist_tendsto_zero.mpr ?_, ?_⟩
  · have ht' := ht.add (tendsto_id.mono_right nhdsWithin_le_nhds)
    rw [add_zero] at ht'
    refine squeeze_zero' (Eventually.of_forall (fun _ ↦ dist_nonneg)) ?_ ht'
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [dist_eq_norm,show r⁻¹ • (y r-z) - v = r⁻¹ • (y r-(z+r • v)) by
      rw [← sub_sub,smul_sub (y:=r • v),inv_smul_smul₀ hr.ne'],
      norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm,dist_comm]
    refine (mul_le_mul_of_nonneg_left (hy' r hr).le (by positivity)).trans ?_
    rw [mul_add,inv_mul_cancel_left₀ hr.ne']
    exact le_rfl
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [smul_inv_smul₀ hr.ne',add_sub_cancel]
    exact hy r hr


lemma Attained.le_local (he : Attained e s) (he' : Ready e' s) (hs : MeasurableSet s)
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, e.dsq y x ≤ e'.dsq y x) :
    e.mass s ≤ e'.mass s := by
  refine measure_le_chart hs fun c u hu hc hm ↦ ?_
  obtain ⟨m,_,hμ,hq⟩ := he c u hu hc hm
  obtain ⟨m',_,hμ',hq'⟩ := he' c u hu hc hm
  rw [hμ,hμ']
  refine lintegral_mono_ae ?_
  filter_upwards [hq,hq',tangent hu,ae_restrict_mem hu] with z hz hz' ht hzu
  obtain ⟨_,q,hq,_,v,hv,he⟩ := hz
  obtain ⟨_,q',hq',hle',_⟩ := hz'
  have hle w : q w ≤ q' w := by
    obtain ⟨g,hg,hu⟩ := ht w
    refine le_of_tendsto_of_tendsto (hq w g hg) (hq' w g hg) ?_
    have H : Tendsto (fun r ↦ c (z+r • g r)) (𝓝[>] 0) (𝓝[s] (c z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(c.continuousAt (hc hzu)).tendsto.comp
        (tendsto_add_tangent z tendsto_id hg), hu.mono fun _ h ↦ hm h⟩
    filter_upwards [H.eventually (h _ (hm hzu))] with r hr using
      div_le_div_of_nonneg_right hr (sq_nonneg _)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← he]
  exact (div_le_div_of_nonneg_right (add_le_add (hle _) (hle _)) (by norm_num)).trans (hle' v hv)


lemma Attained.le (he : Attained e s) (he' : Ready e' s) (hs : MeasurableSet s)
    (h : ∀ x ∈ s, ∀ y ∈ s, e.dsq x y ≤ e'.dsq x y) :
    e.mass s ≤ e'.mass s :=
  he.le_local he' hs (fun x hx ↦ eventually_mem_nhdsWithin.mono fun y hy ↦ h y hy x hx)

end Cost

variable {N : Type*} [MetricSpace N] {g : X → N}

lemma dir_le_local (hs : MeasurableSet s) (hg : ∀ x ∈ s, NiceAt g x) {k : ℝ≥0}
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, dist (f y) (f x) ≤ k * dist (g y) (g x)) :
    (dir M).mass f s ≤ k^2 * (dir N).mass g s := by
  let t := s ∩ {x | NiceAt f x}
  have ht : MeasurableSet t := hs.inter isOpen_niceAt.measurableSet
  have he : s =ᵐ[(dir M).mass f] t := ((dir M).ae_nice f).mono fun _ hx ↦
    propext ⟨fun h ↦ ⟨h,hx⟩,fun h ↦ h.1⟩
  rw [measure_congr he]
  have H : (cost f).mass t ≤ (k^2 • cost g).mass t := by
    refine (Cost.attained_cost (s:=t) (fun _ hx ↦ hx.2)).le_local
      ((Cost.ready_cost (fun x hx ↦ hg x hx.1)).smul _) ht ?_
    intro x hx
    filter_upwards [nhdsWithin_mono x inter_subset_left (h x hx.1)] with y hy

    rw [cost_dsq, Cost.smul_dsq,cost_dsq, NNReal.coe_pow, ← mul_pow]
    exact pow_le_pow_left₀ dist_nonneg hy _
  rw [cost_mass, Cost.smul_mass,cost_mass,ENNReal.coe_pow,Measure.smul_apply,smul_eq_mul] at H
  exact H.trans (mul_le_mul_right (measure_mono inter_subset_left) _)

lemma dir_le (hs : MeasurableSet s) (hg : ∀ x ∈ s, NiceAt g x) {k : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ k * dist (g x) (g y)) :
    (dir M).mass f s ≤ k^2 * (dir N).mass g s :=
  dir_le_local hs hg (fun x hx ↦ eventually_mem_nhdsWithin.mono fun y hy ↦ h y hy x hx)

lemma dir_le' (hs : MeasurableSet s) (hg : ∀ x ∈ s, NiceAt g x)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ dist (g x) (g y)) :
    (dir M).mass f s ≤ (dir N).mass g s := by
  simpa using dir_le (f:=f) (k:=1) hs hg (by simpa)

lemma dir_eq (hs : MeasurableSet s) (hf : ∀ x ∈ s, NiceAt f x) (hg : ∀ x ∈ s, NiceAt g x)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist (g x) (g y)) :
    (dir M).mass f s = (dir N).mass g s :=
  (dir_le' hs hg (fun x hx y hy ↦ (h x hx y hy).le)).antisymm (dir_le' hs hf (fun x hx y hy ↦ (h x hx y hy).ge))

lemma dir_congr {f' : X → M} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, NiceAt f x) (hf' : ∀ x ∈ s, NiceAt f' x)
    (he : EqOn f f' s) :
    (dir M).mass f s = (dir M).mass f' s :=
  dir_eq hs hf hf' (fun _ hx _ hy ↦ congrArg₂ dist (he hx) (he hy))

lemma dir_eq_of_dist_eq (h : ∀ x y, dist (f x) (f y) = dist (g x) (g y)) :
    (dir M).mass f = (dir N).mass g := by
  have hn x : NiceAt f x ↔ NiceAt g x := by
    constructor <;> intro hx <;> refine hx.of_dist_le (C:=1) (.of_forall fun _ ↦ ?_) <;> rw [one_mul,h]
  ext s hs
  let t := s ∩ {x | NiceAt f x}
  have hf : s =ᵐ[(dir M).mass f] t := ((dir M).ae_nice f).mono fun _ hx ↦
    propext ⟨fun h ↦ ⟨h,hx⟩,fun h ↦ h.1⟩
  have hg : s =ᵐ[(dir N).mass g] t := ((dir N).ae_nice g).mono fun x hx ↦
    propext ⟨fun h ↦ ⟨h,(hn x).mpr hx⟩,fun h ↦ h.1⟩
  rw [measure_congr hf, measure_congr hg]
  exact dir_eq (hs.inter isOpen_niceAt.measurableSet) (fun _ hx ↦ hx.2)
    (fun x hx ↦ (hn x).mp hx.2) (fun x _ y _ ↦ h x y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
