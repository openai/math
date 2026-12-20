module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTopology

/-!
# Convergence via quantiles

In particular bounded Lipschitz distance, weak convergence and continuity
under convolution.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

variable {ι : Type*} {l : Filter ι} {f : ι → SLaw}

/-- L¹ distance of quantiles (extended by zero when unequal masses). -/
@[expose] def qdist : ℝ := ∫ r, |a.quant r - b.quant r|

lemma qdist_nonneg : 0 ≤ a.qdist b := integral_nonneg (fun _ ↦ abs_nonneg _)
lemma qdist_comm : a.qdist b = b.qdist a := by
  unfold qdist; congr 1; funext; exact abs_sub_comm ..
@[simp] lemma qdist_self : a.qdist a = 0 := by simp [qdist]

lemma qdist_int : Integrable (fun r ↦ |a.quant r - b.quant r|) volume :=
  (a.quant_int.sub b.quant_int).abs

lemma qdist_triangle (c : SLaw) : a.qdist c ≤ a.qdist b + b.qdist c := by
  rw [qdist, qdist, qdist, ← integral_add (a.qdist_int b) (b.qdist_int c)]
  exact integral_mono (a.qdist_int c) ((a.qdist_int b).add (b.qdist_int c))
    (fun r ↦ abs_sub_le _ (b.quant r) _)

lemma qdist_four (c d : SLaw) : |a.qdist b - c.qdist d| ≤ a.qdist c + b.qdist d := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [a.qdist_triangle c b, c.qdist_triangle d b, b.qdist_comm d]
  · linarith [c.qdist_triangle a d, a.qdist_triangle b d, c.qdist_comm a]

lemma TailLE.qdist {a b : SLaw} (h : a.TailLE b) (hm : a.mass = b.mass) :
    a.qdist b = b.moment - a.moment := by
  rw [SLaw.qdist, ← a.integral_quant_eq, ← b.integral_quant_eq,
    ← integral_sub b.quant_int a.quant_int]
  congr 1; funext r
  rw [abs_sub_comm]
  by_cases hr : r ∈ Ioo 0 a.mass
  · exact abs_of_nonneg (sub_nonneg.mpr (h.quant hr))
  · rw [a.quant_of_notMem hr, b.quant_of_notMem (hm ▸ hr), sub_self, abs_zero]

lemma moment_qdist : |a.moment - b.moment| ≤ a.qdist b := by
  rw [← a.integral_quant_eq, ← b.integral_quant_eq, ← integral_sub a.quant_int b.quant_int]
  exact abs_integral_le_integral_abs

lemma integral_quant_center {φ : ℝ → ℝ} (hφ : Integrable φ a.μ) :
    (∫ r, φ (a.quant r) - φ 0) = (∫ x, φ x ∂a.μ) - a.mass * φ 0 := by
  rw [mass, ← smul_eq_mul, ← integral_const, ← integral_sub hφ (integrable_const _)]
  exact a.integral_quant_full (hφ.sub (integrable_const _)) (by simp)

lemma integrable_quant_full {φ : ℝ → ℝ} (hφ : Integrable φ a.μ) (h0 : φ 0 = 0) :
    Integrable (fun r ↦ φ (a.quant r)) volume := by
  have h := (integrable_indicator_iff measurableSet_Ioo).mpr (a.integrable_quant hφ)
  refine h.congr (.of_forall fun r ↦ ?_)
  by_cases hr : r ∈ Ioo 0 a.mass
  · exact indicator_of_mem hr _
  · dsimp only
    rw [indicator_of_notMem hr, a.quant_of_notMem hr, h0]

lemma integrable_quant_center {φ : ℝ → ℝ} (hφ : Integrable φ a.μ) :
    Integrable (fun r ↦ φ (a.quant r) - φ 0) volume :=
  a.integrable_quant_full (hφ.sub (integrable_const _)) (by simp)

lemma lipschitz_qdist_center {φ : ℝ → ℝ} {K : ℝ}
    (h : ∀ x y, |φ x - φ y| ≤ K * |x - y|)
    (ha : Integrable φ a.μ) (hb : Integrable φ b.μ) :
    |((∫ x, φ x ∂a.μ) - a.mass * φ 0) - ((∫ x, φ x ∂b.μ) - b.mass * φ 0)| ≤ K * a.qdist b := by
  rw [← a.integral_quant_center ha, ← b.integral_quant_center hb,
    ← integral_sub (a.integrable_quant_center ha) (b.integrable_quant_center hb),
    qdist, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono ((a.integrable_quant_center ha).sub (b.integrable_quant_center hb)).abs
    ((a.qdist_int b).const_mul K) ?_
  intro r; simpa using h (a.quant r) (b.quant r)

lemma lipschitz_qdist {φ : ℝ → ℝ} {K : ℝ}
    (h : ∀ x y, |φ x - φ y| ≤ K * |x - y|)
    (ha : Integrable φ a.μ) (hb : Integrable φ b.μ) :
    |(∫ x, φ x ∂a.μ) - (∫ x, φ x ∂b.μ)| ≤
      K * a.qdist b + |a.mass - b.mass| * |φ 0| := by
  rw [← abs_mul]
  apply (abs_sub_le _ ((∫ x, φ x ∂b.μ) + (a.mass - b.mass) * φ 0) _).trans
  rw [add_sub_cancel_left]
  refine add_le_add ?_ le_rfl
  exact le_trans (le_of_eq (congrArg abs (by ring))) (a.lipschitz_qdist_center b h ha hb)

lemma call_qdist (t) :
    |a.call t - b.call t| ≤ a.qdist b + |a.mass - b.mass| * max (-t) 0 := by
  have h : ∀ x y, |max (x - t) 0 - max (y - t) 0| ≤ 1 * |x - y| := by
    intro x y; rw [one_mul]
    exact (abs_max_sub_max_le_abs ..).trans_eq (by rw [sub_sub_sub_cancel_right])
  simpa only [call, one_mul, zero_sub, abs_of_nonneg (le_max_right (-t) 0)]
    using a.lipschitz_qdist b h (a.call_int t) (b.call_int t)

lemma call_mul_qdist (c : SLaw) (t) :
    |(a * c).call t - (b * c).call t| ≤ c.mass * a.qdist b + |a.mass - b.mass| * c.call t := by
  rw [call_mul, call_mul]
  have h : ∀ x y, |c.call (t - x) - c.call (t - y)| ≤ c.mass * |x - y| := by
    intro x y; exact (c.call_lip _ _).trans_eq (by rw [sub_sub_sub_cancel_left, abs_sub_comm])
  simpa only [sub_zero, abs_of_nonneg (c.call_nonneg t)]
    using a.lipschitz_qdist b h (a.call_mul_int c t) (b.call_mul_int c t)

variable {a b}

lemma quant_tendsto (h : Tendsto f l (𝓝 a)) {r : ℝ}
    (hr : r ≠ a.mass) (hrq : ∀ q : ℚ, r ≠ a.μ.real (Ici (q : ℝ))) :
    Tendsto (fun i ↦ (f i).quant r) l (𝓝 (a.quant r)) := by
  rcases le_or_gt r 0 with hr0|hr0
  · apply tendsto_const_nhds.congr
    intro i
    exact (a.quant_of_notMem (fun he ↦ hr0.not_gt he.1)).trans
      ((f i).quant_of_notMem (fun he ↦ hr0.not_gt he.1)).symm
  rcases hr.lt_or_gt with hr'|hr'
  · have hra : r ∈ Ioo 0 a.mass := ⟨hr0,hr'⟩
    have hrf : ∀ᶠ i in l, r ∈ Ioo 0 (f i).mass := by
      filter_upwards [h.slMass.eventually (eventually_gt_nhds hr')] with i hi
      exact ⟨hr0,hi⟩
    apply tendsto_order.mpr
    constructor
    · intro x hx
      obtain ⟨q, hxq, hq⟩ := exists_rat_btwn hx
      have hlt := ((a.le_quant_iff hra).mp hq.le).lt_of_ne (hrq q)
      obtain ⟨y,hxy,hyq⟩ := exists_between hxq
      have hy := hlt.trans_le (a.Ici_le_Ioi hyq)
      filter_upwards [hrf, eventually_lt_Ioi h tendsto_const_nhds hy] with i hi hi'
      exact hxy.trans_le (((f i).le_quant_iff hi).mpr (hi'.le.trans ((f i).Ioi_le_Ici _)))
    · intro x hx
      have hx' := (a.quant_lt_iff hra).mp hx
      filter_upwards [hrf, eventually_Ici_lt h tendsto_const_nhds hx'] with i hi hi'
      exact ((f i).quant_lt_iff hi).mpr hi'
  · apply tendsto_const_nhds.congr'
    filter_upwards [h.slMass.eventually (eventually_lt_nhds hr')] with i hi
    exact (a.quant_of_notMem (fun he ↦ hr'.not_gt he.2)).trans
      ((f i).quant_of_notMem (fun he ↦ hi.not_gt he.2)).symm

lemma ae_quant_tendsto (h : Tendsto f l (𝓝 a)) :
    ∀ᵐ r ∂volume, Tendsto (fun i ↦ (f i).quant r) l (𝓝 (a.quant r)) := by
  have hne (x : ℝ) : ∀ᵐ r ∂volume, r ≠ x := by simp [ae_iff]
  filter_upwards [hne a.mass, ae_all_iff.mpr (fun q : ℚ ↦ hne (a.μ.real (Ici (q : ℝ))))]
    with r hr hrq
  exact quant_tendsto h hr hrq

lemma qdist_lim (a : SLaw) : Tendsto (fun b ↦ b.qdist a) (𝓝 a) (𝓝 0) := by
  have h₁ := tendsto_id.slDev (a := a) 0
  have h₂ : Tendsto (fun b : SLaw ↦ ∫ r, |b.quant r| - |b.quant r - a.quant r|) (𝓝 a)
      (𝓝 (∫ r, |a.quant r|)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun r ↦ |a.quant r|)
      (.of_forall fun b ↦ (b.quant_int.abs.sub (b.qdist_int a)).1) _ a.quant_int.abs
    · filter_upwards [ae_quant_tendsto (a := a) tendsto_id] with r hr
      simpa using hr.abs.sub (hr.sub_const (a.quant r)).abs
    · filter_upwards with b
      filter_upwards with r
      rw [Real.norm_eq_abs]
      exact (abs_abs_sub_abs_le_abs_sub ..).trans_eq (by rw [sub_sub_cancel])
  rw [integral_abs_quant_eq] at h₂
  rw [← sub_self (a.dev 0)]
  refine (h₁.sub h₂).congr fun b ↦ ?_
  rw [integral_sub b.quant_int.abs (b.qdist_int a), integral_abs_quant_eq, id_eq, sub_sub_cancel]
  rfl

lemma _root_.Filter.Tendsto.slQdist (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i ↦ (f i).qdist a) l (𝓝 0) :=
  (qdist_lim a).comp h

lemma tendsto_of_qdist (hm : Tendsto (fun i ↦ (f i).mass) l (𝓝 a.mass))
    (hq : Tendsto (fun i ↦ (f i).qdist a) l (𝓝 0)) :
    Tendsto f l (𝓝 a) := by
  apply tendsto_of_call hm
  · rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ moment_qdist ..) hq
  · intro t
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ call_qdist ..) ?_
    simpa using hq.add ((hm.sub_const a.mass).abs.mul_const (max (-t) 0))

@[fun_prop] lemma continuous_qdist {X : Type*} [TopologicalSpace X] {f g : X → SLaw}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ (f x).qdist (g x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ qdist_four ..) ?_
  simpa using (hf.tendsto x).slQdist.add (hg.tendsto x).slQdist

lemma qdist_eq_zero_iff (hm : a.mass = b.mass) : a.qdist b = 0 ↔ a = b := by
  refine ⟨fun h ↦ call_ext fun t ↦ ?_, by rintro rfl; simp⟩
  have := a.call_qdist b t
  rwa [h, hm, sub_self, abs_zero, zero_mul, add_zero, abs_nonpos_iff, sub_eq_zero] at this

lemma tendsto_mul (h : Tendsto f l (𝓝 a)) {g : ι → SLaw} (k : Tendsto g l (𝓝 b)) :
    Tendsto (fun i ↦ f i * g i) l (𝓝 (a * b)) := by
  apply tendsto_of_call
  · simpa only [mass_mul] using h.slMass.mul k.slMass
  · simpa only [moment_mul] using (h.slMoment.mul k.slMass).add (h.slMass.mul k.slMoment)
  intro t
  have h₂ : Tendsto (fun i ↦ (a * g i).call t) l (𝓝 ((a * b).call t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, mul_comm a]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ call_mul_qdist ..) ?_
    simpa using (k.slQdist.const_mul a.mass).add
      ((k.slMass.sub_const b.mass).abs.mul_const (a.call t))
  apply h₂.congr_dist
  apply squeeze_zero (fun _ ↦ dist_nonneg)
    (fun i ↦ (show dist _ _ = |(f i * g i).call t - (a * g i).call t| by
        rw [dist_comm, Real.dist_eq]).trans_le ((f i).call_mul_qdist a (g i) t))
  simpa using (k.slMass.mul h.slQdist).add ((h.slMass.sub_const a.mass).abs.mul (k.slCall t))

instance : ContinuousMul SLaw where
  continuous_mul := continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_mul (continuous_fst.tendsto _) (continuous_snd.tendsto _)

instance : IsTopologicalSemiring SLaw where

private lemma tendsto_dilate_pos (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} {c : ℝ}
    (hg : Tendsto g l (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun i ↦ (f i).dilate (g i)) l (𝓝 (a.dilate c)) := by
  apply tendsto_of_call
  · simpa using h.slMass
  · simpa using hg.mul h.slMoment
  intro t
  have e : (a.dilate c).call t = c * a.call (t / c) := by
    rw [← call_dilate _ hc.le, mul_div_cancel₀ _ hc.ne']
  rw [e]
  refine (hg.mul (h.slCall₂ (tendsto_const_nhds.div hg hc.ne'))).congr' ?_
  filter_upwards [hg.eventually (eventually_gt_nhds hc)] with i hi
  rw [← call_dilate _ hi.le, Pi.div_apply, mul_div_cancel₀ _ hi.ne']

@[simp] lemma dilate_zero (a : SLaw) : a.dilate 0 = (dirac 0).scale a.mass := by
  have hd : (a.dilate 0).dev 0 = 0 := by simpa using a.dev_dilate 0 0
  rw [dev_eq_zero] at hd
  simpa using eq_dirac hd.2 hd.1

lemma _root_.Filter.Tendsto.slDilate (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} {c : ℝ}
    (hg : Tendsto g l (𝓝 c)) :
    Tendsto (fun i ↦ (f i).dilate (g i)) l (𝓝 (a.dilate c)) := by
  rcases lt_trichotomy 0 c with hc|hc|hc
  · exact tendsto_dilate_pos h hg hc
  · subst c
    rw [dilate_zero]
    apply tendsto_dirac_scale a.mass_nonneg
    · simpa only [mass_dilate] using h.slMass
    · have hd (a : SLaw) (c : ℝ) : (a.dilate c).dev 0 = |c| * a.dev 0 := by
        simpa only [mul_zero] using a.dev_dilate c 0
      simpa only [hd, abs_zero, zero_mul] using hg.abs.mul (h.slDev 0)
  · have hd := tendsto_dilate_pos h hg.neg (neg_pos.mpr hc)
    simpa only [Function.comp_def, dilate_neg, reflect_reflect]
      using (continuous_reflect.tendsto _).comp hd

@[fun_prop] lemma continuous_dilate {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).dilate (g x)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hf.tendsto x).slDilate (hg.tendsto x)

lemma integrable_of_growth (a : SLaw) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {A B : ℝ} (h : ∀ x, |φ x| ≤ A + B * |x|) : Integrable φ a.μ :=
  ((integrable_const A).add (a.integrable.abs.const_mul B)).mono' hφ.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact h x)

lemma continuous_integral_of_growth {φ : ℝ → ℝ} (hφ : Continuous φ)
    {A B : ℝ} (h : ∀ x, |φ x| ≤ A + B * |x|) :
    Continuous (fun a : SLaw ↦ ∫ x, φ x ∂a.μ) := by
  have hi (a : SLaw) := a.integrable_of_growth hφ.measurable h
  have ha : 0 ≤ A := (abs_nonneg (φ 0)).trans (by simpa using h 0)
  have hb : 0 ≤ |B| := abs_nonneg _
  have hdiff (x y : ℝ) :
      |φ x - φ y| ≤ (2 * A + (2 * |B|) * |y|) + |B| * |x - y| := by
    have h' (z : ℝ) : |φ z| ≤ A + |B| * |z| :=
      (h z).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)))
    apply (abs_sub _ _).trans
    have hxy : |x| ≤ |x - y| + |y| := by simpa using abs_sub_le x y 0
    linarith [h' x, h' y, mul_le_mul_of_nonneg_left hxy hb]
  apply continuous_iff_continuousAt.mpr
  intro a
  let F (b : SLaw) (r : ℝ) := φ (b.quant r) - φ (a.quant r)
  have iF (b) : Integrable (F b) volume :=
    ((b.integrable_quant_center (hi b)).sub (a.integrable_quant_center (hi a))).congr
      (.of_forall fun r ↦ sub_sub_sub_cancel_right ..)
  have eF (b) : (∫ r, F b r) =
      ((∫ x, φ x ∂b.μ) - b.mass * φ 0) - ((∫ x, φ x ∂a.μ) - a.mass * φ 0) := by
    rw [← b.integral_quant_center (hi b), ← a.integral_quant_center (hi a),
      ← integral_sub (b.integrable_quant_center (hi b)) (a.integrable_quant_center (hi a))]
    congr 1; funext; exact (sub_sub_sub_cancel_right ..).symm
  let G (b : SLaw) (r : ℝ) := max (|F b r| - |B| * |b.quant r - a.quant r|) 0
  have iG (b) : Integrable (G b) volume :=
    ((iF b).abs.sub ((b.qdist_int a).const_mul |B|)).sup (integrable_zero ..)
  have hG : Tendsto (fun b ↦ ∫ r, G b r) (𝓝 a) (𝓝 0) := by
    classical
    rw [← integral_zero ℝ ℝ (μ := volume)]
    let S := Ioo 0 (a.mass + 1)
    apply tendsto_integral_filter_of_dominated_convergence
      (fun r ↦ S.indicator (fun _ ↦ 2 * A) r + (2 * |B|) * |a.quant r|)
      (.of_forall fun b ↦ (iG b).1)
    · filter_upwards [(continuous_mass.tendsto a).eventually
        (eventually_lt_nhds (lt_add_one _))] with b hm
      filter_upwards with r
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G b r from le_max_right ..)]
      by_cases hr : r ∈ S
      · rw [indicator_of_mem hr]
        exact max_le (sub_le_iff_le_add.mpr (hdiff ..)) (by positivity)
      · have qa : a.quant r = 0 :=
          a.quant_of_notMem fun h ↦ hr ⟨h.1, h.2.trans (lt_add_one _)⟩
        have qb : b.quant r = 0 :=
          b.quant_of_notMem fun h ↦ hr ⟨h.1, h.2.trans hm⟩
        simp [G, F, qa, qb, hr]
    · refine Integrable.add ?_ (a.quant_int.abs.const_mul _)
      exact (integrable_indicator_iff measurableSet_Ioo).mpr (integrable_const _)
    · filter_upwards [ae_quant_tendsto (a := a) tendsto_id] with r hr
      simpa [G, F, Function.comp_def] using
        ((((hφ.tendsto _).comp hr).sub_const (φ (a.quant r))).abs.sub
          ((hr.sub_const (a.quant r)).abs.const_mul |B|)).max (tendsto_const_nhds (x := 0))
  have hF : Tendsto (fun b ↦ ∫ r, F b r) (𝓝 a) (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have ht : Tendsto (fun b ↦ (∫ r, G b r) + |B| * b.qdist a) (𝓝 a) (𝓝 0) := by
      simpa using hG.add ((qdist_lim a).const_mul |B|)
    refine squeeze_zero (fun _ ↦ dist_nonneg) ?_ ht
    intro b
    rw [Real.dist_eq, sub_zero, qdist, ← integral_const_mul,
      ← integral_add (iG b) ((b.qdist_int a).const_mul _)]
    exact abs_integral_le_integral_abs.trans (integral_mono (iF b).abs
      ((iG b).add ((b.qdist_int a).const_mul _))
      (fun _ ↦ sub_le_iff_le_add.mp (le_max_left ..)))
  have ht := (hF.add_const ((∫ x, φ x ∂a.μ) - a.mass * φ 0)).add
    ((continuous_mass.tendsto a).mul_const (φ 0))
  simpa only [ContinuousAt, eF, zero_add, sub_add_cancel] using ht


lemma continuous_map_of_growth {φ : ℝ → ℝ} (hφ : Continuous φ)
    {A B : ℝ} (h : ∀ x, |φ x| ≤ A + B * |x|) :
    Continuous (fun a : SLaw ↦ a.map φ (a.integrable_of_growth hφ.measurable h)) := by
  rw [continuous_iff]
  constructor
  · intro t; simp only [call_map]
    apply continuous_integral_of_growth (A := A + |t|) (B := B) (by fun_prop)
    intro x
    rw [abs_of_nonneg (le_max_right ..)]
    exact max_le (by linarith [h x, le_abs_self (φ x), neg_le_abs t])
      (by linarith [h x, abs_nonneg (φ x), abs_nonneg t])
  · intro t; simp only [put_map]
    apply continuous_integral_of_growth (A := A + |t|) (B := B) (by fun_prop)
    intro x
    rw [abs_of_nonneg (le_max_right ..)]
    exact max_le (by linarith [h x, neg_le_abs (φ x), le_abs_self t])
      (by linarith [h x, abs_nonneg (φ x), abs_nonneg t])

end OAI.NumberTheory.BSD.RADCOM.SLaw
