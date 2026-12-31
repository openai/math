module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Commutator

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Five.FastWave

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.Five
namespace Transport

section Integration

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Space-time volume on a bounded time interval. -/
abbrev slab (E : Type) [MeasureSpace E] (T : ℝ) : Measure (ℝ × E × E) :=
  (volume.restrict (Icc 0 T)).prod volume

/-- Free ray (shear) in phase space. -/
def ray (a : ℝ) (z : E × E) : E × E := (z.1 + a • z.2, z.2)

lemma mp_ray (a : ℝ) : MeasurePreserving (ray (E := E) a) volume volume :=
  Measure.measurePreserving_swap.comp <|
    ((MeasurePreserving.id volume).skew_product (g := fun p x : E => x + a • p)
        (measurable_snd.add (measurable_const.smul measurable_fst))
        (Filter.Eventually.of_forall fun _ => map_add_right_eq_self volume _)).comp
      Measure.measurePreserving_swap

lemma same_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {g : X → X} {f : X → ℝ} (hg : MeasurePreserving g μ μ) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∫ x, (f ∘ g) x ∂μ := by
  have hm := hf.aestronglyMeasurable
  rw [← hg.map_eq] at hm
  simpa only [hg.map_eq, Function.comp_apply] using integral_map hg.measurable.aemeasurable hm

lemma fundamental {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, ∃ d, HasDerivAt f d t ∧ d ≤ g t) :
    f T - f 0 ≤ ∫ t in Icc 0 T, g t := by
  have h' (t) (ht : t ∈ Icc 0 T) : HasDerivAt f (deriv f t) t ∧ deriv f t ≤ g t := by
    obtain ⟨d, hd⟩ := h t ht
    rw [hd.1.deriv]
    exact hd
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT
    (fun t ht => (h' t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (h' t (Ioo_subset_Icc_self ht)).1.hasDerivWithinAt) hg
    (fun t ht => (h' t (Ioo_subset_Icc_self ht)).2)

/-- Integrate along measure-preserving characteristics. -/
lemma along_characteristics {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {T : ℝ} (hT : 0 ≤ T) {m : ℝ → X → ℝ} {src : ℝ × X → ℝ} (φ : ℝ → X → X)
    (hm₀ : Integrable (m 0) μ) (hmT : Integrable (m T) μ)
    (hs : Integrable src ((volume.restrict (Icc 0 T)).prod μ))
    (meas : Measurable (Function.uncurry φ))
    (mp : ∀ t, MeasurePreserving (φ t) μ μ)
    (der : ∀ x t, t ∈ Icc 0 T → ∃ d,
      HasDerivAt (fun r => m r (φ r x)) d t ∧ d ≤ src (t, φ t x)) :
    (∫ x, m T x ∂μ) - (∫ x, m 0 x ∂μ) ≤ ∫ t in Icc 0 T, ∫ x, src (t, x) ∂μ := by
  have mp₂ := (MeasurePreserving.id (volume.restrict (Icc 0 T))).skew_product meas
    (Filter.Eventually.of_forall fun t => (mp t).map_eq)
  have hsφ := mp₂.integrable_comp_of_integrable hs
  have he := (mp T).integrable_comp_of_integrable hmT
  have hb := (mp 0).integrable_comp_of_integrable hm₀
  rw [← integral_prod _ hs, same_integral mp₂ hs, integral_prod_symm _ hsφ,
    same_integral (mp T) hmT, same_integral (mp 0) hm₀, ← integral_sub he hb]
  exact integral_mono_ae (he.sub hb) hsφ.integral_prod_right
    (hsφ.prod_left_ae.mono fun x hx => fundamental hT (f := fun t => m t (φ t x)) hx (der x))

lemma integrable_rate (u T : ℝ) :
    IntegrableOn (fun t => (1 + t) ^ (-1 - u)) (Icc (0 : ℝ) T) :=
  ((continuousOn_const.add (continuousOn_id' _)).rpow_const fun _ ht =>
    Or.inl (add_pos_of_pos_of_nonneg one_pos ht.1).ne').integrableOn_Icc

lemma integral_rate_le {u T : ℝ} (hu : 0 < u) (hT : 0 ≤ T) :
    (∫ t in Icc 0 T, (1 + t) ^ (-1 - u)) ≤ u⁻¹ := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_add_left (fun x => x ^ (-1 - u)), add_zero,
    integral_rpow (Or.inr ⟨(sub_lt_self _ hu).ne, ?_⟩)]
  · rw [show -1 - u + 1 = -u by abel, Real.one_rpow, div_neg, ← neg_div,
      neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (add_nonneg zero_le_one hT) _)) hu.le
  · rw [uIcc_of_le (le_add_of_nonneg_right hT)]
    exact fun h => not_le_of_gt zero_lt_one h.1

local notation "SpaceTime" => ℝ × E × E

structure Density (T : ℝ) (m : SpaceTime → ℝ) : Prop where
  integral : Integrable m (slab E T)
  slice (t : ℝ) : Integrable (fun z => m (t, z))

def total (m : SpaceTime → ℝ) (t : ℝ) : ℝ := ∫ z, m (t, z)

/-- Along free rays, the derivative of `m` is ≤ `fee`. -/
def Upper (T : ℝ) (a : ℝ → ℝ) (m fee : SpaceTime → ℝ) : Prop :=
  ∀ z t, t ∈ Icc 0 T → ∃ d,
    HasDerivAt (fun r => m (r, ray (a r) z)) d t ∧ d ≤ fee (t, ray (a t) z)

/-- Specialize to free rays and a power-law error rate. -/
lemma endpoint {T u C : ℝ} (hT : 0 ≤ T) (hu : 0 < u) (hC : 0 ≤ C)
    {a : ℝ → ℝ} (ha : Continuous a)
    {m src : SpaceTime → ℝ} (hm : Density T m)
    (hs : Integrable src (slab E T)) (der : Upper T a m src)
    (high : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      total src t ≤ C * (1 + t) ^ (-1 - u)) :
    total m T ≤ total m 0 + C * u⁻¹ := by
  rw [← sub_le_iff_le_add']
  refine (along_characteristics (m := fun t z => m (t, z)) hT (fun t => ray (a t))
    (hm.slice _) (hm.slice _) hs
    ((measurable_snd.fst.add
      ((ha.measurable.comp measurable_fst).smul measurable_snd.snd)).prodMk measurable_snd.snd)
    (fun t => mp_ray _) der).trans ?_
  refine (integral_mono_ae hs.integral_prod_left
    ((integrable_rate u T).integrable.const_mul C) high).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_rate_le hu hT) hC

lemma abs_integral_fiber_bound {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)] {f g : X × Y → ℝ}
    (hf : Integrable f) (hg : Integrable g) {c : ℝ}
    (h : ∀ x, |∫ y, f (x, y)| ≤ c * ∫ y, g (x, y)) :
    |∫ z, f z| ≤ c * ∫ z, g z := by
  erw [integral_prod _ hf, integral_prod _ hg, ← integral_const_mul]
  exact (abs_integral_le_integral_abs).trans (integral_mono hf.integral_prod_left.abs
    (hg.integral_prod_left.const_mul c) h)

lemma ae_slab (T : ℝ) : ∀ᵐ w ∂slab E T, w.1 ∈ Icc 0 T :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)

def fee (σ δ u : ℝ) (i m e : SpaceTime → ℝ) (w : SpaceTime) : ℝ :=
  σ * i w + δ * (1 + w.1) ^ (-1 - u) * (m w + e w)

lemma fee_le {σ δ r C x m e B K : ℝ} (hσ : |σ| = 1) (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hx : |x| ≤ C * δ * r * m) (hm : m ≤ B) (he : e ≤ K) (hK : 0 ≤ K) :
    σ * x + δ * r * (m + e) ≤ (C + 1) * δ * (B + K) * r := by
  have h : σ * x ≤ C * δ * r * (B + K) := by
    apply (le_abs_self _).trans
    rw [abs_mul, hσ, one_mul]
    exact hx.trans (mul_le_mul_of_nonneg_left (hm.trans (le_add_of_nonneg_right hK))
      (mul_nonneg (mul_nonneg hC hδ) hr))
  exact (add_le_add h (mul_le_mul_of_nonneg_left (add_le_add hm he) (mul_nonneg hδ hr))).trans
    (le_of_eq (by ring))

/-- `i` will be the local effect of interactions (controlled after
integration in momentum). `m`, `e` are auxiliary densities controlling
the kinetic propagation error. -/
lemma budget
    {T u C δ σ B K : ℝ} (hT : 0 ≤ T) (hu : 0 < u) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hσ : |σ| = 1) (hB : 0 ≤ B) (hK : 0 ≤ K)
    {a : ℝ → ℝ} (ha : Continuous a)
    {d i m e : SpaceTime → ℝ} (hd : Density T d)
    (hi : Integrable i (slab E T))
    (hm : Density T m) (he : Density T e)
    (der : Upper T a d (fee σ δ u i m e))
    (comm : ∀ t ∈ Icc 0 T, ∀ x,
      |∫ p, i (t, x, p)| ≤ C * δ * (1 + t) ^ (-1 - u) * ∫ p, m (t, x, p))
    (bm : ∀ t ∈ Icc 0 T, total m t ≤ B)
    (be : ∀ t ∈ Icc 0 T, total e t ≤ K) :
    total d T ≤ total d 0 + ((C + 1) * u⁻¹) * δ * (B + K) := by
  have rr (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (1 + t) ^ (-1 - u) :=
    Real.rpow_nonneg (add_nonneg zero_le_one ht) _
  rw [mul_right_comm (C + 1), mul_right_comm _ u⁻¹]
  refine endpoint hT hu (by positivity) ha hd ?_ der ?_
  · refine (hi.const_mul σ).add ((hm.integral.add he.integral).bdd_mul (c := δ) ?_ ?_)
    · exact (measurable_const.mul
        ((measurable_const.add measurable_fst).pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_slab T] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg hδ (rr _ hw.1))]
      apply mul_le_of_le_one_right hδ
      exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right hw.1)
        ((sub_le_self _ hu.le).trans (neg_nonpos.mpr zero_le_one))
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hi.prod_right_ae] with t ht hit
    have hc : Integrable (fun z => δ * (1 + t) ^ (-1 - u) * (m (t, z) + e (t, z))) :=
      ((hm.slice _).add (he.slice _)).const_mul _
    dsimp only [total, fee]
    rw [integral_add (hit.const_mul σ) hc, integral_const_mul, integral_const_mul,
      integral_add (hm.slice _) (he.slice _)]
    exact fee_le hσ hδ (rr _ ht.1) hC
      (abs_integral_fiber_bound hit (hm.slice _) (comm t ht)) (bm t ht) (be t ht) hK

end Integration

/-! ## Contracted forces -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : System E} {s : Side} {b : ℝ × E × E → ℝ} {T : ℝ}

lemma time_der (s : Side) (t : ℝ) : HasDerivAt s.time (s.time 1) t := by
  cases s
  · exact hasDerivAt_id t
  · exact (hasDerivAt_id t).neg

def contracted (S : System E) (b : ℝ × E × E → ℝ) (w : ℝ × E × E) : ℝ :=
  fderiv ℝ b w (0, 0, S.force w.2.1)

lemma test_upper (hb : IsTest S b)
    (hsup : ∀ t ∈ Icc 0 T, ∀ z, fderiv ℝ b (t, z) (1, s.time 1 • S.field z) ≤ 0) :
    Upper T s.time b (fun w => -(s.time 1 * contracted S b w)) := by
  intro z t ht
  let q := ray (s.time t) z
  have hr : HasDerivAt (fun u => (u, ray (s.time u) z)) (1, s.time 1 • q.2, 0) t :=
    (hasDerivAt_id t).prodMk
      ((((time_der s t).smul_const z.2).const_add z.1).prodMk (hasDerivAt_const t z.2))
  have hd := (hb.smooth.differentiable one_ne_zero (t, q)).hasFDerivAt
  refine ⟨_, hd.comp_hasDerivAt t hr, ?_⟩
  have hv : (1, s.time 1 • q.2, (0 : E)) + s.time 1 • ((0, 0, S.force q.1) : ℝ × E × E)
      = (1, s.time 1 • S.field q) := by
    simp only [System.field, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
  have h := hsup t ht q
  rw [← hv, map_add, map_smul] at h
  exact le_neg_iff_add_nonpos_right.mpr h

lemma contracted_bound (hb : IsTest S b) :
    ∃ L, ∀ w, 0 ≤ w.1 → |contracted S b w| ≤ L := by
  obtain ⟨c, hc, ht⟩ := hb.tangent
  obtain ⟨D, hD⟩ := hb.bound
  let L (p : Pair E S.d) := p.alpha * |p.c| * c ^ (-p.alpha - 1)
  refine ⟨∑ i, |D| * L (S.pair i), ?_⟩
  rintro ⟨t, x, p⟩ h0
  have hw : ((0, 0, S.force x) : ℝ × E × E) = ∑ i, (0, 0, (S.pair i).force x) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_const_zero, System.force]
  unfold contracted
  dsimp only
  rw [hw, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ => ?_
  have hi := mul_nonneg (S.pair i).alpha_pos.le (abs_nonneg (S.pair i).c)
  obtain h | h := le_total c ‖(S.pair i).Q x‖
  · have hu : ‖(S.pair i).force x‖ ≤ L (S.pair i) := by
      rw [Pair.norm_force]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc h
        (sub_nonpos.mpr ((neg_nonpos.mpr (S.pair i).alpha_pos.le).trans zero_le_one))) hi
    exact (hD ..).trans (mul_le_mul (le_abs_self _) hu (norm_nonneg _) (abs_nonneg _))
  · obtain ⟨v, hv⟩ := (S.pair i).force_mem_range x
    change (S.pair i).adj v = _ at hv
    rw [← hv]
    have hzero : fderiv ℝ b (t, x, p) (0, 0, (S.pair i).adj v) = 0 :=
      ht t h0 i x p (h.trans <| le_mul_of_one_le_right hc.le (le_add_of_nonneg_right h0)) v
    rw [hzero, abs_zero]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg hi (Real.rpow_nonneg hc.le _))

variable [MeasurableSpace E] [BorelSpace E]

lemma contracted_meas (hb : IsTest S b) : Measurable (contracted S b) :=
  (((hb.smooth.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
    continuous_snd).measurable.comp <|
    measurable_id.prodMk (measurable_const.prodMk (measurable_const.prodMk
      (S.measurable_force.comp measurable_snd.fst)))

/-! ## Auxiliary estimates -/

lemma kinetic_error {u t δ : ℝ} (hu : u ≤ 1) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (A R : ℂ) :
    δ * (1 + t) ^ (-2 : ℝ) * (⟪A, R⟫_ℂ).re ≤
      δ * (1 + t) ^ (-1 - u) * (‖A‖ ^ 2 + ‖R‖ ^ 2) := by
  have hn : (1 : ℝ) ≤ 1 + t := le_add_of_nonneg_right ht
  have h : |(⟪A, R⟫_ℂ).re| ≤ ‖A‖ ^ 2 + ‖R‖ ^ 2 :=
    (Complex.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) one_le_two)
        (norm_nonneg _)).trans (two_mul_le_add_sq _ _)
  apply (le_abs_self _).trans
  rw [abs_mul, abs_of_nonneg (mul_nonneg hδ (Real.rpow_nonneg (zero_le_one.trans hn) _))]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
      (by rw [show (-2 : ℝ) = -1 - 1 by norm_num]; exact sub_le_sub_left hu (-1))) hδ)
    h (abs_nonneg _) (mul_nonneg hδ (Real.rpow_nonneg (zero_le_one.trans hn) _))

omit [MeasurableSpace E] [BorelSpace E] in
lemma test_norm (hb : IsTest S b) (w) : ‖b w‖ ≤ 1 :=
  (Real.norm_of_nonneg (hb.range _).1).trans_le (hb.range _).2

lemma b_mem (hb : IsTest S b) (t : ℝ) (μ : Measure (E × E)) :
    MemLp (fun z => b (t, z)) ⊤ μ :=
  memLp_top_of_bound
    (hb.smooth.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    1 (.of_forall fun _ => test_norm hb _)

/-! ## Densities from wavefunctions -/

open Packet

variable {h : ℝ}

def ampPath (h : ℝ) (w v : ℝ → Wave E) (u : ℝ × E × E) : ℂ :=
  amp h (w u.1) (v u.1) u.2

lemma mem_ampPath (hh : 0 < h) {w v : ℝ → Wave E}
    (hw : ContinuousOn w (Icc 0 T)) (hv : Continuous v) :
    MemLp (ampPath h w v) 2 (slab E T) := by
  have hc : ContinuousOn (ampPath h w v) (Prod.fst ⁻¹' Icc 0 T) :=
    fun u hu => tendsto_amp h
      ((hw _ hu).comp continuousWithinAt_fst (mapsTo_preimage _ _))
      (hv.continuousAt.comp_continuousWithinAt continuousWithinAt_fst)
      continuousWithinAt_snd
  have hm : AEStronglyMeasurable (ampPath h w v) (slab E T) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (s := Prod.fst ⁻¹' Icc 0 T) (ae_slab T)]
    exact hc.aestronglyMeasurable (measurableSet_Icc.preimage measurable_fst)
  refine (memLp_two_iff_integrable_sq_norm hm).mpr <|
    (integrable_prod_iff (hm.norm.pow 2)).mpr
      ⟨.of_forall fun t => integrable_sq_amp hh (w t) (v t), ?_⟩
  simp only [Pi.pow_apply, norm_pow, norm_norm, ampPath, integral_sq_amp hh]
  exact ((hw.norm.pow 2).mul (hv.norm.pow 2).continuousOn).integrableOn_Icc

def source (h : ℝ) (w v V : ℝ → Wave E) (u : ℝ × E × E) : ℝ :=
  2 / h * (⟪ampPath h w v u, Complex.I * ampPath h w V u⟫_ℂ).re

lemma integrable_source (hh : 0 < h) {w v V : ℝ → Wave E}
    (hw : ContinuousOn w (Icc 0 T)) (hv : Continuous v) (hV : Continuous V) :
    Integrable (source h w v V) (slab E T) :=
  (((mem_ampPath hh hw hV).const_mul Complex.I).integrable_mul
    (mem_ampPath hh hw hv).star).re.const_mul _

open Lens Hamilton

variable {f : Profile E}

def expect (b : ℝ × E × E → ℝ) (f : Profile E) (s : Side) (h t : ℝ) (v : Wave E) : ℝ :=
  ∫ z, b (t, z) ∂sqLaw (transform h (f.win s h t) v)

def mass (f : Profile E) (s : Side) (h : ℝ) (v : ℝ → Wave E) (w : ℝ × E × E) : ℝ :=
  ‖ampPath h (f.win s h) (v ∘ s.time) w‖ ^ 2

lemma expect_total (hh : 0 < h) (t : ℝ) (v : ℝ → Wave E) :
    expect b f s h t (v (s.time t)) = total (b * mass f s h v) t := by
  rw [expect, integral_sqLaw]
  exact integral_congr_ae ((transform_ae hh (f.win s h t) (v (s.time t))).mono fun z hz => by
    dsimp only
    rw [hz, smul_eq_mul, mul_comm]; rfl)

def interaction (S : System E) (b : ℝ × E × E → ℝ) (f : Profile E) (s : Side) (h : ℝ)
    (v : ℝ → Wave E) (A : Wave E →L[ℂ] Wave E) : ℝ × E × E → ℝ :=
  b * source h (f.win s h) (v ∘ s.time) (A ∘ v ∘ s.time) - contracted S b * mass f s h v

lemma Density.weight {m : ℝ × E × E → ℝ} (hm : Density T m) (hb : IsTest S b) :
    Density T (b * m) where
  integral := hm.integral.bdd_mul hb.smooth.continuous.aestronglyMeasurable
    (.of_forall (test_norm hb))
  slice t := (hm.slice t).bdd_mul (b_mem hb t _).aestronglyMeasurable
    (.of_forall fun _ => test_norm hb _)

/-! ## Weighted transport costs -/

/-- Product rule bookkeeping for the ray derivative. -/
lemma product_bound {q r m e α σ j g q' err : ℝ} (hα : 0 ≤ α)
    (hq : 0 ≤ q) (hqr : q ≤ r) (hm : 0 ≤ m) (he : 0 ≤ e)
    (hq' : q' ≤ -(σ * g)) (herr : err ≤ α * (m + e)) :
    q' * m + q * (σ * j + err) ≤ σ * (q * j - g * m) + α * (r * m + r * e) := by
  rw [mul_add, ← add_assoc]
  refine add_le_add ?_ ?_
  · exact (add_le_add (mul_le_mul_of_nonneg_right hq' hm) le_rfl).trans (le_of_eq (by ring))
  · rw [← mul_add, mul_left_comm α]
    exact (mul_le_mul_of_nonneg_left herr hq).trans
      (mul_le_mul_of_nonneg_right hqr (mul_nonneg hα (add_nonneg hm he)))

lemma weighted_upper (hb : IsTest S b)
    (hh : 0 < h) (hs : delta h ∈ Ioc 0 1) (hsub : Subsolution S s b T)
    (k : ℕ) (f : Profile E) {u : ℝ} (hu : u ≤ 1)
    {v : ℝ → Wave E} {A : Wave E →L[ℂ] Wave E} (hv : WeakPDE A h v) :
    let q := penalty b (k + 1) h
    let r := penalty b k h
    Upper T s.time (q * mass f s h v)
      (fee (s.time 1) (delta h) u (interaction S q f s h v A)
        (r * mass f s h v) (r * mass (f.err s) s h v)) := by
  intro q r z t ht
  have hs' : ∀ t ∈ Icc 0 T, ∀ z, fderiv ℝ q (t, z) (1, s.time 1 • S.field z) ≤ 0 := by
    intro t ht z
    unfold q
    rw [penalty_grad hb]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Nat.cast_nonneg _) (penalty_range hb hs _ _).1)
      (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hs.2) (hsub t ht z)))
  obtain ⟨_, hd, hq⟩ := test_upper (penalty_test hb hs (k + 1)) hs' z t ht
  refine ⟨_, hd.mul (Lens.transport f s hh ht.1 hv z.1 z.2), ?_⟩
  have hqr (w) : q w ≤ r w := by
    unfold q penalty
    rw [pow_succ]
    exact mul_le_of_le_one_right (penalty_range hb hs k w).1 (slack_range hb hs w).2
  exact product_bound
    (mul_nonneg hs.1.le (Real.rpow_nonneg (add_nonneg zero_le_one ht.1) _))
    (penalty_range hb hs _ _).1 (hqr _) (sq_nonneg _) (sq_nonneg _) hq
    (kinetic_error hu ht.1 hs.1.le _ _)

def clippedCost (S : System E) (b : ℝ × E × E → ℝ) (s : Side) (h η : ℝ)
    (ψ : Wave E) (k : ℕ) (f : Profile E) (t : ℝ) : ℝ :=
  expect (penalty b k h) f s h t (evolution (S.regPot η) h (s.time t) ψ)

/-- If the costs with power `k` are controlled by `B,K` throughout, the
cost with power `k+1` can increase by at most `C δ (B+K)`. Constants are
uniform in clipping, time, initial vector and profile. -/
lemma step (hb : IsTest S b) (s : Side) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] 0, ∀ᶠ η in 𝓝[>] 0,
      ∀ (ψ : Wave E) (f : Profile E) (T : ℝ), 0 ≤ T → Subsolution S s b T →
        ∀ {B K : ℝ}, 0 ≤ B → 0 ≤ K →
          (∀ t ∈ Icc 0 T, clippedCost S b s h η ψ k f t ≤ B) →
          (∀ t ∈ Icc 0 T, clippedCost S b s h η ψ k (f.err s) t ≤ K) →
          clippedCost S b s h η ψ (k + 1) f T ≤ expect (penalty b (k + 1) h) f s h 0 ψ +
            C * delta h * (B + K) := by
  obtain ⟨C, hC, u, hu, hc⟩ := commutatorEstimate S b hb k
  refine ⟨_, mul_nonneg (add_nonneg hC zero_le_one) (inv_nonneg.mpr hu.1.le), ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin, delta_small zero_lt_one] with h hc hh hs
  filter_upwards [hc, self_mem_nhdsWithin] with η hc hη
  intro ψ f T hT hsub B K hB hK bm be
  let v t := evolution (S.regPot η) h t ψ
  let A := mult (fun y => (S.regPot η y : ℂ))
  have wp := S.wellPosed_regPot hh (le_of_lt hη)
  have hv : WeakPDE A h v := wp.weakPDE (S.regPot_memLp hη) ψ
  have ct : Continuous s.time :=
    continuous_iff_continuousAt.mpr fun t => (time_der s t).continuousAt
  have ht' {t} (ht : t ∈ Icc 0 T) : 0 < 1 + t := add_pos_of_pos_of_nonneg zero_lt_one ht.1
  have hw (g : Profile E) : ContinuousOn (g.win s h) (Icc 0 T) :=
    fun _ ht => (g.continuousAt_win s hh (ht' ht)).continuousWithinAt
  have cv := hv.continuous.comp ct
  have hd (g : Profile E) : Density T (mass g s h v) :=
    ⟨(mem_ampPath hh (hw g) cv).norm.integrable_sq,
      fun t => integrable_sq_amp hh (g.win s h t) (v (s.time t))⟩
  have hσ : |s.time 1| = 1 := by cases s <;> simp
  let q := penalty b (k + 1) h
  have hq : IsTest S q := penalty_test hb hs _
  have hr := penalty_test hb hs k
  have hzero : total (q * mass f s h v) 0 = expect q f s h 0 ψ := by
    rw [← expect_total hh, show s.time 0 = 0 by cases s <;> simp]
    exact congrArg _ (wp.isEvolution.zero ψ)
  rw [clippedCost, expect_total hh T v, ← hzero]
  refine budget hT hu.1 hC hs.1.le hσ hB hK ct ((hd f).weight hq) ?_
    ((hd f).weight hr) ((hd _).weight hr)
    (weighted_upper hb hh hs hsub k f hu.2 hv) ?_ ?_ ?_
  · obtain ⟨L, hL⟩ := contracted_bound hq
    have hj := integrable_source hh (hw f) cv (A.continuous.comp cv)
    exact (hj.bdd_mul hq.smooth.continuous.aestronglyMeasurable
      (.of_forall (test_norm hq))).sub <|
        (hd f).integral.bdd_mul (contracted_meas hq).aestronglyMeasurable
          ((ae_slab T).mono fun w hw => hL w hw.1)
  · intro t ht x
    exact hc t ht.1 _ (f.win_bound s hh (ht' ht)) (f.win_support s hh (ht' ht)) (v (s.time t)) _
      (mult_ae (S.regPot_memLp_complex hη) _) x
  · intro t ht
    rw [← expect_total hh]
    exact bm t ht
  · intro t ht
    rw [← expect_total hh]
    exact be t ht

def weight (f : Profile E) := ‖f.val.toLp 2 volume‖ ^ 2

lemma weight_nonneg (f : Profile E) : 0 ≤ weight f := sq_nonneg _

lemma full (f : Profile E) (s : Side) (h t : ℝ) (v : Wave E) :
    (sqLaw (transform h (f.win s h t) v)).real univ = weight f * ‖v‖ ^ 2 := by
  rw [Measure.real, sqLaw_univ, ENNReal.toReal_ofReal (sq_nonneg _), norm_transform,
    mul_pow, Profile.norm_win, weight]

lemma expect_zero (b : ℝ × E × E → ℝ) (f : Profile E) (s : Side) (h t : ℝ) (v : Wave E) :
    expect (penalty b 0 h) f s h t v = weight f * ‖v‖ ^ 2 := by
  simp only [expect, penalty, pow_zero]
  rw [integral_const, full, smul_eq_mul, mul_one]

lemma cost_zero (S : System E) (b : ℝ × E × E → ℝ) (s : Side) (h η : ℝ) (ψ : Wave E)
    (f : Profile E) (t : ℝ) : clippedCost S b s h η ψ 0 f t = weight f * ‖ψ‖ ^ 2 := by
  rw [clippedCost, expect_zero, LinearIsometryEquiv.norm_map]

/-! ## Endpoint bounds -/

open Asymptotics

lemma initial_le (hb : IsTest S b) (hs : delta h ∈ Ioc 0 1)
    (k : ℕ) (f : Profile E) (s : Side) (v : Wave E) :
    expect (penalty b k h) f s h 0 v ≤ weight f * ‖v‖ ^ 2 * delta h ^ k +
      ‖onSet {z | b (0, z) ≠ 1} (transform h (f.win s h 0) v)‖ ^ 2 := by
  let N := {z | b (0, z) ≠ 1}
  have hN : MeasurableSet N :=
    (measurableSet_eq_fun
      (hb.smooth.continuous.measurable.comp (measurable_const.prodMk measurable_id))
      measurable_const).compl
  have hi : Integrable (N.indicator (1 : E × E → ℝ)) (sqLaw (transform h (f.win s h 0) v)) :=
    (integrable_const _).indicator hN
  rw [norm_onSet_sq hN, ← integral_indicator_one hN, ← full f s h 0 v,
    ← smul_eq_mul, ← integral_const, ← integral_add (integrable_const _) hi]
  refine integral_mono ((b_mem (penalty_test hb hs k) 0 _).integrable le_top)
    ((integrable_const _).add hi) ?_
  intro z
  dsimp only [Pi.add_apply]
  by_cases hz : z ∈ N
  · rw [indicator_of_mem hz]
    exact (penalty_range hb hs k _).2.trans (le_add_of_nonneg_left (pow_nonneg hs.1.le _))
  · have he : b (0, z) = 1 := not_not.mp hz
    rw [indicator_of_notMem hz, add_zero, penalty, slack, he, mul_one, sub_sub_cancel]

lemma final_ge (hb : IsTest S b) (hs : delta h ∈ Ioc 0 1)
    (k : ℕ) (f : Profile E) (s : Side) (t : ℝ) (v : Wave E) :
    ‖onSet {z | b (t, z) = 0} (transform h (f.win s h t) v)‖ ^ 2 ≤
      expect (penalty b k h) f s h t v := by
  let N := {z | b (t, z) = 0}
  have hN : MeasurableSet N :=
    measurableSet_eq_fun
      (hb.smooth.continuous.measurable.comp (measurable_const.prodMk measurable_id))
      measurable_const
  rw [norm_onSet_sq hN, ← integral_indicator_one hN]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hN)
    ((b_mem (penalty_test hb hs k) t _).integrable le_top) ?_
  intro z
  dsimp only
  by_cases hz : z ∈ N
  · rw [indicator_of_mem hz, penalty, slack, show b (t, z) = 0 from hz, mul_zero,
      sub_zero, one_pow, Pi.one_apply]
  · rw [indicator_of_notMem hz]
    exact (penalty_range hb hs k _).1

lemma unclip (hb : IsTest S b) (hh : 0 < h) (hs : delta h ∈ Ioc 0 1)
    {ψ : Wave E} {k : ℕ} {B : ℝ}
    (bound : ∀ᶠ η in 𝓝[>] 0, clippedCost S b s h η ψ k f T ≤ B) :
    ‖onSet {z | b (T, z) = 0} (transform h (f.win s h T)
      (evolution S.pot h (s.time T) ψ))‖ ^ 2 ≤ B := by
  let A := onSet {z | b (T, z) = 0} ∘L transform h (f.win s h T)
  have ht := S.tendsto_evolution_regPot hh (s.time T) ψ
  refine le_of_tendsto (((A.continuous.tendsto _).comp ht).norm.pow 2) ?_
  filter_upwards [bound] with η hη
  exact (final_ge hb hs k f s T _).trans hη

/-! ## All orders on the initial plateau -/

lemma initial_budget {a d x w C D : ℝ} (hw : 0 ≤ w)
    (hh : 0 < h) (hs : delta h ∈ Ioc 0 1) (k : ℕ)
    (ha : a ∈ Icc 0 (C * x)) (hd : d ∈ Icc 0 (D * ‖h ^ k‖ * x)) :
    w * a ^ 2 * delta h ^ k + d ^ 2 ≤
      (w * C ^ 2 + D ^ 2) * delta h ^ k * x ^ 2 := by
  rw [add_mul, add_mul]
  apply add_le_add
  · rw [mul_right_comm (w * C ^ 2), mul_assoc w (C ^ 2), ← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 ha.2 _) hw)
      (pow_nonneg hs.1.le _)
  · refine (pow_le_pow_left₀ hd.1 hd.2 2).trans ?_
    rw [mul_pow, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [Real.norm_of_nonneg (pow_nonneg hh.le _)]
    conv_lhs => rw [← delta_cube hh, ← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one hs.1.le hs.2 (by omega)

variable {ι : Type} {l : Filter ι} {p : ι → ℝ} {A : ι → Wave E →L[ℂ] Wave E}

/-- Power-law bounds on the initial costs. -/
def Seed (b : ℝ × E × E → ℝ) (s : Side) (l : Filter ι) (p : ι → ℝ)
    (A : ι → Wave E →L[ℂ] Wave E) : Prop :=
  ∀ k f, ∃ C, 0 ≤ C ∧ ∀ᶠ i in l, ∀ ψ,
    expect (penalty b k (p i)) f s (p i) 0 (A i ψ) ≤ C * delta (p i) ^ k * ‖ψ‖ ^ 2

lemma seed (hb : IsTest S b) (hp : Tendsto p l (𝓝[>] 0)) (hA : A =O[l] (fun _ => (1 : ℝ)))
    (init : ∀ (f : Profile E) (n : ℕ),
      (fun i => onSet {z | b (0, z) ≠ 1} ∘L
        transform (p i) (f.win s (p i) 0) ∘L A i) =O[l] (fun i => p i ^ n)) :
    Seed b s l p A := by
  intro k f
  obtain ⟨C, hC⟩ := hA.bound
  obtain ⟨D, hD⟩ := (init f k).bound
  refine ⟨_, add_nonneg (mul_nonneg (weight_nonneg f) (sq_nonneg C)) (sq_nonneg D), ?_⟩
  filter_upwards [hp.eventually self_mem_nhdsWithin, hp.eventually (delta_small zero_lt_one),
    hC, hD] with i hh hs hC hD
  intro ψ
  rw [norm_one, mul_one] at hC
  exact (initial_le hb hs k f s (A i ψ)).trans (initial_budget (weight_nonneg f) hh hs k
    ⟨norm_nonneg _, (A i).le_of_opNorm_le hC ψ⟩
    ⟨norm_nonneg _, ContinuousLinearMap.le_of_opNorm_le _ hD ψ⟩)

lemma all_costs (hb : IsTest S b) (hp : Tendsto p l (𝓝[>] 0)) (start : Seed b s l p A) (k : ℕ) :
    ∀ f, ∃ C, 0 ≤ C ∧ ∀ᶠ i in l, ∀ᶠ η in 𝓝[>] 0, ∀ ψ T,
      0 ≤ T → Subsolution S s b T →
        clippedCost S b s (p i) η (A i ψ) k f T ≤ C * delta (p i) ^ k * ‖ψ‖ ^ 2 := by
  induction k with
  | zero =>
    intro f
    obtain ⟨C, hC, h⟩ := start 0 f
    refine ⟨C, hC, ?_⟩
    filter_upwards [h] with i hi
    exact .of_forall fun η ψ T _ _ => by
      rw [cost_zero, ← expect_zero b f s (p i) 0]
      exact hi ψ
  | succ k ih =>
    intro f
    obtain ⟨B, hB, bm⟩ := ih f
    obtain ⟨K, hK, be⟩ := ih (f.err s)
    obtain ⟨C, hC, hc⟩ := step hb s k
    obtain ⟨D, hD, init⟩ := start (k + 1) f
    refine ⟨D + C * (B + K), by positivity, ?_⟩
    filter_upwards [bm, be, hp.eventually hc, init, hp.eventually self_mem_nhdsWithin]
      with i bm be hc init hh
    filter_upwards [bm, be, hc] with η bm be hc
    intro ψ T hT hsub
    have mono (t) (ht : t ∈ Icc 0 T) : Subsolution S s b t :=
      fun u hu => hsub u ⟨hu.1, hu.2.trans ht.2⟩
    have hs := delta_pos hh
    refine (hc (A i ψ) f T hT hsub (by positivity) (by positivity)
      (fun t ht => bm ψ t ht.1 (mono t ht))
      (fun t ht => be ψ t ht.1 (mono t ht))).trans ?_
    refine (add_le_add (init ψ) le_rfl).trans (le_of_eq ?_)
    rw [← add_mul, ← add_mul, add_mul D, add_mul (_ * _) (_ * _), pow_succ]
    congr 1
    ac_rfl

lemma rooted {x C N : ℝ} (hh : 0 < h) (n : ℕ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hx : x ^ 2 ≤ C * delta h ^ (3 * n * 2) * N ^ 2) :
    x ≤ Real.sqrt C * ‖h ^ n‖ * N := by
  rw [pow_mul, pow_mul, delta_cube hh] at hx
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow, mul_pow, Real.sq_sqrt hC, Real.norm_of_nonneg (pow_nonneg hh.le _)]

end Transport

open Transport Packet Lens Asymptotics

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The evolved lens-packet weight where the test is zero can exceed
the initial weight outside `{b = 1}` by at most a vanishing error for unit
vectors. Uniform in observation time. -/
public theorem singleTransport
    (S : System E) (b : ℝ × E × E → ℝ) (hb : IsTest S b) (s : Side) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (ψ : Wave E) (T : ℝ), 0 ≤ T → Subsolution S s b T →
      ‖onSet {z | b (T, z) = 0} (transform h (lensWin s h T)
        (Hamilton.evolution S.pot h (s.time T) ψ))‖ ^ 2 ≤
      ‖onSet {z | b (0, z) ≠ 1} (transform h (lensWin s h 0) ψ)‖ ^ 2 + ε * ‖ψ‖ ^ 2 := by
  let f := basic E
  obtain ⟨C, _, hc⟩ := step hb s 0
  let K := weight f + C * (weight f + weight (f.err s))
  have small := (delta_tendsto.const_mul K).eventually (eventually_le_nhds (by simpa using hε))
  filter_upwards [hc, small, self_mem_nhdsWithin, delta_small zero_lt_one]
    with h hc hsmall hh hs
  intro ψ T hT hsub
  rw [← basic_win, ← basic_win]
  refine unclip hb hh hs (k := 1) ?_
  filter_upwards [hc] with η hc
  have pos (g : Profile E) : 0 ≤ weight g * ‖ψ‖ ^ 2 :=
    mul_nonneg (weight_nonneg _) (sq_nonneg _)
  refine (hc ψ f T hT hsub (pos f) (pos (f.err s))
    (fun _ _ => (cost_zero ..).le) (fun _ _ => (cost_zero ..).le)).trans ?_
  refine (add_le_add (initial_le hb hs 1 f s ψ) le_rfl).trans ?_
  rw [pow_one, add_comm (_ * delta h), add_assoc, mul_right_comm (weight f),
    ← add_mul, ← mul_assoc, ← add_mul, mul_right_comm C, ← add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _))

/-- If images of an operator family are packet-microlocalized to all orders
on the initial plateau, the evolved images avoid the final zero set to all orders. -/
public theorem allTransport (S : System E)
    (s : Side) (b : ℝ × E × E → ℝ) (hb : IsTest S b)
    {ι : Type} (l : Filter ι) (h T : ι → ℝ) (hp : Tendsto h l (𝓝[>] 0))
    (hT : ∀ᶠ i in l, 0 ≤ T i ∧ Subsolution S s b (T i))
    (A : ι → Wave E →L[ℂ] Wave E) (hA : A =O[l] (fun _ => (1 : ℝ)))
    (init : ∀ (f : Profile E) (n : ℕ),
      (fun i => onSet {z | b (0, z) ≠ 1} ∘L
        transform (h i) (f.win s (h i) 0) ∘L A i) =O[l] (fun i => h i ^ n))
    (n : ℕ) :
    (fun i => onSet {z | b (T i, z) = 0} ∘L
      transform (h i) (lensWin s (h i) (T i)) ∘L
      (Hamilton.evolution S.pot (h i) (s.time (T i))).toLinearIsometry.toContinuousLinearMap
      ∘L A i) =O[l] (fun i => h i ^ n) := by
  obtain ⟨C, hC, hc⟩ := all_costs hb hp (seed hb hp hA init) (3 * n * 2) (basic E)
  refine isBigO_iff.mpr ⟨Real.sqrt C, ?_⟩
  filter_upwards [hc, hT, hp.eventually self_mem_nhdsWithin,
    hp.eventually (delta_small zero_lt_one)] with i hc hT hh hs
  rw [← basic_win]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ =>
    rooted hh n hC (norm_nonneg ψ) ?_
  exact unclip hb hh hs (hc.mono fun _ hc => hc ψ (T i) hT.1 hT.2)

end OAI.MathematicalPhysics.NewtonianGravity.Five
