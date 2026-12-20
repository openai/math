module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Mix
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Deconvolve
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Dense

/-!
# Uniform price budget for an interval panel

A panel is a pair of normalized wave features times the frequency
factor, cut by a short open interval. Construct it by convolving the
bump then clipping to a standard band. Other panels are then obtained
by translation and intersection.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase}

/-- Frequency step, 0.05. -/
def step : ℝ := 1/20

lemma step_pos : 0 < step := by unfold step; norm_num
lemma step_small : step ≤ 0.54 := by unfold step; norm_num

abbrev Tiny := {q : ℍ // ‖q‖ ≤ 1/8}

namespace Panel

open Deconvolve

variable (I : Band) (q r : Tiny)

def indicator (G : QGroup) (I : Band) : Profile G :=
  (I.box 1).profile

lemma local_indicator : Local I (indicator G I) :=
  ⟨(I.box 1).lsc_profile, (I.box 1).support_profile_subset⟩

lemma indicator_mem {z : Z G} (hz : z ∈ I.strip) : indicator G I z = 1 := by
  rw [indicator, (I.box 1).profile_of_mem hz]
  simp

lemma indicator_out {z : Z G} (hz : z ∉ I.strip) : indicator G I z = 0 :=
  (I.box 1).profile_of_notMem hz

def weight (z : Z G) : ℝ := angular q r z.g / z.R

lemma continuous_weight : Continuous (weight q r (G := G)) := by
  unfold weight angular
  exact Continuous.div (by fun_prop) Z.continuous_R (fun z => z.R_ne_zero)

lemma weight_nonneg (z : Z G) : 0 ≤ weight q r z :=
  div_nonneg ((show (0:ℝ) ≤ 1/4 by norm_num).trans
    (angular_range q.property r.property _).1) z.R_pos.le

/-- Panel profile. -/
def panel : Profile G :=
  (indicator G I).weight _ (continuous_weight q r) (weight_nonneg q r)

lemma panel_mem {z : Z G} (hz : z ∈ I.strip) : panel I q r z = weight q r z := by
  change weight q r z * indicator G I z = _
  rw [indicator_mem I hz, mul_one]

lemma panel_out {z : Z G} (hz : z ∉ I.strip) : panel I q r z = 0 := by
  change weight q r z * indicator G I z = _
  rw [indicator_out I hz, mul_zero]

lemma local_panel : Local I (panel I q r (G := G)) :=
  ⟨(local_indicator I).lsc.weight _ _, fun _ h => by_contra fun hn => h (panel_out I q r hn)⟩

variable (m : Model B G)

lemma can_indicator : ∃ c, m.Can I (indicator G I) c := by
  have he : square (indicator G I) = indicator G I := by
    ext z
    rw [square_apply]
    by_cases h : z ∈ I.strip
    · rw [indicator_mem I h, one_pow]
    · rw [indicator_out I h]; simp
  rw [← he]
  apply m.can_square (local_indicator _)
  rw [m.ξ_box (local_indicator _).lsc (show indicator G I ≤ (I.box 1).profile from le_rfl)]
  exact m.collision.box _

def base := Band.ofEll 0 step step_pos step_small

def small : Band := ⟨-step,step, by linarith [step_pos], by unfold step; norm_num⟩

def big : Band :=
  ⟨-(4*step),4*step, by linarith [step_pos], by unfold step; norm_num⟩

lemma base_le : base ≤ big := by
  simp [Band.le_def, base, big]
  constructor <;> linarith [step_pos]

lemma bump :
    ∃ U : Profile G, U.comass = 1 ∧ U.support ⊆ narrow G ∧ ∃ c, m.Can small U c := by
  have hs : (1 : Z G) ∈ small.strip := ⟨neg_lt_zero.mpr step_pos, step_pos⟩
  obtain ⟨P,hp,hps,hp1,a,hpa,hfin⟩ :=
    m.collision.bump (inter_mem (small.isOpen_strip.mem_nhds hs) narrow_mem)
  have hp' : Local small P := ⟨hp,hps.trans inter_subset_left⟩
  obtain ⟨d,hd⟩ := m.can_square hp' ((m.ξ_box hp hpa).trans_ne hfin)
  have hm : 0 < (square P).comass := by
    rw [← Profile.mass_rev]
    refine hd.lsc.rev.mass_pos (fun he => ?_)
    have he1 : (square P).rev 1 = (0 : Profile G) 1 := by rw [he]
    simp [Profile.rev_apply, hp1.ne'] at he1
  refine ⟨(square P).scale (square P).comass⁻¹,
    by rw [Profile.comass_scale_of_nonneg _ (by positivity), inv_mul_cancel₀ hm.ne'],
    ?_, _, hd.scale (by positivity)⟩
  rw [Profile.support_scale _ (by positivity)]
  intro z hz
  have : z ∈ P.support := by
    intro he; exact hz (by rw [square_apply, he]; simp)
  exact (hps this).2

def K : Set (Z G) := Z.t ⁻¹' Icc (-(2*step)) (2*step)

lemma compact_K : IsCompact (K (G := G)) := Z.isCompact_t isCompact_Icc

lemma small_le {y : Z G} (hy : y ∈ K) : small.translate y.t ≤ big := by
  change -(4*step) ≤ -step + y.t ∧ step + y.t ≤ 4*step
  constructor <;> linarith [hy.1, hy.2, step_pos]

def Cloud (U : Profile G) (f : G → ℝ) (y : Z G) : Profile G :=
  (U.rt y).scale (f y.g / y.R)

lemma cloud_cont (U : Profile G) {f : G → ℝ} (hf : Continuous f) :
    Continuous (Cloud U f) :=
  Profile.continuous_scale
    (Profile.continuous_rt continuous_const continuous_id)
    ((hf.comp Z.continuous_g).div Z.continuous_R (fun _ => Z.R_ne_zero _))

lemma cloud_meas (U : Profile G) {f : G → ℝ} (hf : Continuous f) :
    Measurable (fun x : Z G × Z G => Cloud U f x.1 x.2) := by
  simp only [Cloud, Profile.scale_apply, Profile.rt_apply]
  exact (measurable_const.max
    (((hf.comp Z.continuous_g).measurable.div Z.continuous_R.measurable).comp measurable_fst)).mul
      (U.measurable.comp (measurable_snd.mul measurable_fst.inv))

lemma cloud_can {U : Profile G} {f : G → ℝ} {c : ℝ}
    (hU : m.Can small U c) (hf : ∀ g, f g ∈ Icc 0 5) {y : Z G} (hy : y ∈ K) :
    m.Can big (Cloud U f y) (5*c) := by
  have hy' := hU.rt y
  refine ((hy'.band (hy'.supp.trans (Band.strip_mono (small_le hy)))).scale
    (div_nonneg (hf y.g).1 y.R_pos.le)).mono ?_
  rw [← mul_assoc, div_mul_cancel₀ _ y.R_ne_zero]
  exact mul_le_mul_of_nonneg_right (hf _).2 hU.nonneg

lemma cloud_K (U : Profile G) (hs : U.support ⊆ small.strip) (f : G → ℝ)
    {z : Z G} (hz : z ∈ base.strip) {y : Z G} (hy : y ∉ K) :
    Cloud U f y z = 0 := by
  rw [Cloud, Profile.scale_apply, Profile.rt_apply]
  apply mul_eq_zero_of_right
  by_contra hn
  have ht := hs hn
  change 0 < z.t ∧ z.t < 0 + step at hz
  change -step < z.t + -y.t ∧ z.t + -y.t < step at ht
  exact hy ⟨by linarith, by linarith⟩

lemma cloud_eq (U : Profile G) (hs : U.support ⊆ small.strip)
    {f : G → ℝ} (hf : ∀ g, f g ∈ Icc 0 5)
    (he : ∀ g, ∫ z, z.R * U z * f (z.g⁻¹ * g) ∂kappa G = angular q r g) (z : Z G) :
    panel base q r z = min ((indicator G base).scale 4 z) (Mix.avg (Cloud U f) K z) := by
  rw [Profile.scale_apply_of_nonneg _ (by norm_num)]
  by_cases hz : z ∈ base.strip
  · rw [indicator_mem _ hz, mul_one, panel_mem _ _ _ hz, weight]
    have h : Mix.avg (Cloud U f) K z = angular q r z.g / z.R := by
      have heq (x : Z G) :
          Cloud U f (x⁻¹ * z) z = x.R * U x * f (x.g⁻¹ * z.g) / z.R := by
        rw [Cloud, Profile.scale_apply_of_nonneg _ (div_nonneg (hf _).1 (Z.R_pos _).le)]
        rw [Profile.rt_apply, mul_inv_rev, inv_inv, mul_inv_cancel_left,
          Z.g_mul, Z.g_inv, Z.R_mul, Z.R_inv]
        field_simp [x.R_ne_zero, z.R_ne_zero]
      rw [Mix.avg, setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun _ hy => cloud_K _ hs f hz hy), ← integral_mul_right_eq_self _ z,
        ← integral_inv_eq_self]
      simp only [heq]
      rw [integral_div, he]
    rw [h, eq_comm, min_eq_right_iff, div_le_iff₀ z.R_pos]
    exact (angular_range q.property r.property _).2.trans
      (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr hz.1.le))
  · rw [indicator_out _ hz, mul_zero, panel_out _ _ _ hz]
    exact (min_eq_left (integral_nonneg fun y => (Cloud U f y).nonneg z)).symm

lemma can_base : ∃ c : ℝ, 0 ≤ c ∧ ∀ q r, m.Can base (panel base q r) c := by
  obtain ⟨U,hm,hs,c,hU⟩ := bump m
  obtain ⟨b,hb⟩ := can_indicator base m
  have := hb.nonneg
  have := hU.nonneg
  refine ⟨4*b + (kappa G).real K * (5*c), by positivity, fun q r => ?_⟩
  obtain ⟨f,hf,hbnd,he⟩ := pos_preimage hm hs q.property r.property
  exact (Mix.clipped (cloud_cont U hf) (cloud_meas U hf) compact_K
    (fun _ hy => cloud_can m hU hbnd hy)
    ((hb.band (hb.supp.trans (Band.strip_mono base_le))).scale (by norm_num))
    ((local_panel _ q r).mono base_le)
    (cloud_eq q r U hU.supp hbnd he)).band (local_panel base q r).supp

lemma panel_translate (t : ℝ) :
    panel (I.translate t) q r =
      ((panel I q r (G := G)).rt (.tau t)).scale ((Z.tau t : Z G).R)⁻¹ := by
  ext z
  rw [Profile.scale_apply_of_nonneg _ (inv_nonneg.mpr (Z.R_pos _).le), Profile.rt_apply]
  by_cases hz : z ∈ (I.translate t).strip
  · rw [panel_mem _ _ _ hz, panel_mem _ _ _ ((I.mem_strip_translate (Z.tau t)).mp hz),
      weight, weight, Z.R_mul, Z.R_inv, Z.g_mul, Z.g_inv, Z.tau_g, inv_one, mul_one]
    field_simp [Z.R_ne_zero]
  · rw [panel_out _ _ _ hz, panel_out _ _ _ ((I.mem_strip_translate (Z.tau t)).not.mp hz),
      mul_zero]

lemma panel_inter (J L : Band) (h : I.carrier = J.carrier ∩ L.carrier) :
    panel I q r (G := G) = panel J q r ⊓ panel L q r := by
  ext z
  have he : z ∈ I.strip ↔ z ∈ J.strip ∧ z ∈ L.strip := by simp [h]
  rw [Profile.inf_apply]
  by_cases hz : z ∈ I.strip
  · rw [panel_mem _ _ _ hz, panel_mem _ _ _ (he.mp hz).1,
      panel_mem _ _ _ (he.mp hz).2, inf_idem]
  rw [panel_out _ _ _ hz]
  rw [he, not_and_or] at hz
  rcases hz with hz|hz
  · rw [panel_out _ _ _ hz, inf_eq_left.mpr (Profile.nonneg ..)]
  · rw [panel_out _ _ _ hz, inf_eq_right.mpr (Profile.nonneg ..)]

theorem can :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (I : Band), I.ell ≤ step → ∀ q r, m.Can I (panel I q r) c := by
  obtain ⟨c,hc,h⟩ := can_base m
  refine ⟨c+c, by positivity, fun I hi q r => ?_⟩
  have ht (t : ℝ) (ht : base.translate t ≤ big.translate I.lo) :
      m.Can (big.translate I.lo) (panel (base.translate t) q r) c := by
    have hv := (h q r).rt (.tau t)
    have he := hv.band (hv.supp.trans (Band.strip_mono ht))
    rw [panel_translate]
    exact (he.scale (inv_nonneg.mpr (Z.R_pos _).le)).mono
      (by rw [inv_mul_cancel_left₀ (Z.R_ne_zero _)])
  unfold Band.ell at hi
  have hl : base.translate I.lo ≤ big.translate I.lo := by
    simp only [base, big, Band.le_def, Band.lo_translate, Band.hi_translate, Band.lo_ofEll, Band.hi_ofEll]
    constructor <;> linarith [step_pos]
  have hr : base.translate (I.hi-step) ≤ big.translate I.lo := by
    simp only [base, big, Band.le_def, Band.lo_translate, Band.hi_translate, Band.lo_ofEll, Band.hi_ofEll]
    constructor <;> linarith [I.lo_lt_hi]
  have hcarr : I.carrier =
      (base.translate I.lo).carrier ∩ (base.translate (I.hi-step)).carrier := by
    simp only [base, Band.carrier, Band.lo_translate, Band.hi_translate, Band.lo_ofEll,
      Band.hi_ofEll, zero_add, add_sub_cancel, Ioo_inter_Ioo]
    rw [max_eq_left, min_eq_right] <;> linarith
  have hx := (ht _ hl).inf (ht _ hr)
  rw [← panel_inter I q r _ _ hcarr] at hx
  exact hx.band (local_panel I q r).supp

end Panel
end OAI.NumberTheory.BSD.RADCOM.C09.Energy
