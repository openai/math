module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Ward.RenderWeakPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Installing wards

Compactness and chart bookkeeping.

Key argument: for each parameter (eye, scale, center), a speed
bound determines a small target ball. Arrange for a Cartesian sub-ball
of its footprint to be a homothety witness. This sub-ball stays
fixed as parameters and metric are slightly perturbed (`image_move`
and `combine` here, `robust_met` in `WeakPatch`).
For birth, use the hypothesis of small-ball witnesses throughout a
band. For stability we reuse the same sub-ball. All these Cartesian
points are in a compact part of that band (`foot`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Ward

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Coord _root_.Set Metric _root_.Filter MeasureTheory
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Window geometry -/

variable {e : Eye} {x z : V 4} {a : ℝ}

def field : Set (V 4) := ofI '' {u | rad (sp u) ∈ Ioc 0.098 0.2035}

lemma field_X : field ⊆ X := by
  rintro _ ⟨u, -, rfl⟩; exact ofI_ne u

lemma field_scale (hx : x ∈ field) (ha : 0 < a) : a • x ∈ field := by
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨tx (u 0 - Real.log a) (sp u), by simpa using hu, ?_⟩
  rw [ofI_shift, tx_sp, Real.exp_log ha]

lemma rim_field (h0 : |x 0| ≤ 0.01) (hr : 0.1 ≤ rad (sp x)) : x ∈ field := by
  have hr0 : x ∈ domI := .inl (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hr))
  obtain ⟨u, rfl⟩ : ∃ u, ofI u = x := ⟨_, ofI_toI hr0⟩
  refine ⟨u, ⟨?_, ?_⟩, rfl⟩
  · by_contra! he
    rw [ofI_left (show rad (sp u) ≤ _ from le_of_lt
      (inside_117 (he.trans (by norm_num))))] at hr h0
    simp [sp_smul, rad_smul] at hr h0
    exact (lt_irrefl _ ((hr.trans (mul_le_mul h0 he (rad_nonneg _) (by norm_num))).trans_lt
      (by norm_num)))
  · apply (lat_ofI_le (radiusAt_half.le.trans (by norm_num))).mp
    have hc : 0.5 ≤ cut 0.125 := by
      unfold cut
      rw [show (8 : ℝ) * 0.125 = 1 by norm_num, Real.log_one, mul_zero, neg_zero, Real.exp_zero]
      apply (le_div_iff₀ (by positivity)).mpr
      rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 0.5), Real.sqrt_le_iff]
      norm_num
    refine le_trans ?_ (hc.trans (cut_strictMonoOn (by norm_num) (by norm_num) (by norm_num)).le)
    generalize ofI u = y at *
    have hr' : 0.1 ≤ rad y := hr.trans (by
      nth_rw 2 [← tx_sp y]
      rw [rad_tx]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
    exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hr')).mpr (by linarith [le_abs_self (y 0)])

def Eye.center (e : Eye) : Set (V 4) :=
  {z | |z 0| ≤ e.time ∧ rad (sp z) = e.level}

lemma centers (e : Eye) : IsCompact e.center := by
  let f (p : ℝ × V 3) := tx p.1 p.2
  have h : Continuous f := by
    refine continuous_pi fun i => ?_
    cases i using Fin.cases <;> simp [f] <;> fun_prop
  refine ((isCompact_Icc (a := -e.time) (b := e.time)).prod (isCompact_rad_eq e.level)).image h
    |>.of_isClosed_subset ?_ ?_
  · exact (isClosed_le (continuous_apply _).abs continuous_const).inter
      (isClosed_eq (continuous_rad.comp (show Continuous sp from continuous_pi fun _ => continuous_apply _))
        continuous_const)
  · exact fun z hz => ⟨⟨_, _⟩, ⟨abs_le.mp hz.1, hz.2⟩, tx_sp z⟩

lemma Eye.pos (e : Eye) : 0 < e.radius := by cases e <;> norm_num [Eye.radius]

lemma Eye.cases_chart (e : Eye) :
    e = .rim ∨ (e.c = ofI ∧ e.radius = 0.00001 ∧ e.level ∈ Icc 0.099 0.1315) ∨
    (e.c = ofE ∧ e.radius = 0.00001 ∧ e.level ∈ Icc 0.1315 0.181) := by
  cases e
  · exact .inl rfl
  · right; left; exact ⟨rfl, rfl, le_rfl, by norm_num [Eye.level]⟩
  · right; left; exact ⟨rfl, rfl, by norm_num [Eye.level], le_rfl⟩
  · right; right; exact ⟨rfl, rfl, le_rfl, by norm_num [Eye.level]⟩
  · right; right; exact ⟨rfl, rfl, by norm_num [Eye.level], le_rfl⟩

def Eye.chart (e : Eye) (a : ℝ) : V 4 → V 4 := a • e.c

lemma c_cd (e : Eye) : ContDiff ℝ ∞ e.c := by
  rcases e.cases_chart with rfl | ⟨h, -⟩ | ⟨h, -⟩
  · exact contDiff_id
  · rw [h]; exact contDiff_ofI
  · rw [h]; exact contDiff_ofE

lemma chart_cd (e : Eye) (a : ℝ) : ContDiff ℝ ∞ (e.chart a) :=
  contDiff_const.smul (c_cd e)

lemma chart_jac : jacmat (e.chart a) x = a • jacmat e.c x := by
  change jacmat ((a • ·) ∘ e.c) x = _
  rw [jacmat_comp (by fun_prop) ((c_cd e).differentiable (by decide) _),
      jac_scale, smul_mul_assoc, one_mul]

lemma chart_shift {c} (he : e.c = place c) (x : V 4) (t : ℝ)
    (ht : Real.exp (c.sgn * t) = a) (g : Fabric) :
    pullback (place c) (met g) (x + tx t 0) = pullback (e.chart a) (met g) x := by
  unfold pullback
  rw [chart_jac, jac_place_shift, place_shift, ht, ← he]
  rfl

lemma shift_sliced {g : Fabric} (ha : 0 < a) {c} (he : e.c = place c)
    (h : ∀ z, sp z = sp x → Sliced (back c g z)) :
    Sliced (pullback (e.chart a) (met g) x) := by
  have ht : Real.exp (c.sgn * (c.sgn * Real.log a)) = a := by
    cases c <;> simp [Real.exp_log ha]
  rw [← chart_shift he x _ ht g, ← exp_back]
  exact (h _ (by simp [sp_add])).smul (Real.exp_pos _)

lemma offset {x y a b r : ℝ} (h : |x - y| ≤ r) (lo : a ≤ y) (hi : y ≤ b) :
    -r + a ≤ x ∧ x ≤ r + b := by
  rw [← sub_add_cancel x y]
  exact ⟨add_le_add (abs_le.mp h).1 lo, add_le_add (abs_le.mp h).2 hi⟩

lemma geometry (hz : z ∈ e.center) (ha : 0 < a) (hx : x ∈ closedBall z e.radius) :
    e.chart a x ∈ field ∧
      ∀ g, Base g → Sliced (pullback (e.chart a) (met g) x) := by
  have hr : |rad (sp x) - e.level| ≤ 2 * e.radius := by
    rw [← hz.2]
    refine (abs_rad_sub_rad_le _ _).trans ((rad_le _).trans ?_)
    rw [← sp_sub]
    exact mul_le_mul (by norm_num [Real.sqrt_le_iff])
      ((norm_sp_le _).trans (by rwa [← dist_eq_norm])) (norm_nonneg _) (by norm_num)
  rcases e.cases_chart with rfl | ⟨he, hs, h1, h2⟩ | ⟨he, hs, h1, h2⟩
  · have hm : x ∈ field := by
      have ht := abs_le.mp hz.1
      have h0 : |x 0 - z 0| ≤ Eye.rim.radius := by
        rw [← Real.dist_eq]; exact (dist_le_pi_dist x z 0).trans hx
      rw [Eye.radius] at h0
      rw [Eye.time] at ht
      rw [Eye.radius, Eye.level] at hr
      obtain ⟨lo, hi⟩ := offset h0 ht.1 ht.2
      exact rim_field (abs_le.mpr ⟨le_trans (by norm_num) lo, hi.trans (by norm_num)⟩)
        (le_trans (by norm_num) (offset hr le_rfl le_rfl).1)
    refine ⟨field_scale hm ha, fun g h => ?_⟩
    change Sliced (pullback (a • ·) _ x)
    rw [pullback_scale]
    exact (h.good _ (field_X (field_scale hm ha))).smul (by positivity)
  · rw [hs] at hr
    obtain ⟨lo, hi⟩ := offset hr h1 h2
    exact ⟨field_scale ⟨x, ⟨lt_of_lt_of_le (by norm_num) lo, hi.trans (by norm_num)⟩,
      (congrFun he x).symm⟩ ha, fun g h => shift_sliced ha (c := .i) he fun y hy =>
      h.sliced_i (by rw [hy]; exact hi.trans (by norm_num))⟩
  · rw [hs] at hr
    obtain ⟨lo, hi⟩ := offset hr h1 h2
    refine ⟨field_scale ⟨World.switch x, ?_, ((congrFun he x).trans (over_ei x).eq).symm⟩ ha,
      fun g h => shift_sliced ha (c := .e) he fun y hy => h.sliced_e (by rw [hy]; exact le_trans (by norm_num) lo)⟩
    rw [mem_ofPred, World.sp_switch]
    exact ⟨lt_of_lt_of_le (by norm_num) lo, hi.trans (by norm_num)⟩

lemma inverse (ha : 0 < a) :
    ∃ f, Function.LeftInverse f (e.chart a) ∧ ∀ x,
      ContDiffAt ℝ ∞ f (e.chart a x) ∧ e.chart a ∘ f =ᶠ[𝓝 (e.chart a x)] id := by
  have : ∃ f, Function.LeftInverse f e.c ∧ ∀ x,
      ContDiffAt ℝ ∞ f (e.c x) ∧ e.c ∘ f =ᶠ[𝓝 (e.c x)] id := by
    rcases e.cases_chart with rfl | ⟨he, -⟩ | ⟨he, -⟩
    · exact ⟨id, fun _ => rfl, fun _ => ⟨contDiffAt_id, .rfl⟩⟩
    · rw [he]; exact ⟨toI, toI_ofI, fun x => ⟨contDiffAt_toI (ofI_mem x),
        (isOpen_domI.eventually_mem (ofI_mem x)).mono fun _ => ofI_toI⟩⟩
    · rw [he]; exact ⟨toE, toE_ofE, fun x => ⟨contDiffAt_toE (ofE_mem x),
        (isOpen_domI.eventually_mem (ofE_mem x)).mono fun _ => ofE_toE⟩⟩
  obtain ⟨f, h, k⟩ := this
  have eq x : a⁻¹ • e.chart a x = e.c x := inv_smul_smul₀ ha.ne' _
  refine ⟨f ∘ (a⁻¹ • ·), fun x => by rw [Function.comp_apply, eq, h], fun x => ?_⟩
  obtain ⟨cd, he⟩ := k x
  rw [← eq] at cd he
  have hh : ContDiffAt ℝ ∞ (a⁻¹ • ·) (e.chart a x) := by fun_prop
  exact ⟨cd.comp _ hh, (hh.continuousAt.eventually he).mono fun y hy =>
    (congrArg (a • ·) hy).trans (smul_inv_smul₀ ha.ne' y)⟩

abbrev Pair := ℝ × V 4

lemma image_move {r : ℝ} (ha : 0 < a) (hx : x ∈ e.chart a '' ball z r) :
    ∀ᶠ p : Pair × V 4 in 𝓝 ((a, z), x), p.2 ∈ e.chart p.1.1 '' ball p.1.2 r := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨f, h, k⟩ := inverse (e := e) ha
  let t (p : Pair × V 4) := (a / p.1.1) • p.2
  let l := 𝓝 ((a, z), e.chart a u)
  have h1 := continuous_fst.fst.tendsto ((a, z), e.chart a u)
  have ht : Tendsto t l (𝓝 (e.chart a u)) := by
    simpa [div_self ha.ne'] using ((tendsto_const_nhds (x := a)).div h1 ha.ne').smul
      (continuous_snd.tendsto _)
  obtain ⟨cd, he⟩ := k u
  have hd := (cd.continuousAt.tendsto.comp ht).dist (continuous_fst.snd.tendsto _)
  rw [h] at hd
  filter_upwards [h1.eventually (eventually_ne_nhds ha.ne'), ht.eventually he,
    hd.eventually (gt_mem_nhds hu)] with p hp he hd
  refine ⟨f (t p), hd, (smul_right_injective _ (div_ne_zero ha.ne' hp)) ?_⟩
  change _ • p.1.1 • _ = t p
  rw [smul_smul, div_mul_cancel₀ _ hp]; exact he

/-! ## Compact stability -/

local instance : Fintype Eye := by
  classical
  exact ⟨{.rim, .inner, .overlap, .outer, .post}, by intro x; cases x <;> simp⟩

def params (e : Eye) : Set Pair := Icc 1 2 ×ˢ e.center
lemma compact_params (e) : IsCompact (params e) := isCompact_Icc.prod (centers e)

def foot := ⋃ e : Eye, (fun p : Pair × V 4 => e.chart p.1.1 (p.2 + p.1.2)) ''
  (params e ×ˢ closedBall 0 e.radius)

lemma foot_compact : IsCompact foot :=
  isCompact_iUnion fun e => ((compact_params e).prod (isCompact_closedBall _ _)).image
    (continuous_fst.fst.smul ((c_cd e).continuous.comp (continuous_snd.add continuous_fst.snd)))

lemma foot_in : foot ⊆ field := by
  intro y hy
  obtain ⟨e, ⟨⟨a, z⟩, x⟩, ⟨⟨ha, hz⟩, hx⟩, rfl⟩ := mem_iUnion.mp hy
  exact (geometry hz (zero_lt_one.trans_le ha.1) (by simpa [mem_closedBall] using hx)).1

lemma mem_foot (hp : (a, z) ∈ params e) (hx : x ∈ closedBall z e.radius) :
    e.chart a x ∈ foot :=
  mem_iUnion.mpr ⟨e, ⟨(a, z), x - z⟩, ⟨hp, by simpa [mem_closedBall, dist_eq_norm] using hx⟩,
    congrArg _ (sub_add_cancel x z)⟩

def Fast (c : ℝ) (g : Mat 4 4) :=
  ∀ᶠ h in 𝓝 g, ∀ v, bil h v v ≤ 0 → ‖v‖ ≤ c * |v 0|

def Speed (g : Fabric) (e : Eye) (p : Pair) (c : ℝ) :=
  ∀ x ∈ closedBall p.2 e.radius, Fast c (pullback (e.chart p.1) (met g) x)

variable {p : Pair} {g : Fabric} {c : ℝ}

-- Continuity under perturbing all parameters including the metric value

def test (g : Fabric) (e : Eye) (p : Pair) (x : V 4) (t : EAlg.Ten ℝ) :=
  pullback (e.chart p.1) (met (fun y => g y + t)) x

lemma test_zero : test g e p x 0 = pullback (e.chart p.1) (met g) x := by simp [test]

lemma tendsto_test {ι : Type} {l : Filter ι} {q : ι → Pair} {y : ι → V 4}
    {t : ι → EAlg.Ten ℝ}
    (cg : ContinuousOn g X) (hp : p ∈ params e) (hx : x ∈ closedBall p.2 e.radius)
    (hq : Tendsto q l (𝓝 p)) (hy : Tendsto y l (𝓝 x)) (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => test g e (q i) (y i) (t i)) l
      (𝓝 (pullback (e.chart p.1) (met g) x)) := by
  have hm := field_X (foot_in (mem_foot hp hx))
  have hm' := (cg _ hm).continuousAt (isOpen_X.mem_nhds hm)
  rw [← test_zero]
  simp only [test, pullback, met, pull, chart_jac]
  have hg := (hm'.tendsto.comp (hq.fst_nhds.smul (((c_cd e).continuous.tendsto _).comp hy))).add ht
  have hj := hq.fst_nhds.smul ((((c_cd e).contDiffAt.jacmat (r := 1) (by decide)).continuousAt.tendsto).comp hy)
  exact (hj.matrix_transpose.matrix_mul ((EAlg.mat.continuous.tendsto _).comp hg)).matrix_mul hj

lemma base_speed (cg : ContinuousOn g X) (hp : p ∈ params e) (hg : Base g) :
    ∃ c > (1 : ℝ), Speed g e p c := by
  let f := pullback (e.chart p.1) (met g)
  have hf : ContinuousOn f (closedBall p.2 e.radius) := fun x hx => by
    have h := tendsto_test cg hp hx tendsto_const_nhds tendsto_id tendsto_const_nhds
    simp only [test_zero] at h
    exact ContinuousAt.continuousWithinAt h
  obtain ⟨c, hc, hs⟩ := exists_uniform_speed ((isCompact_closedBall _ _).image_of_continuousOn hf)
    (forall_mem_image.mpr fun x hx => (geometry hp.2 (zero_lt_one.trans_le hp.1.1) hx).2 g hg)
  refine ⟨1 + c, by linarith, fun x hx =>
    (hs.filter_mono (nhds_le_nhdsSet (mem_image_of_mem f hx))).mono fun _ he v hv =>
      (he v hv).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩

lemma speed_stable (cg : ContinuousOn g X) (hp : p ∈ params e) (hs : Speed g e p c) :
    ∃ δ > (0 : ℝ), ∀ᶠ q in 𝓝 p, q ∈ params e → ∀ h : Fabric,
      (∀ x ∈ foot, ‖h x - g x‖ ≤ δ) → Speed h e q c := by
  have ev : ∀ᶠ a : Pair × EAlg.Ten ℝ in (𝓝 p ×ˢ 𝓝 0), ∀ b ∈ closedBall (0 : V 4) e.radius,
      Fast c (test g e a.1 (b + a.1.2) a.2) := by
    refine (isCompact_closedBall _ _).eventually_all fun b hb => ?_
    have hx : b + p.2 ∈ closedBall p.2 e.radius := by simpa [mem_closedBall] using hb
    exact (tendsto_test cg hp hx tendsto_fst.fst
      (tendsto_snd.add tendsto_fst.fst.snd_nhds) tendsto_fst.snd).eventually
        (eventually_eventually_nhds.mpr (hs _ hx))
  obtain ⟨_, hu, _, hv, w⟩ := mem_prod_iff.mp ev
  obtain ⟨δ, dpos, d⟩ := nhds_basis_closedBall.mem_iff.mp hv
  refine ⟨δ, dpos, Eventually.mono hu fun q qu hq h close x hx => ?_⟩
  let z := e.chart q.1 x
  have ht : h z - g z ∈ closedBall 0 δ := by
    rw [mem_closedBall, dist_zero_right]
    exact close z (mem_foot hq hx)
  have r := @w (q, h z - g z) ⟨qu, d ht⟩ (x - q.2)
    (by simpa [mem_closedBall, dist_eq_norm] using hx)
  simpa [test, pullback, met, z] using r

def inner (e : Eye) (c : ℝ) := e.radius / (16 * c)

lemma inner_bounds (hc : 1 < c) : inner e c ∈ Ioc 0 e.radius :=
  ⟨div_pos e.pos (by linarith), div_le_self e.pos.le (by linarith)⟩

def Patch (g : Fabric) (e : Eye) (p : Pair) : Prop :=
  ∃ c > (1 : ℝ), Speed g e p c ∧ ∃ (y : V 4) (r : ℝ), 0 < r ∧
    closedBall y r ⊆ e.chart p.1 '' ball p.2 (inner e c) ∧ NoHomothety (met g) (ball y r)

lemma combine (cg : ContinuousOn g X) (R : ℝ → Fabric → Prop)
    (cl : ∀ {ε h}, R ε h → ∀ x ∈ foot, ‖h x - g x‖ ≤ ε)
    (h : ∀ e p, p ∈ params e →
      ∃ c > (1 : ℝ), Speed g e p c ∧ ∃ (y : V 4) (r : ℝ), 0 < r ∧
        closedBall y r ⊆ e.chart p.1 '' ball p.2 (inner e c) ∧
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ h, R ε h → NoHomothety (met h) (ball y r)) :
    ∃ ε > (0 : ℝ), ∀ h, R ε h → Cell h := by
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e, ∀ q ∈ params e, ∀ h, R ε h → Patch h e q := by
    refine eventually_all.mpr fun e => (compact_params e).eventually_forall_within fun p hp => ?_
    obtain ⟨c, hc, hs, y, r, hr, hsub, w⟩ := h e p hp
    obtain ⟨δ, hd, hs⟩ := speed_stable cg hp hs
    have im : ∀ᶠ q in 𝓝 p, ∀ x ∈ closedBall y r,
        x ∈ e.chart q.1 '' ball q.2 (inner e c) := by
      refine (isCompact_closedBall _ _).eventually_all fun x hx => ?_
      rw [← nhds_prod_eq]
      exact image_move (zero_lt_one.trans_le hp.1.1) (hsub hx)
    filter_upwards [tendsto_fst.eventually w, tendsto_snd.eventually
      (((hs.and im).filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin)),
      (tendsto_fst.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds hd)]
      with z w hw hd h he
    exact ⟨c, hc, hw.1.1 hw.2 h (fun x hx => (cl he x hx).trans hd), y, r, hr,
      fun _ => hw.1.2 _, w h he⟩
  obtain ⟨ε, w, pos⟩ := (ev.and (eventually_mem_nhdsWithin)).exists
  exact ⟨ε, pos, fun h hr e a ha z z0 hz => w e (a, z) ⟨ha, z0, hz⟩ h hr⟩

lemma child_foot {r y} (hp : p ∈ params e) (hc : 1 < c)
    (hsub : closedBall y r ⊆ e.chart p.1 '' ball p.2 (inner e c)) :
    closedBall y r ⊆ foot := fun _ hx => by
  obtain ⟨u, hu, rfl⟩ := hsub hx
  exact mem_foot hp (ball_subset_closedBall (ball_subset_ball (inner_bounds hc).2 hu))

lemma stable_ball [RobustAPI] (hg : Sound 50 g) (w : Cell g) :
    ∃ ε > (0 : ℝ), ∀ h, Sound 2 h ∧ Close ε foot g h → Cell h := by
  refine combine (fun x hx => (hg.cd x hx).continuousAt.continuousWithinAt)
    _ (fun h => h.2.val) fun e p hp => ?_
  have hx : foot ⊆ X := foot_in.trans field_X
  obtain ⟨c, hc, hs, y, r, hr, hsub, w⟩ := w e p.1 hp.1 p.2 hp.2.1 hp.2.2
  have hb := child_foot hp hc hsub
  obtain ⟨δ, pos, w⟩ := robust_met hg hr (hb.trans hx) w
  exact ⟨c, hc, hs, y, r, hr, hsub,
    ((ge_mem_nhds pos).filter_mono nhdsWithin_le_nhds).mono fun ε he _ ⟨hh, c⟩ =>
    w _ hh ((c.mono he).subset foot_compact
      (fun _ h => (hg.cd _ (hx h)).of_le (by decide))
      (fun _ h => (hh.cd _ (hx h)).of_le (by decide)) hb)⟩

lemma normalized (ha : 0 < a) : ∃ j : ℤ, 2 ^ (-j) * a ∈ Icc 1 2 := by
  obtain ⟨j, h1, h2⟩ := exists_mem_Ico_zpow ha (by norm_num : (1 : ℝ) < 2)
  rw [zpow_add_one₀ (by norm_num)] at h2
  refine ⟨j, ?_⟩
  rw [zpow_neg]
  exact ⟨(le_inv_mul_iff₀ (by positivity)).mpr (by simpa),
         (inv_mul_le_iff₀ (by positivity)).mpr h2.le⟩

lemma band_use {M : ℝ} (h : Band M g) (j) (hr : rad x ∈ Icc 1 2) (hx : x ∈ field) :
    NoHomothety (met g ∘ dy j) (ball x (1 / M)) :=
  h j x hr (by obtain ⟨u, hu, rfl⟩ := hx; exact ⟨u, Ioc_subset_Icc_self hu, rfl⟩)

lemma normalized_field (hx : x ∈ field) :
    ∃ j, rad (dy (-j) x) ∈ Icc 1 2 ∧ dy (-j) x ∈ field := by
  obtain ⟨j, h⟩ := normalized (rad_pos_iff.mpr (field_X hx))
  exact ⟨j, by rwa [rad_dy], field_scale hx (by positivity)⟩

lemma from_band [KillingAPI] (hx : x ∈ field) {r : ℝ} (hr : 0 < r) (hb : ball x r ⊆ X) :
    ∀ᶠ M : ℝ in atTop, ∀ g, Sound 2 g → Band M g → NoHomothety (met g) (ball x r) := by
  obtain ⟨j, hj, hx⟩ := normalized_field hx
  have ha : 0 < (2 : ℝ) ^ j := by positivity
  filter_upwards [eventually_ge_atTop (2 ^ j / r), eventually_gt_atTop 0] with M h hm g hg hw
  have hm' := one_div_pos.mpr hm
  have sub : ball ((2 : ℝ) ^ j • dy (-j) x) (2 ^ j * (1 / M)) ⊆ ball x r := by
    rw [show _ • dy (-j) x = x from dy_dy_neg j x, ← mul_div_assoc, mul_one]
    exact ball_subset_ball ((div_le_iff₀ hm).mpr ((div_le_iff₀' hr).mp h))
  exact (transfer_scale hg ha hm' (band_use hw j hj hx) (sub.trans hb)).larger isOpen_ball
    ⟨_, mem_ball_self (mul_pos ha hm')⟩ isOpen_ball (convex_ball _ _).isPreconnected
    (fun _ he => hg.metric (hb he)) sub

def Born (g : Fabric) (ε : ℝ) (h : Fabric) :=
  (∀ x ∈ foot, ‖h x - g x‖ ≤ ε) ∧ Sound 2 h ∧ ∃ M ≥ ε⁻¹, Band M h

lemma birth [KillingAPI] (cg : ContinuousOn g X) (hg : Base g) :
    ∃ ε > (0 : ℝ), ∀ h, Born g ε h → Cell h := by
  refine combine cg _ (fun h => h.1) fun e p hp => ?_
  obtain ⟨c, hc, hs⟩ := base_speed cg hp hg
  let x := e.chart p.1 p.2
  have hn : e.chart p.1 '' ball p.2 (inner e c) ∈ 𝓝 x :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (image_move (zero_lt_one.trans_le hp.1.1)
        (mem_image_of_mem _ (mem_ball_self (inner_bounds hc).1)))
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hn
  refine ⟨c, hc, hs, x, r, hr, hsub, ?_⟩
  have hb := (child_foot hp hc hsub).trans foot_in
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (from_band (hb (mem_closedBall_self hr.le)) hr
      (ball_subset_closedBall.trans (hb.trans field_X)))
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop M)]
    with ε he h hw
  obtain ⟨-, sh, N, hN, w⟩ := hw
  exact hM N (he.trans hN) h sh w

lemma cap : ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ g, Band M g → Render.Witness (cut 0.202) g := by
  let u : V 4 := tx 0 (Pi.single 0 0.203)
  have hu : rad (sp u) = 0.203 := by
    simp [u, rad, ← sq, Real.sqrt_sq (show (0 : ℝ) ≤ 0.203 by norm_num)]
  have hu' : ofI u ∈ field := ⟨u, by rw [mem_ofPred, hu]; norm_num, rfl⟩
  obtain ⟨j, hj, hx⟩ := normalized_field hu'
  have hlat : cut 0.202 < lat (dy (-j) (ofI u)) := by
    rw [lat_dy, lat_ofI_eq (radiusAt_half.le.trans (by rw [hu]; norm_num)), hu]
    exact cut_strictMonoOn (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((eventually_ne_nhds (field_X hx)).and
      ((contDiffAt_lat (k := 1) (field_X hx)).continuousAt.eventually (lt_mem_nhds hlat)))
  refine ⟨1 / r, fun M h g w => ?_⟩
  have hm := lt_of_lt_of_le (one_div_pos.mpr hr) h
  refine ⟨_, _, one_div_pos.mpr hm, fun y hy => hb
    (closedBall_subset_closedBall ((div_le_iff₀ hm).mpr ((div_le_iff₀' hr).mp h)) hy), ?_⟩
  simpa [show dy (n := 4) 0 = id by ext; simp] using (band_use w 0 hj hx).noKilling

/-! ## Reading the spacetime witnesses -/

lemma read_ball [KillingAPI] {G : V 4 → Mat 4 4} (w : Cell g)
    (hp : (a, z) ∈ params e) {t : V 4} {b : ℝ} (hb : 0 < b)
    (hg : ∀ x ∈ ball (z + t) e.radius, IsMetricAt 2 G x)
    (he : ∀ x, pullback (e.chart a) (met g) x = b • G (x + t)) :
    WBall G (z + t) e.radius := by
  obtain ⟨c, hc, hs, y, r, hr, hsub, w⟩ : Patch g e (a, z) := w e a hp.1 z hp.2.1 hp.2.2
  refine ⟨c, hc, fun x hx => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ u, u + t = x := ⟨_, sub_add_cancel x t⟩
    have h := hs x (by simpa [mem_closedBall] using hx)
    rw [he] at h
    exact ((tendsto_const_nhds.smul tendsto_id).eventually h).mono fun _ h v hv =>
      h v (by rw [smul_bil]; exact mul_nonpos_of_nonneg_of_nonpos hb.le hv)
  obtain ⟨f, hf, k⟩ := inverse (e := e) (zero_lt_one.trans_le hp.1.1)
  let F x := f x + t
  have hj x : jacmat (e.chart a) x * jacmat F (e.chart a x) = 1 := by
    have hj : jacmat F = jacmat f := by ext; simp [F, jacmat, pd]
    rw [hj, mul_eq_one_comm,
      ← jacmat_comp ((k x).1.differentiableAt (by decide))
        ((chart_cd _ _).differentiable (by decide) _), hf.id, jacmat_id]
  refine w.transfer isOpen_ball ⟨_, mem_ball_self hr⟩ isOpen_ball (convex_ball _ _).isPreconnected
    (fun x hx => hg x (ball_subset_ball (inner_bounds hc).2 hx)) F (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx => ?_) hb.ne' (fun x hx => ?_)
  all_goals obtain ⟨u, hu, rfl⟩ := hsub (ball_subset_closedBall hx)
  · simpa [F, hf _, mem_ball, inner] using hu
  · exact ((k u).1.of_le (by decide)).add contDiffAt_const
  · apply right_ne_zero_of_mul
    rw [← Matrix.det_mul, hj, Matrix.det_one]; exact one_ne_zero
  · rw [Pi.smul_apply, pullback, show F _ = u + t by unfold F; rw [hf], ← smul_pull, ← he,
      pullback, ← pull_mul, hj, pull_one]

lemma read_scaled [KillingAPI] {G : V 4 → Mat 4 4} (w : ∀ j, Cell (g ∘ dy j))
    (ha : 0 < a) (hz : z ∈ e.center) {t : V 4} {b : ℝ} (hb : 0 < b)
    (hg : ∀ x ∈ ball (z + t) e.radius, IsMetricAt 2 G x)
    (he : ∀ x, pullback (e.chart a) (met g) x = b • G (x + t)) :
    WBall G (z + t) e.radius := by
  obtain ⟨j, hj⟩ := normalized ha
  let d : ℝ := 2 ^ (-j)
  have hd : 0 < d := by unfold d; positivity
  refine read_ball (w j) (a := d * a) ⟨hj, hz⟩ (mul_pos (pow_pos hd 2) hb) hg fun x => ?_
  rw [mul_smul, ← he, pullback, pullback, chart_jac, chart_jac, mul_smul, pull_smul]
  have h : dy j (e.chart (d * a) x) = e.chart a x := by
    convert dy_dy_neg j (e.chart a x) using 2
    exact mul_smul d a _
  change d ^ 2 • pull (met g (dy j _)) _ = _
  rw [h]

lemma chart_ball [KillingAPI] (hg : Sound 2 g) (w : ∀ j, Cell (g ∘ dy j))
    (e : Eye) (c : Ch) (he : e.c = place c) (t : ℝ) (y : V 3) (hy : rad y = e.level) :
    WBall (pullback (place c) (met g)) (tx t y) e.radius := by
  have ht : 0 ≤ e.time := by cases e <;> norm_num [Eye.time]
  rw [show tx t y = tx 0 y + tx t 0 by ext i; cases i using Fin.cases <;> simp]
  exact read_scaled w (Real.exp_pos (c.sgn * t)) ⟨by simpa, by simpa⟩ zero_lt_one
    (fun x _ => (hg.metric (place_ne c x)).pullback
      (((contDiff_place c).of_le (by decide)).contDiffAt) (jac_place_det c x))
    (fun x => by rw [one_smul, chart_shift he x t rfl])

lemma assemble [KillingAPI] (hg : Sound 2 g) (w : ∀ j, Cell (g ∘ dy j)) : Wards g where
  cells := w
  inner := chart_ball hg w .inner .i rfl
  overlap := chart_ball hg w .overlap .i rfl
  outer := chart_ball hg w .outer .e rfl
  post := chart_ball hg w .post .e rfl
  rim a q y ha hq hy := by
    have hz : tx q y ∈ Eye.rim.center := ⟨by simpa, by simpa⟩
    rw [← add_zero (tx q y)]
    refine read_scaled w ha hz (pow_pos ha 2) (fun x hx => ?_) (fun x => ?_)
    · rw [add_zero] at hx
      have h := field_X (geometry hz zero_lt_one (ball_subset_closedBall hx)).1
      exact (hg.scale ha).metric (by simpa [Eye.chart, Eye.c] using h)
    · rw [add_zero]
      exact congrFun (pullback_scale a _) x

/-! ## Periodic stability -/

lemma close_dilate {h : Fabric} {ε : ℝ} (ha : 0 < a)
    (c : Close ε ((a • ·) '' foot) g h) :
    Close ε foot (fun x => g (a • x)) (fun x => h (a • x)) := by
  refine ⟨fun x hx => c.val _ (mem_image_of_mem _ hx), ?_⟩
  simp only [fderiv_comp_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le,
    mul_pow, integral_const_mul]
  rw [Measure.setIntegral_comp_smul_of_pos _
    (fun x => ‖fderiv ℝ h x - fderiv ℝ g x‖ ^ 4) _ ha,
    show Module.finrank ℝ (V 4) = 4 by simp [V],
    smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
  exact c.der

lemma echo_mod {p : ℕ} (e : Echo p g) (j : ℤ) :
    g ∘ dy j = g ∘ dy (j % p) := by
  have hj : j = (j / p) * p + j % p := by
    rw [mul_comm, add_comm, Int.emod_add_mul_ediv]
  funext x
  unfold Function.comp
  nth_rw 1 [hj]
  rw [dy_add, e.int_mul]

lemma periodic [RobustAPI] [KillingAPI] {p : ℕ} (hp : 0 < p)
    (hg : Sound 50 g) (w : Wards g) :
    ∃ K, IsCompact K ∧ K ⊆ field ∧ ∃ ε > (0 : ℝ),
      ∀ h, Sound 2 h → Echo p h → Close ε K g h → Wards h := by
  let K := ⋃ j : Ico (0 : ℤ) p, dy j '' foot
  have kc : IsCompact K := isCompact_iUnion fun _ =>
    foot_compact.image (contDiff_dy (m := 1) _).continuous
  have kf : K ⊆ field := iUnion_subset fun j => image_subset_iff.mpr fun _ hx =>
    field_scale (foot_in hx) (show 0 < (2 : ℝ) ^ j.val by positivity)
  have kX := kf.trans field_X
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j : Ico (0 : ℤ) p,
      ∀ h, Sound 2 h → Close ε K g h → Cell (h ∘ dy j) := by
    refine eventually_all.mpr fun j => ?_
    have ha : 0 < (2 : ℝ) ^ j.val := by positivity
    obtain ⟨δ, pos, s⟩ := stable_ball (hg.scale ha) (w.cells j)
    exact ((ge_mem_nhds pos).filter_mono nhdsWithin_le_nhds).mono fun _ he _ hh c =>
      s _ ⟨hh.scale ha, close_dilate ha ((c.mono he).subset kc
        (fun _ hx => (hg.cd _ (kX hx)).of_le (by decide))
        (fun _ hx => (hh.cd _ (kX hx)).of_le (by decide)) (fun _ hx => mem_iUnion.mpr ⟨j, hx⟩))⟩
  obtain ⟨ε, s, pos⟩ := (ev.and eventually_mem_nhdsWithin).exists
  refine ⟨K, kc, kf, ε, pos, fun h hh e c => assemble hh fun j => ?_⟩
  have hpi : 0 < (p : ℤ) := by exact_mod_cast hp
  rw [echo_mod e j]
  exact s ⟨_, Int.emod_nonneg _ hpi.ne', Int.emod_lt_of_pos _ hpi⟩ _ hh c

public theorem api [KillingAPI] [RobustAPI] : API where
  birth hg cg := by
    obtain ⟨ε, pos, h⟩ := birth cg hg
    exact ⟨foot, foot_compact, foot_in.trans field_X, ε, pos, ε⁻¹, fun M hm _ hh ch c b =>
      h _ ⟨c, ⟨hh, ch⟩, M, hm, b⟩⟩
  birth_cap := cap
  cell_stable w hg cg := by
    obtain ⟨δ, pos, h⟩ := stable_ball ⟨hg, cg⟩ w
    obtain ⟨ε, pos, f⟩ := close_of_c1 (E := EAlg.Ten ℝ) foot_compact pos
    exact ⟨_, foot_compact, foot_in.trans field_X, ε, pos, fun _ hh ch c d =>
      h _ ⟨⟨hh, ch⟩, f c d⟩⟩
  cell_eventually w hg cg _ hh := by
    obtain ⟨δ, pos, h⟩ := stable_ball ⟨hg, cg⟩ w
    exact (close_eventually foot_compact pos
      (fun x hx => hh x (field_X (foot_in hx)))).mono fun _ c hg cg => h _ ⟨⟨hg, cg⟩, c⟩
  assemble hg cg := assemble ⟨hg, cg⟩
  stable w hg cg hp := by
    obtain ⟨_, kc, kf, _, pos, h⟩ := periodic hp ⟨hg, cg⟩ w
    refine ⟨_, kc, ?_, _, pos, fun _ hh ch e c d => h _ ⟨hh, ch⟩ e ⟨c, d⟩⟩
    intro x hx
    obtain ⟨u, hu, rfl⟩ := kf hx
    exact ⟨_, hu.1, rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cyl.Ward.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Ward
