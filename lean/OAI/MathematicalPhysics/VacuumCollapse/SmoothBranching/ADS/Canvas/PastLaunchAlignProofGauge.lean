module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasEmpty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCurveAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolarMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchAlignProofChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Changing Canvas gauge and the empty reference

For inversion:

* Small displacement and derivative through the tube. The map is
  injective even on a thickening, by convexity.
* To cover a slightly shorter tube, work first at radii strictly
  below the wall. Coverage there is a nonempty, closed and open
  condition. Then take closure.
* Invert using the thickening, so at every point (even at the rim)
  we get a smooth germ of inverse.
* The smallness estimates on composition and inverse use ordinary
  calculus with loss budgets.

At the end: empty reference metric including geodesic gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped RealArith

section
namespace Gauge.Transport

open _root_.Filter _root_.Set Ultra
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Real Topology
open scoped FastInstances FastInstances.Elementwise

section

variable {p : V 4} {f i : Gauge} {g : V 4 → Mat 4 4} {k : ℕ∞ω}

/-! ## Local action -/

lemma diff (h : ContDiffAt ℝ ∞ f.map p) : DifferentiableAt ℝ f.map p :=
  h.differentiableAt (by decide)

lemma good_comp (hf : Good f p) (hi : Good i (f.map p)) : Good (i.comp f) p where
  source := hf.source
  target := hi.target
  near_map := by
    filter_upwards [hf.near_map, hf.cd_map.continuousAt.eventually hi.near_map] with q h h'
    exact h'.comp q h
  near_scale := by
    filter_upwards [hf.near_map, hf.near_scale,
      hf.cd_map.continuousAt.eventually hi.near_scale] with q h hs h'
    exact hs.mul (h'.comp q h)
  det := by
    rw [comp_map, jacmat_comp (diff hi.cd_map) (diff hf.cd_map), Matrix.det_mul]
    exact mul_ne_zero hi.det hf.det
  pos := mul_pos hf.pos hi.pos
  factor_eq := by rw [hf.factor_eq, hi.factor_eq, comp_scale, mul_assoc]; rfl

lemma good_ident (hp : rad (sp p) ≤ π / 2) : Good ident p where
  source := hp
  target := hp
  near_map := Eventually.of_forall fun _ => contDiffAt_id
  near_scale := Eventually.of_forall fun _ => contDiffAt_const
  det := by dsimp only [ident]; rw [jacmat_id, Matrix.det_one]; exact one_ne_zero
  pos := one_pos
  factor_eq := (one_mul _).symm

lemma agree_act (h : Agree f i p) (g : V 4 → Mat 4 4) :
    f.act g =ᶠ[𝓝 p] i.act g := by
  filter_upwards [h.1.eventuallyEq_nhds, h.2] with q hm hs
  rw [act, act, hs, Coord.pullback, Coord.pullback, hm.eq_of_nhds,
    jacmat_eq_jac, jacmat_eq_jac, jac_congr hm]

lemma ident_act (g : V 4 → Mat 4 4) : ident.act g = g := by
  funext p
  dsimp only [act, ident, Coord.pullback, id_eq]
  rw [jacmat_id, pull_one, one_pow, one_smul]

lemma comp_act (hf : Good f p) (hi : Good i (f.map p)) (g : V 4 → Mat 4 4) :
    (i.comp f).act g =ᶠ[𝓝 p] f.act (i.act g) := by
  filter_upwards [hf.near_map, hf.cd_map.continuousAt.eventually hi.near_map] with q h h'
  rw [act, act, Coord.pullback, Coord.pullback, act, Coord.pullback, smul_pull, comp_scale,
    mul_pow, smul_smul, comp_map, jacmat_comp (diff h') (diff h), pull_mul]
  rfl

lemma phys_act (hf : Good f p) (g : V 4 → Mat 4 4) :
    phys 1 (f.act g) p = Coord.pullback f.map (phys 1 g) p := by
  rw [phys, act, Coord.pullback, Coord.pullback, phys, smul_pull, smul_smul,
    hf.factor_eq, mul_pow, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hf.pos.ne'), mul_one]

lemma basic_act (hf : Good f p) (hg : Basic 1 k g (f.map p))
    (hs : Sliced (f.act g p)) : Basic 1 k (f.act g) p := by
  have hc := hf.cd_map.continuousAt
  have hd : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k (f.act g) q := by
    have hk : k + 1 ≤ ∞ := (add_le_add_left hg.high 1).trans (by decide)
    filter_upwards [hf.near_map, hf.near_scale, hc.eventually hg.near_cd] with q hm hsc hg'
    exact ((hsc.of_le hg.high).pow 2).smul
      ((hg'.comp q (hm.of_le hg.high)).pull (hm.jacmat hk))
  refine ⟨one_pos, hg.low, hg.high, by simpa only [one_mul] using hf.source,
    hd, hd.self_of_nhds.continuousAt.eventually_sliced hs ?_⟩
  filter_upwards [hc.eventually hg.near_sliced] with q h
  exact (h.isSymm.pull _).smul _

lemma ricci_act [CurvatureAPI] (hf : ∀ᶠ q in 𝓝 p, Good f q) (hp : rad (sp p) < π / 2)
    (hg : Basic 1 k g (f.map p)) :
    Coord.ricci (phys 1 (f.act g)) p =
      Coord.pullback f.map (Coord.ricci (phys 1 g)) p := by
  have he : phys 1 (f.act g) =ᶠ[𝓝 p] Coord.pullback f.map (phys 1 g) :=
    hf.mono fun _ h => phys_act h g
  rw [Coord.ricci_congr he]
  have h := hf.self_of_nhds
  have hmet := Chart.phys_metric hg (by rw [one_mul]; exact h.interior_iff.mp hp)
  exact CurvatureAPI.ricci_pullback hmet (h.cd_map.of_le (by decide)) h.det

lemma solution_act [CurvatureAPI] (hf : Good f p) (hn : rad (sp p) < π / 2 → ∀ᶠ q in 𝓝 p, Good f q)
    (hg : Solution 1 k g (f.map p)) (hs : Sliced (f.act g p)) :
    Solution 1 k (f.act g) p where
  toBasic := basic_act hf hg.toBasic hs
  ricci hp := by
    rw [one_mul] at hp
    rw [ricci_act (hn hp) hp hg.toBasic, phys_act hf, Coord.pullback, Coord.pullback,
      hg.ricci (by rw [one_mul]; exact hf.interior_iff.mp hp), smul_pull]

lemma induces_act {c : ℝ} (hf : Good f p) (hp : rad (sp p) = π / 2)
    (hid : ∀ᶠ q in 𝓝 p, rad (sp q) = π / 2 → f.map q = q)
    (hi : Induces p (g p) c) :
    Induces p (f.act g p) (f.scale p ^ 2 * c) := by
  have he {v : V 4} (hv : sp p ⬝ᵥ sp v = 0) : jacmat f.map p *ᵥ v = v := by
    rw [Chart.tangent_agree one_pos (by rw [one_mul, hp]) (hf.cd_map.of_le (by decide))
      contDiffAt_id (by simpa only [one_mul, id_eq] using hid) hv, jacmat_id, Matrix.one_mulVec]
  intro v w hv hw
  rw [act, Coord.pullback, smul_bil, bil_pull, he hv, he hw, hid.self_of_nhds hp, hi v w hv hw,
    mul_assoc]

/-! ## Tubes -/

variable {L K : ℝ}

lemma tube_sub : tube L ⊆ ball 1 := fun _ hp => by
  change (1 : ℝ) * _ ≤ _
  rw [one_mul]
  exact hp.1

public lemma tube_mono (h : K ≤ L) : tube K ⊆ tube L :=
  fun _ hp => ⟨hp.1, hp.2.trans h⟩

public lemma tube_interior (hr : rad (sp p) < π / 2) (ht : |p 0| < L) : p ∈ interior (tube L) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hr),
    (continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds ht)] with q h h'
  exact ⟨h.le, h'.le⟩

public lemma tube_convex (L : ℝ) : Convex ℝ (tube L) := by
  intro p hp q hq a b ha hb hab
  have bound {x y c : ℝ} (hx : x ≤ c) (hy : y ≤ c) : a * x + b * y ≤ c :=
    (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
      (by rw [← add_mul, hab, one_mul])
  constructor
  · rw [sp_add, sp_smul, sp_smul]
    refine (rad_add_le ..).trans ?_
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact bound hp.1 hq.1
  · change |a * p 0 + b * q 0| ≤ L
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact bound hp.2 hq.2

public lemma tube_compact (L : ℝ) : IsCompact (tube L) := by
  have he : tube L = (fun q : ℝ × V 3 => tx q.1 q.2) '' (Icc (-L) L ×ˢ {x | rad x ≤ π / 2}) := by
    ext p
    constructor
    · intro hp
      exact ⟨(p 0, sp p), ⟨abs_le.mp hp.2, hp.1⟩, tx_sp p⟩
    · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      exact ⟨by rw [sp_tx]; exact hx, abs_le.mpr ht⟩
  rw [he]
  exact (isCompact_Icc.prod (isCompact_rad_le _)).image (continuous_fst.tx continuous_snd)

/-! ## Near-id inversion -/

lemma injOn {S : Set (V 4)} (hcv : Convex ℝ S)
    (hd : ∀ p ∈ S, ContDiffAt ℝ ∞ f.map p)
    (hder : ∀ p ∈ S, ‖fderiv ℝ (f.map - id) p‖ ≤ 3 / 4) :
    InjOn f.map S := by
  intro p hp q hq he
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (diff (hd x hx)).sub differentiableAt_id) hder hcv hq hp
  rw [Pi.sub_apply, Pi.sub_apply, he, sub_sub_sub_cancel_left, norm_sub_rev] at hb
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  rw [id_eq, id_eq] at hb
  rarith [hb]

structure Close (f : Gauge) (p : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ f.map p
  bound : ‖fderiv ℝ (f.map - id) p‖ ≤ 3 / 4

lemma Close.lower (h : Close f p) (v : V 4) :
    ‖v‖ ≤ 4 * ‖fderiv ℝ f.map p v‖ := by
  have hb := ((fderiv ℝ (f.map - id) p).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h.bound (norm_nonneg _))
  rw [fderiv_sub (diff h.cd) differentiableAt_id, fderiv_id, sub_apply,
    ContinuousLinearMap.id_apply, norm_sub_rev] at hb
  rarith [hb, norm_sub_norm_le v (fderiv ℝ f.map p v)]

lemma Close.inj (h : Close f p) : Function.Injective (fderiv ℝ f.map p) := by
  intro v w he
  have hb := h.lower (v - w)
  rw [map_sub, he, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hb
  exact hb

lemma Close.det (h : Close f p) : (jacmat f.map p).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro v w he
  apply h.inj
  simpa only [jacmat_mulVec] using he

lemma Close.strict (h : Close f p) :
    ∃ e : V 4 ≃L[ℝ] V 4, HasStrictFDerivAt f.map (e : V 4 →L[ℝ] V 4) p := by
  let e := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ f.map p).toLinearMap h.inj).toContinuousLinearEquiv
  have he : (e : V 4 →L[ℝ] V 4) = fderiv ℝ f.map p :=
    ContinuousLinearMap.ext (fun _ => rfl)
  exact ⟨e, he.symm ▸ h.cd.hasStrictFDerivAt (by decide)⟩

lemma Close.map_nhds (h : Close f p) :
    Filter.map f.map (𝓝 p) = 𝓝 (f.map p) :=
  let ⟨_, he⟩ := h.strict
  he.map_nhds_eq_of_equiv

lemma Close.cd_left_inv (h : Close f p) {j : V 4 → V 4}
    (hj : ∀ᶠ q in 𝓝 p, j (f.map q) = q) :
    ContDiffAt ℝ ∞ j (f.map p) := by
  obtain ⟨e, he⟩ := h.strict
  refine (h.cd.to_localInverse he.hasFDerivAt (by decide)).congr_of_eventuallyEq ?_
  rw [← h.map_nhds]
  exact eventually_map.mpr ((hj.and he.eventually_left_inverse).mono fun _ hq => hq.1.trans hq.2.symm)

structure Strong (f : Gauge) (p : V 4) : Prop extends Good f p where
  bound : ‖fderiv ℝ (f.map - id) p‖ ≤ 1 / 2

lemma Strong.close (h : Strong f p) : Close f p :=
  ⟨h.cd_map, h.bound.trans (by norm_num)⟩

lemma Strong.near_close (h : Strong f p) : ∀ᶠ q in 𝓝 p, Close f q :=
  let hd : ContinuousAt (fun q => ‖fderiv ℝ (f.map - id) q‖) p :=
    ((h.cd_map.sub contDiffAt_id).continuousAt_fderiv (by decide)).norm
  (h.near_map.and (hd.eventually (gt_mem_nhds
    (h.bound.trans_lt (by norm_num : (1 : ℝ) / 2 < 3 / 4))))).mono fun _ hq => ⟨hq.1, hq.2.le⟩

def back (f : Gauge) (j : V 4 → V 4) : Gauge where
  map := j
  scale y := (f.scale (j y))⁻¹

lemma Strong.inverse (h : Strong f p) {j : V 4 → V 4}
    (hj : ∀ᶠ q in 𝓝 p, j (f.map q) = q) :
    Agree ((back f j).comp f) ident p ∧
    Agree (f.comp (back f j)) ident (f.map p) ∧
    Good (back f j) (f.map p) := by
  have hp := hj.self_of_nhds
  have hs := h.cd_scale.continuousAt.eventually (lt_mem_nhds h.pos)
  have hr : f.map ∘ j =ᶠ[𝓝 (f.map p)] id := by
    rw [← h.close.map_nhds]
    exact eventually_map.mpr (hj.mono fun _ hq => congrArg f.map hq)
  refine ⟨⟨hj, ?_⟩, ⟨hr, ?_⟩, ?_⟩
  · filter_upwards [hj, hs] with q hq hs'
    change _ * (f.scale (j (f.map q)))⁻¹ = 1
    rw [hq, mul_inv_cancel₀ hs'.ne']
  · rw [← h.close.map_nhds]
    apply eventually_map.mpr
    filter_upwards [hj, hs] with q hq hs'
    change (f.scale (j (f.map q)))⁻¹ * f.scale (j (f.map q)) = 1
    rw [hq, inv_mul_cancel₀ hs'.ne']
  have hd : ∀ᶠ y in 𝓝 (f.map p), ContDiffAt ℝ ∞ j y := by
    rw [← h.close.map_nhds]
    exact eventually_map.mpr ((h.near_close.and (eventually_eventually_nhds.mpr hj)).mono
      fun _ hq => hq.1.cd_left_inv hq.2)
  have ht : Tendsto j (𝓝 (f.map p)) (𝓝 p) := by
    simpa only [hp] using hd.self_of_nhds.continuousAt.tendsto
  refine ⟨h.target, ?_, hd, ?_, ?_, ?_, ?_⟩
  · change rad (sp (j _)) ≤ _
    rw [hp]
    exact h.source
  · filter_upwards [hd, ht.eventually h.near_scale, ht.eventually hs] with y hy hsc hs'
    exact (hsc.comp y hy).inv hs'.ne'
  · have he : jacmat (j ∘ f.map) p = 1 := by
      rw [← jacmat_id (z := p), jacmat_eq_jac, jacmat_eq_jac]
      exact jac_congr hj
    have he' := congrArg Matrix.det he
    rw [jacmat_comp (hd.self_of_nhds.differentiableAt (by decide)) (diff h.cd_map),
      Matrix.det_mul, Matrix.det_one] at he'
    exact left_ne_zero_of_mul_eq_one he'
  · change 0 < (f.scale (j _))⁻¹
    rw [hp]
    exact inv_pos.mpr h.pos
  · change _ = (f.scale (j _))⁻¹ * factor 1 (j _)
    rw [hp, h.factor_eq, inv_mul_cancel_left₀ h.pos.ne']

lemma tube_injOn (h : ∀ p ∈ tube L, Strong f p) :
    InjOn f.map (tube L) :=
  injOn (tube_convex L) (fun p hp => (h p hp).cd_map)
    (fun p hp => (h p hp).close.bound)

/-- Extend injectivity to a convex thickening and choose inverse there. -/
lemma tube_left_inv (h : ∀ p ∈ tube L, Strong f p) :
    ∃ j : V 4 → V 4, ∀ p ∈ tube L, ∀ᶠ q in 𝓝 p, j (f.map q) = q := by
  have hs : tube L ⊆ interior {p | Close f p} :=
    fun p hp => mem_interior_iff_mem_nhds.mpr (h p hp).near_close
  obtain ⟨ε, hε, hs'⟩ := (tube_compact L).exists_thickening_subset_open isOpen_interior hs
  have hc := hs'.trans interior_subset
  have hi := injOn ((tube_convex L).thickening ε) (fun _ hp => (hc hp).cd)
    (fun _ hp => (hc hp).bound)
  refine ⟨Function.invFunOn f.map (Metric.thickening ε (tube L)), fun p hp => ?_⟩
  filter_upwards [Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hε _ hp)]
    with q hq
  exact hi.leftInvOn_invFunOn hq

/-- To cover a convex set by a closed set, it suffices to have a
nonempty and open intersection on the interior. -/
lemma cover {S T : Set (V 4)} (hS : Convex ℝ S) (hT : IsClosed T)
    (hn : (interior S ∩ T).Nonempty)
    (h : ∀ p ∈ interior S, p ∈ T → T ∈ 𝓝 p) : S ⊆ T := by
  obtain ⟨p, hp, hp'⟩ := hn
  have hi : interior S ⊆ T := by
    intro q hq
    by_contra hq'
    have hs : interior S ⊆ interior T ∪ Tᶜ := by
      intro r hr
      exact (em (r ∈ T)).imp_left fun hr' => mem_interior_iff_mem_nhds.mpr (h _ hr hr')
    obtain ⟨_, _, hr, hr'⟩ := hS.interior.isPreconnected _ _ isOpen_interior hT.isOpen_compl hs
      ⟨p, hp, mem_interior_iff_mem_nhds.mpr (h _ hp hp')⟩ ⟨q, hq, hq'⟩
    exact hr' (interior_subset hr)
  have hc := closure_minimal hi hT
  rw [hS.closure_interior_eq_closure_of_nonempty_interior ⟨p, hp⟩] at hc
  exact subset_closure.trans hc

public lemma time_le (p q : V 4) : |p 0| ≤ |q 0| + ‖q - p‖ := by
  rw [norm_sub_rev]
  rw [← sub_le_iff_le_add']
  exact (abs_le.mp (abs_abs_sub_abs_le_abs_sub (p 0) (q 0))).2.trans
    (norm_le_pi_norm (p - q) 0)

lemma tube_cover (h : ∀ p ∈ tube L, Strong f p)
    (hK : 0 ≤ K) (hL : K < L)
    (hm : ∀ p ∈ tube L, ‖f.map p - p‖ ≤ (L - K) / 4) :
    tube K ⊆ f.map '' tube L := by
  have hc : ContinuousOn f.map (tube L) :=
    fun p hp => (h p hp).cd_map.continuousAt.continuousWithinAt
  refine (tube_mono (show K ≤ (K + L) / 2 by rarith [hL])).trans
    (cover (tube_convex _) ((tube_compact L).image_of_continuousOn hc).isClosed ?_ ?_)
  · have hr : rad (sp (0 : V 4)) < π / 2 := by simpa using Real.pi_div_two_pos
    have h0 : 0 ∈ tube L := ⟨hr.le, by rw [Pi.zero_apply, abs_zero]; exact hK.trans hL.le⟩
    refine ⟨_, tube_interior ((h _ h0).interior_iff.mp hr) ?_, 0, h0, rfl⟩
    have hb := hm _ h0
    rw [sub_zero] at hb
    exact (norm_le_pi_norm (f.map 0) 0).trans_lt (hb.trans_lt (by rarith [hK, hL]))
  · rintro _ hq ⟨p, hp, rfl⟩
    rw [← (h p hp).close.map_nhds]
    apply image_mem_map
    have hr := Chart.int_lt tube_sub hq
    rw [one_mul] at hr
    refine mem_interior_iff_mem_nhds.mp (tube_interior ((h p hp).interior_iff.mpr hr)
      ((time_le p (f.map p)).trans_lt ?_))
    exact (add_le_add (interior_subset hq).2 (hm _ hp)).trans_lt (by rarith [hL])

lemma tube_inverse (h : ∀ p ∈ tube L, Strong f p)
    (hK : 0 ≤ K) (hL : K < L)
    (hm : ∀ p ∈ tube L, ‖f.map p - p‖ ≤ (L - K) / 4) :
    ∃ i, InverseOn f i (tube L) (tube K) ∧ ∀ p ∈ tube K, Good i p := by
  obtain ⟨j, hj⟩ := tube_left_inv h
  have hc := tube_cover h hK hL hm
  have hi := fun p hp => (h p hp).inverse (hj p hp)
  refine ⟨back f j, ⟨fun p hp => ?_, fun p hp => ?_, fun p hp _ => (hi p hp).1⟩, fun p hp => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := hc hp
    change j _ ∈ _
    rwa [(hj q hq).self_of_nhds]
  · obtain ⟨q, hq, rfl⟩ := hc hp
    exact (hi q hq).2.1
  · obtain ⟨q, hq, rfl⟩ := hc hp
    exact (hi q hq).2.2

lemma bijOn (h : ∀ p ∈ ball 1, Good f p)
    (hmap : ∀ p ∈ ball 1, ‖f.map p - p‖ ≤ 1)
    (hder : ∀ p ∈ ball 1, ‖fderiv ℝ (f.map - id) p‖ ≤ 1 / 2) :
    BijOn f.map (ball 1) (ball 1) := by
  have hs {L : ℝ} : ∀ p ∈ tube L, Strong f p :=
    fun p hp => ⟨h p (tube_sub hp), hder p (tube_sub hp)⟩
  refine ⟨fun p hp => ?_, fun p hp q hq => ?_, fun p hp => ?_⟩
  · show (1 : ℝ) * _ ≤ _
    simpa only [one_mul] using (h p hp).target
  · exact tube_injOn hs ⟨(h p hp).source, le_max_left _ _⟩ ⟨(h q hq).source, le_max_right _ _⟩
  · set K := |p 0|
    have hc := tube_cover hs (show 0 ≤ K from abs_nonneg _)
      (show K < K + 4 by rarith) (fun _ hq => (hmap _ (tube_sub hq)).trans (by rarith))
    exact image_mono tube_sub (hc ⟨(h p hp).source, le_rfl⟩)

end

/-! ## Smallness -/

variable {b : Budget} {A L K : Hy ℝ} {f i : Hy Gauge} {S T : Hy (Set (V 4))} {p : Hy (V 4)}

lemma weak {x B : Hy ℝ} (hx : x ≲[b] A) (h : A ≺[b] B) : x ≺ B := by
  have : x ≺[b] B := fun h' => h (h'.trans hx)
  exact this.strict

lemma quarter {x B : Hy ℝ} (hx : x ≲[b] A) (h : A ≺[b] B) (hB : Ev (0 < B)) :
    Ev (x ≤ B / 4) := by
  filter_upwards [(weak hx h).lt_mul (by norm_num : (0 : ℝ) < 1 / 4), hB] with _ hx' hB'
  rw [abs_of_pos hB', one_div, inv_mul_eq_div] at hx'
  exact (le_abs_self _).trans hx'.le

lemma half {x : Hy ℝ} (hx : x ≲[b] A) (h : A ≺[b] 1) : Ev (x ≤ 1 / 2) :=
  (quarter hx h (.of_forall one_pos)).mono fun hx' => hx'.trans (by norm_num)

lemma ev_good (h : Small b A f S) (hp : Ev (p ∈ S)) : Ev (Good f p) := by
  filter_upwards [h.good, hp] with _ hf hp
  exact hf _ hp

lemma strong_of_small (h : Small b A f S) : Ev (∀ p ∈ S, Strong f p) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  filter_upwards [ev_good h hp, half (h.map hp).fderiv.val h.tiny] with _ hg hd
  exact ⟨hg, hd⟩

lemma small_injOn (hf : Small b A f (tube L)) : Ev (InjOn f.map (tube L)) := by
  filter_upwards [strong_of_small hf] with _ h using tube_injOn h

lemma move_bound (hf : Small b A f S) {B : Hy ℝ} (h : A ≺[b] B) (hB : Ev (0 < B)) :
    Ev (∀ p ∈ S, ‖f.map p - p‖ ≤ B / 4) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hp => quarter (hf.map hp).val h hB

lemma small_mapsTo (hf : Small b A f (tube L))
    (h : Ev (L < K)) (hgap : A ≺[b] K - L) : Ev (MapsTo f.map (tube L) (tube K)) := by
  filter_upwards [h, hf.good, move_bound hf hgap (h.mono fun hh => sub_pos.mpr hh)] with _ h hg hm
  intro p hp
  refine ⟨(hg p hp).target, (time_le _ p).trans ?_⟩
  rw [norm_sub_rev]
  rarith [hp.2, hm p hp, h]

lemma check_target {x y : V 4} {c : ℝ} (hx : rad (sp x) ≤ π / 2)
    (hm : ‖y - x‖ ≤ 1 / 2) (hc : 0 < c)
    (he : factor 1 x = c * factor 1 y) :
    rad (sp y) ≤ π / 2 := by
  have hd : rad (sp y) - rad (sp x) ≤ 1 := by
    refine (rad_sub_rad_le ..).trans ?_
    rw [← sp_sub]
    exact (rad_le _).trans ((mul_le_mul
      (Real.sqrt_le_iff.mpr (by norm_num) : √(3 : ℕ) ≤ 2)
      ((norm_sp_le _).trans hm) (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hx' : 0 ≤ factor 1 x := by
    rcases hx.lt_or_eq with h | h
    · exact (factor_pos one_pos (by rwa [one_mul])).le
    · exact (factor_eq_zero (by rwa [one_mul])).ge
  rw [he, factor, one_mul, mul_nonneg_iff_of_pos_left hc] at hx'
  exact le_of_not_gt fun h => (Real.cos_neg_of_pi_div_two_lt_of_lt h
    (by rarith [hx, hd, Real.two_le_pi])).not_ge hx'

lemma small_intro (ht : A ≺[b] 1)
    (hc : Ev (∀ p ∈ S, rad (sp p) ≤ π / 2 ∧
      (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f.map q ∧ ContDiffAt ℝ ∞ f.scale q)
      ∧ factor 1 p = f.scale p * factor 1 (f.map p)))
    (hm : ∀ p : Hy (V 4), Ev (p ∈ S) →
      AllJetAt b A (f.map - id) p)
    (hs : ∀ p : Hy (V 4), Ev (p ∈ S) →
      AllJetAt b A (fun q => f.scale q - 1) p) :
    Small b A f S := by
  refine ⟨ht, ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_, hm _, hs _⟩
  filter_upwards [hp, hc, half (hm p hp).val ht, half (hm p hp).fderiv.val ht,
    half (hs p hp).val ht] with _ hp hc hm' hd hs'
  obtain ⟨hr, hn, he⟩ := hc p hp
  rw [Real.norm_eq_abs, abs_le] at hs'
  have hp' : 0 < f.scale p := by rarith [hs'.1]
  exact ⟨hr, check_target hr hm' hp' he, hn.mp (.of_forall fun _ => And.left),
    hn.mp (.of_forall fun _ => And.right),
    Close.det ⟨hn.self_of_nhds.1, hd.trans (by norm_num)⟩, hp', he⟩

lemma base (b : Budget) (c : ℝ) : c ≲[b] 1 :=
  b.bound_one.mpr (b.const c)

lemma jet_diff (b : Budget) (p : Hy (V 4)) :
    AllJetAt b 1 (fun q => q - p) p := by
  have h : ‖-p + p‖ ≲[b] 1 := by
    simp only [neg_add_cancel, norm_zero]
    exact base b 0
  refine ((AllJetAt.id h).comp_add_left (-p)).congr (.of_forall ?_)
  exact .of_forall fun q => by dsimp; rw [sub_eq_add_neg, add_comm]

lemma centered (hm : AllJetAt b 1 (f.map - id) p) :
    AllJetAt b 1 (fun q => f.map q - f.map p) p := by
  refine (((jet_diff b p).add hm).sub (.const hm.val)).congr (.of_forall ?_)
  exact .of_forall fun q => by dsimp; abel

lemma scale_bound (hs : AllJetAt b 1 (fun q => f.scale q - 1) p) :
    AllJetAt b 1 f.scale p :=
  (hs.add (.const (base b ‖(1 : ℝ)‖))).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma small_comp (hf : Small b A f S) (hi : Small b A i T)
    (hm : Ev (MapsTo f.map S T)) :
    Small b A (i.comp f) S := by
  have ht {p : Hy (V 4)} (hp : Ev (p ∈ S)) : Ev (f.map p ∈ T) := by
    filter_upwards [hm, hp] with _ hm hp using hm hp
  refine ⟨hf.tiny, ?_, fun hp => ?_, fun hp => ?_⟩
  · filter_upwards [hf.good, hi.good, hm] with _ hf hi hm
    exact fun p hp => good_comp (hf p hp) (hi _ (hm hp))
  · have hc := centered ((hf.map hp).mono hf.tiny.bound)
    refine (((hi.map (ht hp)).comp_centered hc).add (hf.map hp)).congr (.of_forall ?_)
    exact .of_forall fun q => (sub_add_sub_cancel _ (f.map q) q).symm
  · have hc := centered ((hf.map hp).mono hf.tiny.bound)
    have hs := scale_bound ((hf.scale hp).mono hf.tiny.bound)
    have hprod := hs.mul ((hi.scale (ht hp)).comp_centered hc)
    simp only [one_mul] at hprod
    refine (hprod.add (hf.scale hp)).congr (.of_forall ?_)
    exact .of_forall fun q => by dsimp; rw [comp_scale, mul_sub, mul_one, sub_add_sub_cancel]

/-! ## Inverse jet estimates -/

lemma post_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Hy (V 4 → E)} {v : E → F}
    (ht : A ≺[b] 1) (hu : AllJetAt b A u p) (hv : ContDiffAt ℝ ∞ v 0) :
    AllJetAt b 1 (fun q => v (u q)) p := by
  have h0 : Near (𝓝 (0 : E)) (u p) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(weak hu.val ht).lt_mul hε] with _ h
    rw [abs_one, mul_one, abs_norm] at h
    rwa [dist_zero_right]
  exact (hu.mono ht.bound).comp_left (AllJetAt.of_near hv h0)

def recip (z : V 4 →L[ℝ] V 4) : V 4 →L[ℝ] V 4 :=
  (z + ContinuousLinearMap.id ℝ _).inverse

lemma recip_cd : ContDiffAt ℝ ∞ recip 0 := by
  apply ContDiffAt.comp 0 _ (contDiffAt_id.add contDiffAt_const)
  simp only [id_eq, zero_add]
  exact contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ (V 4))

lemma deriv_inverse {f i : Gauge} {p : V 4}
    (hf : Strong f (i.map p)) (hi : Good i p)
    (hr : Agree (f.comp i) ident p) :
    ∀ᶠ q in 𝓝 p, HasFDerivAt i.map (recip (fderiv ℝ (f.map - id) (i.map q))) q := by
  filter_upwards [hi.cd_map.continuousAt.eventually hf.near_close,
    hi.near_map, hr.1.eventuallyEq_nhds] with q hf' hi' hr'
  obtain ⟨e, he⟩ := hf'.strict
  rw [fderiv_sub (diff hf'.cd) differentiableAt_id, fderiv_id, he.hasFDerivAt.fderiv,
    recip, sub_add_cancel, ContinuousLinearMap.inverse_equiv]
  have hd := (diff hi').hasFDerivAt
  have hc := (he.hasFDerivAt.comp q hd).congr_of_eventuallyEq
    (show id =ᶠ[𝓝 q] f.map ∘ i.map from hr'.symm)
  have heq : (e.symm : V 4 →L[ℝ] V 4) = fderiv ℝ i.map q := by
    refine ContinuousLinearMap.ext fun v => e.injective ?_
    have hv := congrArg (fun L : V 4 →L[ℝ] V 4 => L v) (hc.unique (hasFDerivAt_id q))
    exact (e.apply_symm_apply v).trans hv.symm
  rwa [heq]

lemma jet_inverse (ht : A ≺[b] 1)
    (hm : AllJetAt b A (f.map - id) (i.map p))
    (hs : AllJetAt b A (fun q => f.scale q - 1) (i.map p))
    (hf : Ev (Strong f (i.map p))) (hi : Ev (Good i p))
    (hr : Ev (Agree (f.comp i) ident p)) :
    AllJetAt b A (i.map - id) p ∧ AllJetAt b A (fun q => i.scale q - 1) p := by
  have hc : AllJetAt b 1 (fun q => i.map q - i.map p) p := by
    have h0 : ‖i.map p - i.map p‖ ≲[b] 1 := by
      simp only [sub_self, norm_zero]
      exact base b 0
    intro k
    induction k with
    | zero =>
      exact .of_order_zero (hi.mono fun h =>
        (h.cd_map.sub contDiffAt_const).of_le (by decide)) h0
    | succ k ih =>
      have hd := (post_zero ht hm.fderiv recip_cd k).comp_centered (f := i.map) ih (.const _)
      refine hd.of_hasFDerivAt h0 ?_
      filter_upwards [hf, hi, hr] with _ hf hi hr
      exact (deriv_inverse hf hi hr).mono fun _ h => h.sub_const _
  constructor
  · refine (hm.comp_centered hc).neg.congr ?_
    filter_upwards [hr] with _ h
    filter_upwards [h.1] with q hq
    change f.map (i.map q) = q at hq
    change i.map q - q = -(f.map (i.map q) - i.map q)
    rw [hq, neg_sub]
  · have hd : ContDiffAt ℝ ∞ (fun z : ℝ => (z + 1)⁻¹) 0 :=
      (contDiffAt_id.add contDiffAt_const).inv (by simp)
    have hprod := (hs.comp_centered hc).mul ((post_zero ht hs hd).comp_centered hc)
    simp only [mul_one, sub_add_cancel] at hprod
    refine hprod.neg.congr ?_
    filter_upwards [hr] with _ h
    filter_upwards [h.2] with q hq
    change i.scale q * f.scale (i.map q) = 1 at hq
    rw [← eq_inv_of_mul_eq_one_left hq, sub_mul, mul_comm (f.scale _), hq, one_mul, neg_sub]

lemma small_inverse (hf : Small b A f (tube L))
    (h : Ev (0 ≤ K ∧ K < L)) (hgap : A ≺[b] L - K) :
    ∃ i : Hy Gauge, Small b A i (tube K) ∧ Ev (InverseOn f i (tube L) (tube K)) := by
  have he : Ev (∃ i, InverseOn f i (tube L) (tube K) ∧ ∀ p ∈ tube K, Good i p) := by
    filter_upwards [strong_of_small hf, h, move_bound hf hgap (h.mono fun hh => sub_pos.mpr hh.2)]
      with _ hs h hm using tube_inverse hs h.1 h.2 hm
  obtain ⟨i, hi⟩ := ev_exists.mp he
  have hj {p : Hy (V 4)} (hp : Ev (p ∈ tube K)) :
      AllJetAt b A (i.map - id) p ∧ AllJetAt b A (fun q => i.scale q - 1) p := by
    have hx : Ev (i.map p ∈ tube L) := by
      filter_upwards [hi, hp] with _ hi hp using hi.1.mapsTo hp
    refine jet_inverse hf.tiny (hf.map hx) (hf.scale hx) ?_ ?_ ?_
    · filter_upwards [strong_of_small hf, hx] with _ h hx using h _ hx
    · filter_upwards [hi, hp] with _ hi hp using hi.2 _ hp
    · filter_upwards [hi, hp] with _ hi hp using hi.1.right _ hp
  obtain ⟨h1, h2⟩ := ev_and.mp hi
  exact ⟨i, ⟨hf.tiny, h2, fun hp => (hj hp).1, fun hp => (hj hp).2⟩, h1⟩

/-! ## Compact metric cost -/

variable {B : Hy ℝ} {g h : Hy (V 4 → Mat 4 4)}

lemma prod (hg : AllJetAt b A g p) (hh : AllJetAt b B h p) :
    AllJetAt b (A * B) (fun q => g q * h q) p :=
  hg.bilinear isBoundedBilinearMap_matrix_mul.toContinuousLinearMap hh

lemma tr (hg : AllJetAt b A g p) : AllJetAt b A (fun q => (g q)ᵀ) p :=
  hg.map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toLinearMap.toContinuousLinearMap

lemma jac_diff (hm : AllJetAt b A (f.map - id) p) :
    AllJetAt b A (fun q => jacmat f.map q - 1) p := by
  refine (hm.fderiv.map (matCL 4 4).symm.toContinuousLinearMap).congr ?_
  filter_upwards [(hm 1).cd] with _ hd
  have hc := hd.add contDiffAt_id
  simp only [Pi.sub_apply, sub_add_cancel] at hc
  filter_upwards [hc.eventually (by decide)] with q hq
  change jacmat f.map q - 1 = (matCL 4 4).symm _
  refine Matrix.ext_of_mulVec_single fun _ => ?_
  rw [matCL_symm_mulVec, Matrix.sub_mulVec, jacmat_mulVec, Matrix.one_mulVec,
    fderiv_sub (hq.differentiableAt (by decide)) differentiableAt_id, fderiv_id]
  rfl

def weight (f : Gauge) (p : V 4) : Mat 4 4 := f.scale p • jacmat f.map p

lemma act_weight (f : Gauge) (g : V 4 → Mat 4 4) (q : V 4) :
    f.act g q = (weight f q)ᵀ * g (f.map q) * weight f q :=
  (pull_smul ..).symm

lemma jac_bound (hm : AllJetAt b 1 (f.map - id) p) :
    AllJetAt b 1 (jacmat f.map) p :=
  ((jac_diff hm).add (.const (base b ‖(1 : Mat 4 4)‖))).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma weight_bound (hm : AllJetAt b 1 (f.map - id) p) (hs : AllJetAt b 1 f.scale p) :
    AllJetAt b 1 (weight f) p := by
  have hw := hs.smul (jac_bound hm)
  simp only [mul_one] at hw
  exact hw

lemma weight_diff (ht : A ≲[b] 1)
    (hm : AllJetAt b A (f.map - id) p) (hs : AllJetAt b A (fun q => f.scale q - 1) p) :
    AllJetAt b A (fun q => weight f q - 1) p := by
  have hw := hs.smul (jac_bound (hm.mono ht))
  simp only [mul_one] at hw
  refine (hw.add (jac_diff hm)).congr (.of_forall (.of_forall fun q => ?_))
  dsimp
  rw [weight, sub_smul, one_smul, sub_add_sub_cancel]

lemma jet_act (hf : AllJetAt b 1 (f.map - id) p)
    (hs : AllJetAt b 1 f.scale p)
    (hg : AllJetAt b A g (f.map p)) :
    AllJetAt b A (f.act g) p := by
  have hw := weight_bound hf hs
  have hj := prod (prod (tr hw) (hg.comp_centered (centered hf))) hw
  simp only [one_mul, mul_one] at hj
  exact hj.congr (.of_forall (.of_forall (act_weight _ _)))

lemma weight_action_diff (ht : A ≲[b] 1)
    (hm : AllJetAt b A (f.map - id) p) (hs : AllJetAt b A (fun q => f.scale q - 1) p)
    (hg : AllJetAt b 1 g (f.map p)) :
    AllJetAt b A (fun q => f.act g q - g (f.map q)) p := by
  have hm' := hm.mono ht
  have hw := weight_bound hm' (scale_bound (hs.mono ht))
  have hd := weight_diff ht hm hs
  have hc := hg.comp_centered (centered hm')
  have h1 := prod (prod (tr hd) hc) hw
  have h2 := prod hc hd
  simp only [one_mul, mul_one] at h1 h2
  refine (h1.add h2).congr (.of_forall (.of_forall fun q => ?_))
  dsimp
  rw [act_weight, Matrix.transpose_sub, Matrix.transpose_one, sub_mul, sub_mul, one_mul, mul_sub,
    mul_one, sub_add_sub_cancel]

lemma jet_act_sub (ht : A ≲[b] 1)
    (hf : AllJetAt b A (f.map - id) p)
    (hs : AllJetAt b A (fun q => f.scale q - 1) p)
    (hg : ∀ q : Hy (V 4), Ev (q ∈ segment ℝ p (f.map p)) → AllJetAt b 1 g q) :
    AllJetAt b A (f.act g - g) p := by
  have hc : AllJetAt b A (fun q => g (f.map q) - g q) p := by
    intro k
    have hm : PairAt b k A (fun q => f.map q - p) (fun q => q - p) p p := by
      refine .mk_same ?_ (jet_diff b p k) ?_
      · refine (((hf.mono ht).add (jet_diff b p)) k).congr (.of_forall ?_)
        exact .of_forall fun q => (sub_add_sub_cancel _ q _).symm
      · refine (hf k).congr (.of_forall ?_)
        exact .of_forall fun q => sub_sub_sub_cancel_right ..
    have hv : PairAt b k A g g (f.map p) p := by
      refine .of_segment (fun z hz => hg z ?_ _) hf.val
      exact hz.mono fun hz => by rwa [segment_symm]
    exact (hv.comp_sub (g := id) p p hm).sub_jet
  have hw := weight_action_diff ht hf hs (hg _ (.of_forall (right_mem_segment ..)))
  exact (hw.add hc).congr
    (.of_forall (.of_forall fun q => (sub_add_sub_cancel _ (g (f.map q)) _).symm))

public theorem makeAPI [CurvatureAPI] : Gauge.API where
  good_comp := good_comp
  good_ident := good_ident
  agree_act := agree_act
  ident_act := ident_act
  comp_act := comp_act
  phys_act := phys_act
  basic_act := basic_act
  ricci_act := ricci_act
  solution_act := solution_act
  induces_act := induces_act
  bijOn := bijOn
  small_intro := small_intro
  small_comp := small_comp
  small_mapsTo := small_mapsTo
  small_injOn := small_injOn
  small_inverse := small_inverse
  jet_act := jet_act
  jet_act_sub := jet_act_sub

end Gauge.Transport
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Canvas.Gauge.Transport.makeAPI

/-!
# The empty Canvas

`EmptyAPI`: compact cylinder metric in geodesic coordinates.
The Ricci curvature is transported rather than computed here.
-/

section
namespace Pure
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Matrix
open scoped Real _root_.ContDiff Matrix.Norms.Elementwise Topology
sb_fix_matrix

variable {p : V 4}

lemma dot (v w : V 4) : v ⬝ᵥ w = v 0 * w 0 + sp v ⬝ᵥ sp w := Fin.sum_univ_succ _

lemma eta_apply (v : V 4) : eta 4 *ᵥ v = tx (-v 0) (sp v) := by
  funext i
  induction i using Fin.cases <;> simp [eta, sp, mulVec_diagonal]

lemma outer_apply (u v : V 4) : vecMulVec u u *ᵥ v = (u ⬝ᵥ v) • u := by
  rw [vecMulVec_mulVec]
  funext i
  exact mul_comm (u i) _

lemma screen (p v : V 4) : emptyScreen p *ᵥ v =
    tx 0 (sp v - (dir (sp p) ⬝ᵥ sp v) • dir (sp p)) := by
  dsimp only [emptyScreen]
  rw [sub_mulVec, sub_mulVec, one_mulVec, outer_apply, outer_apply, dot, dot (tx 0 _),
    tx_zero, sp_tx, one_mul, zero_dotProduct, add_zero,
    tx_zero, sp_tx, zero_mul, zero_add, ← tx_smul, ← tx_smul, mul_one, smul_zero, mul_zero]
  conv => lhs; lhs; lhs; rw [← tx_sp v]
  rw [← tx_sub, ← tx_sub, sub_self, sub_zero, sub_zero]

lemma screen_sp (p : V 4) : emptyScreen p *ᵥ p = 0 := by
  have hd : dir (sp p) ⬝ᵥ sp p = rad (sp p) := by
    rw [dir, smul_dotProduct, ← rad_sq, smul_eq_mul, sq,
      ← mul_assoc, mul_comm (rad _)⁻¹, mul_inv_mul_cancel]
  rw [screen, hd, rad_smul_dir, sub_self]
  simp

lemma screen_sq (p v : V 4) :
    emptyScreen p *ᵥ emptyScreen p *ᵥ v = emptyScreen p *ᵥ v := by
  have hd : dir (sp p) ⬝ᵥ (sp v - (dir (sp p) ⬝ᵥ sp v) • dir (sp p)) = 0 := by
    by_cases h : sp p = 0
    · rw [h, dir_zero, zero_dotProduct]
    · rw [dotProduct_sub, dotProduct_smul, ← rad_sq, rad_dir h, one_pow, smul_eq_mul,
        mul_one, sub_self]
  rw [screen, screen, sp_tx, hd, zero_smul, sub_zero]

lemma gauss (p : V 4) : emptyMetric p *ᵥ p = eta 4 *ᵥ p := by
  rw [emptyMetric, add_mulVec, smul_mulVec, screen_sp, smul_zero, add_zero]

lemma radial (p : V 4) : emptyMetric p *ᵥ tx 0 (sp p) = tx 0 (sp p) := by
  rw [emptyMetric_eq_of_sp (sp_tx 0 (sp p)).symm, gauss, eta_apply, sp_tx, tx_zero, neg_zero]

lemma time (p : V 4) : emptyMetric p *ᵥ tx 1 0 = -tx 1 0 := by
  rw [emptyMetric, add_mulVec, smul_mulVec, screen, eta_apply, ← tx_neg]
  simp

lemma symmetric (p : V 4) : (emptyMetric p).IsSymm := by
  have h (u : V 4) : (vecMulVec u u).IsSymm := by
    ext i j
    exact mul_comm _ _
  exact (isSymm_eta _).add (((isSymm_one.sub (h _)).sub (h _)).smul _)

lemma bil_eq (p v w : V 4) :
    bil (emptyMetric p) v w =
      -(v 0 * w 0) + (sp v ⬝ᵥ sp w) +
      (Real.sinc (rad (sp p)) ^ 2 - 1) *
        ((sp v ⬝ᵥ sp w) - (dir (sp p) ⬝ᵥ sp v) * (dir (sp p) ⬝ᵥ sp w)) := by
  rw [emptyMetric, add_bil, smul_bil, bil_eta, bil, screen, dot, tx_zero, sp_tx,
    mul_zero, zero_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (sp v) (dir _), mul_comm (dir _ ⬝ᵥ sp w)]

lemma positive (hp : rad (sp p) < π) : 0 < Real.sinc (rad (sp p)) := by
  exact sinc_pos (rad_nonneg _) hp

lemma sliced (hp : rad (sp p) < π) : Sliced (emptyMetric p) := by
  refine sliced_of_pos (symmetric _) (u := tx 1 0) ?_ ?_
  · simp [bil_eq]
  · intro v hv hne
    have hv' : 0 < rad (sp v) := by
      refine rad_pos_iff.mpr fun h => hne ?_
      simpa [hv, h] using (tx_sp v).symm
    rw [bil_eq, hv, ← rad_sq]
    rarith [mul_pos (pow_pos (positive hp) 2) (pow_pos hv' 2),
      mul_nonneg (sub_nonneg.mpr
        (pow_le_one₀ (positive hp).le (Real.sinc_le_one _) (n := 2)))
        (sq_nonneg (dir (sp p) ⬝ᵥ sp v))]

lemma inv_eq (hp : rad (sp p) < π) :
    (emptyMetric p)⁻¹ =
      eta 4 + ((Real.sinc (rad (sp p)) ^ 2)⁻¹ - 1) • emptyScreen p := by
  have hl : eta 4 * emptyScreen p = emptyScreen p := by
    refine ext_of_mulVec_single fun _ => ?_
    rw [← mulVec_mulVec, screen, eta_apply, sp_tx, tx_zero, neg_zero]
  have hr : emptyScreen p * eta 4 = emptyScreen p := by
    refine ext_of_mulVec_single fun _ => ?_
    rw [← mulVec_mulVec, screen, eta_apply, sp_tx, screen]
  have hs : emptyScreen p * emptyScreen p = emptyScreen p :=
    ext_of_mulVec_single fun _ => by rw [← mulVec_mulVec, screen_sq]
  apply Matrix.inv_eq_right_inv
  rw [emptyMetric, add_mul, mul_add, eta_mul_eta, Matrix.mul_smul, hl, Matrix.smul_mul,
    mul_add, hr, Matrix.mul_smul, hs, smul_add, smul_smul, ← add_smul,
    add_assoc, ← add_smul]
  have h (s : ℝ) (hs : s ≠ 0) : s⁻¹ - 1 + (s - 1 + (s - 1) * (s⁻¹ - 1)) = 0 := by
    rarith [mul_inv_cancel₀ hs]
  rw [h _ (pow_ne_zero 2 (positive hp).ne'), zero_smul, add_zero]

lemma fg (p : V 4) : FG 1 emptyMetric p := by
  refine ⟨radial p, ?_⟩
  intro hp v w hv _
  rw [one_mul] at hp
  rw [bil_eq, dir, smul_dotProduct, hv, smul_zero, hp,
    Real.sinc_of_ne_zero Real.pi_div_two_pos.ne', Real.sin_pi_div_two,
    one_div, inv_div]
  rarith

lemma ortho (B : Mat 4 4) (hB : Bᵀ * B = 1)
    (he : B *ᵥ tx 1 0 = tx 1 0 ∨ B *ᵥ tx 1 0 = -tx 1 0) (p : V 4) :
    pull (emptyMetric (B *ᵥ p)) B = emptyMetric p := by
  have hb (v w : V 4) : (B *ᵥ v) ⬝ᵥ B *ᵥ w = v ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hB, one_mulVec]
  have ht (v w : V 4) : (B *ᵥ v) 0 * (B *ᵥ w) 0 = v 0 * w 0 := by
    have ht (w : V 4) : tx 1 0 ⬝ᵥ w = w 0 := by rw [dot]; simp
    rw [← ht v, ← ht w, ← hb (tx 1 0) v, ← hb (tx 1 0) w]
    rcases he with h | h
    · rw [h, ht, ht]
    · rw [h, neg_dotProduct, neg_dotProduct, ht, ht, neg_mul_neg]
  have hs (v w : V 4) : sp (B *ᵥ v) ⬝ᵥ sp (B *ᵥ w) = sp v ⬝ᵥ sp w := by
    have h := hb v w
    rwa [dot, dot v, ht, add_right_inj] at h
  have hr : rad (sp (B *ᵥ p)) = rad (sp p) := by rw [rad, hs]; rfl
  refine bil_ext fun v w => ?_
  rw [bil_pull, bil_eq, bil_eq, dir, dir]
  simp only [smul_dotProduct, hr, ht, hs]

lemma rev_emptyMetric : rev emptyMetric = emptyMetric :=
  funext (ortho _ (by rw [(isSymm_eta _).eq, eta_mul_eta])
    (.inr (by rw [eta_apply, tx_zero, sp_tx, ← tx_neg, neg_zero])))

lemma even (p : V 4) : emptyMetric (-p) = emptyMetric p := by
  refine bil_ext fun v w => ?_
  rw [bil_eq, bil_eq, sp_neg, rad_neg, dir_neg, neg_dotProduct, neg_dotProduct, neg_mul_neg]

section Calculus

variable (hc : ContDiff ℝ ∞ emptyMetric)
include hc

lemma diff (p : V 4) : DifferentiableAt ℝ emptyMetric p :=
  hc.contDiffAt.differentiableAt (by decide)

lemma deriv_center (hp : sp p = 0) : fderiv ℝ emptyMetric p = 0 := by
  have he : emptyMetric = fun q => emptyMetric (q - p) :=
    funext fun q => emptyMetric_eq_of_sp (by rw [sp_sub, hp, sub_zero])
  rw [he, fderiv_comp_sub, sub_self]
  have h0 : emptyMetric ∘ Neg.neg = emptyMetric := funext even
  have hd := (diff hc (-0)).hasFDerivAt.comp 0 (hasFDerivAt_id _).neg
  change HasFDerivAt (emptyMetric ∘ Neg.neg) _ _ at hd
  rw [h0, neg_zero] at hd
  refine ContinuousLinearMap.ext fun v => ?_
  have heq := DFunLike.congr_fun hd.fderiv v
  rw [ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg,
    ContinuousLinearMap.id_apply] at heq
  ext i j
  exact neg_eq_self.mp (congrArg (fun m : Mat 4 4 => m i j) heq.symm)

lemma deriv_gauss (p u : V 4) :
    fderiv ℝ emptyMetric p u *ᵥ p = eta 4 *ᵥ u - emptyMetric p *ᵥ u := by
  have h := isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply
    (diff hc p) differentiableAt_id u
  simp only [id_eq, gauss, fderiv_id, ContinuousLinearMap.id_apply] at h
  have he := isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply (x := p)
    (differentiableAt_const (eta 4)) differentiableAt_id u
  simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply, fderiv_const_apply,
    _root_.zero_apply, zero_mulVec, zero_add] at he
  exact eq_sub_of_add_eq (h.symm.trans he)

lemma radial_geodesic [CurvatureAPI] (v : V 4) (t : ℝ) (hp : rad (sp (t • v)) < π) :
    Coord.christApply emptyMetric (t • v) v v = 0 := by
  let p := t • v
  have hg : Coord.IsMetricAt 1 emptyMetric p :=
    ⟨hc.contDiffAt.of_le (by decide), .of_forall symmetric, (sliced hp).det_ne⟩
  suffices h : ∀ u, bil (emptyMetric p) u (Coord.christApply emptyMetric p v v) = 0 by
    apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hg.isUnit_det)
    rw [mulVec_zero]
    exact dotProduct_self_eq_zero.mp (h _)
  intro u
  rw [hg.bil_christApply]
  by_cases ht : t = 0
  · rw [deriv_center hc (by simp [p, ht])]
    simp [bil]
  have he : emptyMetric p *ᵥ v = eta 4 *ᵥ v := by
    have hr : emptyMetric p *ᵥ t • v = eta 4 *ᵥ t • v := gauss p
    rwa [mulVec_smul, mulVec_smul, smul_right_inj ht] at hr
  have hd (a w : V 4) :
      t * bil (fderiv ℝ emptyMetric p w) a v =
        bil (eta 4) a w - bil (emptyMetric p) a w := by
    rw [bil, ← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul]
    rw [show t • v = p from rfl, deriv_gauss hc, dotProduct_sub]
    rfl
  have h0 (w : V 4) : bil (eta 4) w v - bil (emptyMetric p) w v = 0 := by
    rw [bil, bil, he, sub_self]
  rw [show bil (fderiv ℝ emptyMetric p v) u v = 0 from
      (mul_eq_zero.mp ((hd u v).trans (h0 _))).resolve_left ht,
    show bil (fderiv ℝ emptyMetric p u) v v = 0 from by
      apply (mul_eq_zero.mp _).resolve_left ht
      rw [hd, (isSymm_eta _).bil_comm, (symmetric _).bil_comm, h0],
    add_zero, sub_zero, mul_zero]

end Calculus

lemma smooth : ContDiff ℝ ∞ emptyMetric := by
  rw [← funext ESU.pull_expJac]
  exact contDiff_const.pull ESU.contDiff_expJac

lemma disk_phys (hp : p ∈ polarToDisk.source) :
    phys 1 emptyMetric =ᶠ[𝓝 p] Coord.pullback polarToDisk bgAdS := by
  filter_upwards [polarToDisk.open_source.mem_nhds hp] with q hq
  rw [Coord.pullback, bgAdS, smul_pull, phys, factor, one_mul, defZ_polarToDisk hq,
    ← pullback_polarToDisk hq]
  rfl

lemma valid [GeoCurveTheory] [CurvatureAPI] (hp : rad (sp p) ≤ π / 2) :
    Valid 1 ∞ emptyMetric p := by
  have hr := hp.trans_lt (half_lt_self Real.pi_pos)
  have hd := mem_polarToDisk.mpr hr
  have hb : Basic 1 ∞ emptyMetric p := by
    refine ⟨one_pos, by decide, le_rfl, by rwa [one_mul],
      .of_forall fun _ => smooth.contDiffAt, ?_⟩
    filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
      (gt_mem_nhds hr)] with q h using sliced h
  refine ⟨⟨hb, fun hx => ?_⟩, (fg p).boundary⟩
  have hz : defZ (polarToDisk p) ≠ 0 := by
    rw [defZ_polarToDisk hd]
    simpa only [factor, one_mul] using (factor_pos one_pos hx).ne'
  rw [Coord.ricci_congr (disk_phys hd), (disk_phys hd).eq_of_nhds,
    ((GeoCurveTheory.bgAdS_metric _ hz).of_le (by decide)).ricci_pullback
      (contDiffAt_polarToDisk hd) (det_polarToDisk_ne hd),
    Coord.pullback, Coord.pullback, GeoCurveTheory.bgAdS_ricci _ hz,
    smul_pull, one_pow, mul_one]

public lemma emptyAPI [GeoCurveTheory] [CurvatureAPI] : EmptyAPI where
  smooth := smooth
  deriv_center hp := deriv_center smooth hp
  bil_eq := bil_eq
  time := time
  radial := radial
  gauss := gauss
  inv_eq := inv_eq
  sliced := sliced
  valid := valid
  fg := fg
  radial_geodesic := radial_geodesic smooth
  ortho := ortho
  rev_emptyMetric := rev_emptyMetric

end Pure
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Canvas.Pure.emptyAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas
