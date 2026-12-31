module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabRayPull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Localization to tubes

Part of tube continuation (ADS, `atube`): L² estimates using the
sheet charts for change of coordinates (`RayPullAPI`, Center, Flux)
and localization of retarded primitives (`LocAPI`, Hit, Sweep, Loc).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open Tube.Extensions SmoothBranching.Extensions
open scoped DecArith RealArith

open MeasureTheory _root_.Filter Topology
open Ultra CEFE
open scoped _root_.ContDiff FastInstances FastInstances.Normed Fleet

/-!
## Center: Periodization between physical and ray coordinates

Part of tube continuation (ADS, `atube`). For stability analysis,
we change coordinates on a ray collar and periodize as fields on
another copy of spacetime. See `RayPull`.
-/

namespace RayPull
open _root_.Set

/-! ### Centering and deck transforms -/

variable {x z : V 4}

def Centered (x : V 4) := ∀ i, sp x i ∈ Ico (-(1/2)) (1/2)

lemma center_time (x : V 4) : center x 0 = x 0 := tx_zero ..

lemma centered (x : V 4) : Centered (center x) := by
  intro i
  rw [center, sp_tx]
  exact ⟨by darith [Int.floor_le (sp x i + 1/2)],
    by darith [Int.lt_floor_add_one (sp x i + 1/2)]⟩

lemma center_lat (x : V 4) : ∃ k, center x = x + lat k := by
  refine ⟨fun i => -⌊sp x i + 1/2⌋, ?_⟩
  conv_rhs => lhs; rw [← tx_sp x]
  rw [lat, ← tx_add, add_zero, center]
  exact congrArg _ (funext fun i => by rw [Pi.add_apply, Int.cast_neg, sub_eq_add_neg])

lemma center_per : SpacePer center := by
  intro x k
  simp only [center, Pi.add_apply, sp_add, lat, tx_zero, add_zero, sp_tx]
  exact congrArg _ (funext fun i => by rw [add_right_comm, Int.floor_add_intCast, Int.cast_add,
    add_sub_add_right_eq_sub])

lemma Centered.center_eq (h : Centered x) : center x = x := by
  refine (congrArg (tx (x 0)) (funext fun i => ?_)).trans (tx_sp _)
  change sp x i - ↑⌊sp x i + 1/2⌋ = _
  rw [Int.floor_eq_zero_iff.mpr ⟨by darith [(h i).1], by darith [(h i).2]⟩,
    Int.cast_zero,sub_zero]

lemma Centered.transverse_le (h : Centered x) : ‖transverse x‖ ≤ 1/2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact fun i => abs_le.mpr ⟨(h i.succ).1,(h i.succ).2.le⟩

lemma stamp_time (x : V 4) : stamp x 0 = x 0 := one_mul _

lemma transverse_stamp (x : V 4) : transverse (stamp x) = (4 : ℝ) • transverse x := by
  funext i
  fin_cases i <;> rfl

lemma disc_small (hx : stamp x ∈ disc 1) : ‖transverse x‖ < 0.25 := by
  change ‖transverse _‖ < _ at hx
  rw [transverse_stamp,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<4)] at hx
  darith [hx]

lemma stamp_deck (j : ℤ) : stamp (lat (Pi.single 0 j)) = deck j := by
  funext i
  simp only [deck, stamp_apply, stampScale, lat]
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [tx_succ]
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), Int.cast_zero, mul_zero,
        Pi.single_eq_of_ne (show i.succ.succ ≠ 1 from
          fun h => (Fin.succ_ne_zero i) (Fin.succ_injective _ h))]

lemma center_phase (hx : ‖transverse x‖ + ‖transverse (center x)‖ < 1) :
    ∃ j, stamp (center x) = stamp x + deck j := by
  obtain ⟨k,hk⟩ := center_lat x
  refine ⟨k 0, ?_⟩
  rw [hk,map_add, ←stamp_deck]
  refine congrArg (fun k => stamp x + stamp (lat k)) (funext fun i => ?_)
  cases i using Fin.cases with
  | zero => rw [Pi.single_eq_same]
  | succ i =>
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    have h := (norm_sub_le ..).trans_lt ((add_comm ..).symm.trans_lt hx)
    rw [hk,transverse_add,add_sub_cancel_left] at h
    have hi : |(k i.succ : ℝ)| < 1 := (norm_le_pi_norm _ i).trans_lt h
    have : |k i.succ| < 1 := by exact_mod_cast hi
    rw [abs_lt] at this
    omega

lemma stamp_pd (i : Fin 4) (x : V 4) :
    pd i (stamp : V 4 → V 4) x = stampScale i • Pi.single i 1 := by
  refine stamp.hasFDerivAt.pd.trans ?_
  funext j
  change stampScale j * _ = stampScale i * _
  simp only [Pi.single_apply]; split
  · subst_vars; rfl
  · rw [mul_zero,mul_zero]

/-! ### Pull -/

lemma rayCut_bounds (a c : ℝ) (z : V 4) : rayCut a c z ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _,
    Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _) fun _ _ =>
      Real.smoothTransition.le_one _⟩

lemma rayCut_bound (a c : ℝ) (z : V 4) : ‖rayCut a c z‖ ≤ 1 := by
  have h := rayCut_bounds a c z
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

variable [Setup]

lemma inner₀ : 0 ≤ 0.8*r := by darith [Setup.r_pos]
lemma inner₁ : 0.8*r < 0.85*r := by darith [Setup.r_pos]
lemma inner₂ : 0.85*r < 0.9*r := by darith [Setup.r_pos]

lemma small_stamp (hx : stamp x ∈ disc r) : ‖transverse x‖ < 0.25 :=
  disc_small (disc_mono Setup.r_le hx)

lemma center_phase_disc (hx : stamp x ∈ disc r) :
    ∃ j, stamp (center x) = stamp x + deck j :=
  center_phase (by darith [small_stamp hx,(centered x).transverse_le])

lemma curtain_zero (hz : z ∉ disc (0.9*r)) : curtain z = 0 :=
  rayCut_zero inner₀ inner₁ (fun h => hz (disc_mono inner₂.le h))

lemma curtain_cd : ContDiff ℝ ∞ curtain := rayCut_cd

lemma curtain_time (z : V 4) : pd 0 curtain z = 0 := by
  rw [← tx_sp z]
  apply (hasDerivAt_tx_left (curtain_cd.differentiable (by simp) _)).unique
  simp only [curtain,rayCut,transverse,sp_tx]
  exact hasDerivAt_const ..

variable [Load] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Fld E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma to_per [SMul ℝ E] (s : Bool) (f : Fld E) : SpacePer (toRay s f) := by
  intro x k; simp only [toRay, center_per x k]

variable [UIdx] (h : Loaded) (s : Bool)
include h

lemma to_local (f : Fld E) (hx : x ∈ disc 0.7) :
    toRay s f x = ((curtain • (f ∘ chart s)) ∘ stamp) x := by
  rw [toRay]; change _ = curtain (stamp x) • f _
  by_cases hz : ‖transverse x‖ + ‖transverse (center x)‖ < 1
  · obtain ⟨j,e⟩ := center_phase hz
    rw [e, (h.ray s).turn, curtain, rayCut_per (stamp x) j]
  · change ‖transverse x‖ < _ at hx
    have hx₁ : stamp x ∉ disc (0.9*r) :=
      fun hh => hz (by darith [small_stamp (disc_mono collar_inner.le hh),
        (centered x).transverse_le])
    have hx₂ : stamp (center x) ∉ disc (0.9*r) :=
      fun hh => hz (by darith [small_stamp (disc_mono collar_inner.le hh),hx])
    rw [curtain_zero hx₁, curtain_zero hx₂, zero_smul,zero_smul]

lemma to_near (f : Fld E) (hx : Centered x) :
    toRay s f =ᶠ[𝓝 x] ((curtain • (f ∘ chart s)) ∘ stamp) := by
  have hx' : x ∈ disc 0.7 := hx.transverse_le.trans_lt (by norm_num)
  exact ((disc_open _).eventually_mem hx').mono fun _ => to_local h s f

lemma to_fine (hf : Fine f) : Fine (toRay s f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,to_per s _⟩
  obtain ⟨k,hk⟩ := center_lat x
  have ha : ContDiffAt ℝ ∞ (toRay s f) (x + lat k) :=
    ((curtain_cd.smul (hf.cd.comp (h.chartCd s))).comp stamp.contDiff).contDiffAt.congr_of_eventuallyEq
      (to_near h s f (hk ▸ centered x))
  refine (ha.comp x (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq ?_
  exact .of_forall fun y => (to_per s f y k).symm

lemma pd_to (hf : Fine f) (hx : Centered x) (i : Fin 4) :
    pd i (toRay s f) x = stampScale i •
      (pd i curtain (stamp x) • f (chart s (stamp x)) +
      curtain (stamp x) • fderiv ℝ f (chart s (stamp x)) (pd i (chart s) (stamp x))) := by
  have da := curtain_cd.differentiable (by simp) (stamp x)
  have db := (h.chartCd s).differentiable (by simp) (stamp x)
  have dc := (hf.diff _).comp (stamp x) db
  rw [(to_near h s f hx).pd_eq, pd_comp (da.smul dc) stamp.differentiableAt,
    stamp_pd, map_smul]
  rw [← pd, pd_smul da dc,pd_comp (hf.diff _) db]; rfl

lemma to_time (hf : Fine f) (b : Fld (V 4))
    (hb : ∀ z ∈ disc (0.9*r), b (chart s z) = pd 0 (chart s) z) :
    pd 0 (toRay s f) = toRay s (advect b f) := by
  funext x
  obtain ⟨k,hk⟩ := center_lat x
  rw [toRay, ← ((to_fine h s hf).pd 0).periodic x k, ← hk,
    pd_to h s hf (centered x), curtain_time,zero_smul,zero_add,
    show stampScale 0 = 1 from rfl, one_smul]
  by_cases hx : stamp (center x) ∈ disc (0.9*r)
  · rw [advect,hb _ hx,fderiv_apply_eq_sum_pd]
  · simp only [curtain_zero hx, zero_smul]

lemma to_off (f : Fld E) (hx : Centered x) (hx' : stamp x ∉ disc r) :
    toRay s f =ᶠ[𝓝 x] 0 := by
  refine (to_near h s f hx).trans ?_
  have ha : 0.9*r < ‖transverse (stamp x)‖ := collar_inner.trans_le (not_lt.mp hx')
  refine ((transverseL.continuous.comp stamp.continuous).norm.continuousAt.eventually
    (lt_mem_nhds ha)).mono fun y hy => ?_
  change curtain (stamp y) • (_ : E) = 0
  have : 0.9*r < ‖transverse (stamp y)‖ := hy
  rw [curtain_zero (fun hh => not_lt_of_ge this.le hh),zero_smul]

/-! ### Push -/

lemma from_via (f : Fld E) :
    fromRay s f = viaCollar s (f ∘ stamp.symm) := by
  funext y
  simp only [fromRay, alpha, viaCollar, viaRay, Function.comp_apply]
  split
  · rename_i hy
    have he : y 0 = stamp.symm (back s y) 0 := by
      rw [(onRay_back hy).time h, stamp_symm_apply, show stampScale 0 = 1 from rfl,div_one]
    rw [tag, he, tx_sp, smul_eq_mul, mul_one]
  · rw [zero_smul]

omit [Setup] [Load] [UIdx] h in
lemma stamped_per (hf : Fine f) : RayPer (f ∘ stamp.symm) := by
  intro z k
  simp only [Function.comp_apply]
  rw [map_add, ← stamp_deck, stamp.symm_apply_apply, hf.periodic]

lemma from_apply (hf : Fine f) (hx : stamp x ∈ disc r) :
    fromRay s f (chart s (stamp x)) =
      rayCut (0.9*r) (0.95*r) (stamp x) • f x := by
  rw [from_via h, viaCollar, h.via_chart s (rayCut_per.smul (stamped_per hf)) hx,
    Function.comp_apply, stamp.symm_apply_apply]

lemma from_off (f : Fld E) (hx : x ∉ tube s r) : fromRay s f x = 0 := by
  rw [from_via h]; exact viaRay_off _ hx

lemma regular (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Regular s E where
  to_fine := to_fine h s
  from_fine hf := by
    rw [from_via h]
    exact h.collar_fine s (stamped_per hf)
      fun _ _ => (hf.cd.comp stamp.symm.contDiff).contDiffAt
  to_eq f x hx := by
    have hx' := disc_mono (inner₁.trans (inner₂.trans collar_inner)).le hx
    rw [to_local h s f ((small_stamp hx').trans (by norm_num : (0.25:ℝ)<0.7))]
    change curtain (stamp x) • f _ = _
    rw [curtain,rayCut_one inner₀ inner₁ (le_of_lt hx), one_smul]
  from_eq hf x hx := by
    have hx' := disc_mono (inner₁.trans inner₂).le hx
    rw [from_apply h s hf (disc_mono collar_inner.le hx'),
      rayCut_one collar_nn collar_width (le_of_lt hx'), one_smul]
  time := to_time h s

end RayPull

/-!
## Flux: Mass flow between coordinate systems

Part of tube continuation (ADS, `atube`). Proof of the contract
`RayPullAPI`. In centered fundamental cells the stamped ray chart is
an honest bijection of collars, so the mass estimates for pushing
and pulling follow from the Jacobian change of variables.
-/

namespace RayPull
open _root_.Set

variable [Setup]

section
variable [UIdx] {x : V 4}

/-! ### Centered cell -/

def plate : Set (V 4) := {x ∈ slab | Centered x}

lemma meas_plate : MeasurableSet plate := by
  refine meas_slab.inter ?_
  change MeasurableSet {x | Centered x}
  simp only [Centered,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (measurable_pi_apply i.succ)

lemma int_plate {f : Fld ℝ} (hf : Continuous f) : IntegrableOn f plate := by
  let a : V 3 := fun _ => -(1/2)
  let c : V 3 := fun _ => 1/2
  refine (hf.continuousOn.integrableOn_compact (isCompact_Icc (a := tx firstTime a)
    (b := tx topTime c))).mono_set fun x hx => ?_
  simp only [mem_Icc, Pi.le_def, @Fin.forall_fin_succ 3, tx_zero, tx_succ]
  exact ⟨⟨hx.1.1,fun i => (hx.2 i).1⟩,hx.1.2,fun i => (hx.2 i).2.le⟩

lemma integral_plate {f : Fld ℝ} (hp : SpacePer f) (hf : Continuous f) :
    ∫ x in plate, f x = ∫ x, f x ∂svol := by
  let a : V 3 := fun _ => -(1/2)
  let c : V 3 := fun _ => 1/2
  let R := univ.pi (fun i => Ico (a i) (c i))
  have eq : R =ᵐ[volume] Icc a (a+1) := by
    have : a+1 = c := funext fun _ => by change -(1/2)+(1:ℝ) = 1/2; norm_num
    rw [this]
    exact Measure.univ_pi_Ico_ae_eq_Icc
  have h : MeasurePreserving (fun z => tx z.1 z.2) ((volume.restrict times).prod
      (volume.restrict (Icc a (a+1)))) (volume.restrict plate) := by
    have e : times ×ˢ R = (fun z => tx z.1 z.2) ⁻¹' plate := by
      ext
      simp only [R, mem_prod, mem_preimage, Set.mem_pi, mem_univ, forall_true_left, plate,
        slab, slabTo, mem_ofPred, Centered, sp_tx, tx_zero]
      rfl
    rw [← Measure.restrict_congr_set eq, Measure.prod_restrict,e]
    exact measurePreserving_tx.restrict_preimage meas_plate
  rw [integral_svol hf.integrable_svol,
    ← h.integral_comp (txCLE 3).toHomeomorph.measurableEmbedding f,
    integral_prod (fun x => f (tx x.1 x.2)) ((h.integrable_comp (int_plate hf).1).mpr (int_plate hf))]
  congr 1; exact funext fun t => (hp.slice t).integral_Icc a

/-! ### Collar zones -/

def src := plate ∩ stamp ⁻¹' disc r

lemma meas_src : MeasurableSet src :=
  meas_plate.inter ((disc_open _).measurableSet.preimage stamp.continuous.measurable)

lemma src_ray (hx : x ∈ src) : stamp x ∈ slab ∩ disc r := by
  refine ⟨?_, hx.2⟩
  change stamp x 0 ∈ times; rw [stamp_time]; exact hx.1.1

variable [Load] (h : Loaded) (s : Bool)

def dst := plate ∩ tube s r
def route := chart s ∘ stamp
def jac (x : V 4) := |(fderiv ℝ (route s) x).det|

include h

lemma route_cd : ContDiff ℝ ∞ (route s) := (h.chartCd s).comp stamp.contDiff

lemma route_time (x : V 4) : route s x 0 = x 0 :=
  ((h.ray s).time _).trans (stamp_time x)

lemma cont_jac : Continuous (jac s) :=
  (ContinuousLinearMap.continuous_det.comp
    ((route_cd h s).continuous_fderiv (by simp))).abs

lemma chart_centered (hx : x ∈ disc r) : Centered (chart s x) := by
  intro i
  obtain ⟨hl,hr⟩ := abs_le.mp ((norm_le_pi_norm _ i).trans ((h.ray s).bound x hx))
  exact ⟨(by norm_num : -(1/2) ≤ (-0.4 : ℝ)).trans hl, hr.trans_lt (by norm_num)⟩

lemma route_bij : BijOn (route s) src (dst s) := by
  refine ⟨fun x hx => ?_,fun x hx y hy e => ?_,fun y hy => ?_⟩
  · exact ⟨⟨(h.slab_chart s _).mpr (src_ray hx).1,chart_centered h s hx.2⟩,
      chart_mem_tube s hx.2⟩
  · obtain ⟨k,hk⟩ := (h.ray s).inj _ hx.2 _ hy.2 e.symm
    rw [← stamp_deck, ← map_add] at hk
    rw [← hx.1.2.center_eq, ← hy.1.2.center_eq, stamp.injective hk, center_per]
  · obtain ⟨z,hz,k,e⟩ := hy.2
    have ey : chart s z = y := by
      rw [← hy.1.2.center_eq,e, center_per, (chart_centered h s hz).center_eq]
    obtain ⟨j,ej⟩ := center_phase_disc (show stamp (stamp.symm z) ∈ disc r from by
      rw [stamp.apply_symm_apply]; exact hz)
    rw [stamp.apply_symm_apply] at ej
    have ee : route s (center (stamp.symm z)) = y := by
      rw [route, Function.comp_apply, ej, (h.ray s).turn, ey]
    refine ⟨_, ⟨⟨?_,centered _⟩,?_⟩,ee⟩
    · change center (stamp.symm z) 0 ∈ times
      rw [← route_time h s (center (stamp.symm z)), ee]; exact hy.1.1
    · rw [mem_preimage, ej, disc_add_deck]; exact hz

lemma integral_dst (f : Fld ℝ) :
    ∫ x in dst s, f x = ∫ x in src, jac s x * f (route s x) := by
  rw [← (route_bij h s).image_eq]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume meas_src
    (fun x _ => ((route_cd h s).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    (route_bij h s).injOn f

end

/-! ### Comparing masses -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable [UIdx] {f : Fld E} {g : Fld F} {R : Set (V 4)} (Λ : ℝ)

lemma mass_plate (hf : Fine f) : mass Λ f ^ 2 = ∫ x in plate, height Λ f x ^ 2 :=
  mass_sq.trans (integral_plate (fun x k => congrArg (· ^ 2) (spacePer_height Λ hf x k))
    ((cont_height Λ hf.cont).pow 2)).symm

lemma mass_area (hf : Fine f) (hoff : ∀ x ∈ plate, x ∉ R → f x = 0) :
    mass Λ f ^ 2 = ∫ x in plate ∩ R, height Λ f x ^ 2 := by
  rw [mass_plate _ hf]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero meas_plate inter_subset_left
  rintro x ⟨hx,hn⟩
  rw [height, hoff x hx (fun h => hn ⟨hx,h⟩), norm_zero,mul_zero]
  simp

lemma area_le (hf : Fine f) (h : R ⊆ plate) :
    ∫ x in R, height Λ f x ^ 2 ≤ mass Λ f ^ 2 := by
  rw [mass_plate _ hf]
  exact setIntegral_mono_set (int_plate ((cont_height Λ hf.cont).pow 2))
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ hx => h hx)

variable [Load] {s : Bool} (h : Loaded) {J K : ℝ}

include h

lemma pull_le (hf : Fine f) (hg : Fine g) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hj : ∀ x ∈ src, 1 ≤ J * jac s x)
    (hoff : ∀ x ∈ plate, stamp x ∉ disc r → g x = 0)
    (hk : ∀ x ∈ src, ‖g x‖ ≤ K * ‖f (route s x)‖) :
    mass Λ g ≤ (√J * K) * mass Λ f := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) mass_nonneg)
  rw [mul_pow,mul_pow,Real.sq_sqrt hJ,mass_area _ hg (R := stamp ⁻¹' disc r) hoff]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (area_le Λ hf (R := dst s) inter_subset_left) (by positivity))
  change (∫ x in src, _) ≤ _
  rw [integral_dst h, ← integral_const_mul]
  refine setIntegral_mono_on ((int_plate ((cont_height Λ hg.cont).pow _)).mono_set
    inter_subset_left) ((int_plate (continuous_const.mul ((cont_jac h s).mul
      (((cont_height Λ hf.cont).comp (route_cd h s).continuous).pow _)))).mono_set
        inter_subset_left) meas_src fun x hx => ?_
  have b : height Λ g x ≤ K * height Λ f (route s x) := by
    rw [height,height,route_time h, mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (hk x hx) (wt_pos ..).le
  refine (pow_le_pow_left₀ height_nonneg b 2).trans ?_
  rarith [hj x hx * sq_nonneg (K * height Λ f (route s x))]

lemma push_le (hf : Fine f) (hJ : 0 ≤ J) (hj : ∀ x ∈ src, jac s x ≤ J) :
    mass Λ (fromRay s f) ≤ √J * mass Λ f := by
  have hg := (regular h s E).from_fine hf
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) mass_nonneg)
  rw [mul_pow,Real.sq_sqrt hJ,mass_area _ hg (fun x _ => from_off h s f)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (area_le Λ hf (R := src) inter_subset_left) hJ)
  change (∫ x in dst s, _) ≤ _
  rw [integral_dst h, ← integral_const_mul]
  refine setIntegral_mono_on ((int_plate ((cont_jac h s).mul
      (((cont_height Λ hg.cont).comp (route_cd h s).continuous).pow _))).mono_set
    inter_subset_left) ((int_plate (continuous_const.mul ((cont_height Λ hf.cont).pow _))).mono_set
      inter_subset_left) meas_src fun x hx => ?_
  refine mul_le_mul (hj x hx) (pow_le_pow_left₀ height_nonneg ?_ _) (sq_nonneg _) hJ
  rw [height,height,route_time h,route,Function.comp_apply,from_apply h s hf hx.2,norm_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (rayCut_bound ..))
    (wt_pos ..).le

end

/-! ### Uniform constants -/

omit [Setup] in
lemma det_eq (f : Fld (V 4)) (x : V 4) :
    (fderiv ℝ f x).det = (jacmat f x).det :=
  (LinearMap.det_toMatrix' _).symm

def factor : ℝ := |stamp.toContinuousLinearMap.det|

omit [Setup] in
lemma factor_pos : 0 < factor :=
  abs_pos.mpr ((LinearEquiv.coe_det stamp.toLinearEquiv).symm.trans_ne (Units.ne_zero _))

lemma jac_eq [UIdx] [Load] (h : Loaded) (s : Bool) (x : V 4) :
    jac s x = |(fderiv ℝ (chart s) (stamp x)).det| * factor := by
  rw [jac, route, fderiv_comp _ ((h.chartCd s).differentiable (by simp) _)
    stamp.differentiableAt, stamp.hasFDerivAt.fderiv, factor, ← abs_mul]
  exact congrArg abs (LinearMap.det_comp _ _)

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise in
lemma chart_upper [Ready] [Pick] (s : Bool) :
    ∃ J : ℝ, 0 < J ∧ Ev (∀ z ∈ slab ∩ disc r, |(fderiv ℝ (chart s) z).det| < J) := by
  apply uniform_ceiling
  intro z hz
  simp only [det_eq]
  exact ((chart_season s hz).jacmat.smooth contDiff_id.matrix_det).val

lemma jac_bounds [Ready] [Pick] (s : Bool) :
    ∃ J : ℝ, 0 < J ∧ Ev ((∀ x ∈ src, jac s x ≤ J) ∧ (∀ x ∈ src, 1 ≤ J * jac s x)) := by
  obtain ⟨U,hU,hu⟩ := chart_upper s
  obtain ⟨A,_,ha⟩ := uniformizeBound (fun z => z ∈ slab ∩ disc r) (fun _ => 1)
    (fun z => (jacmat (chart s) z).det) (given.discMargin s)
  refine ⟨max (U * factor) (A / factor), (mul_pos hU factor_pos).trans_le (le_max_left ..), ?_⟩
  filter_upwards [loaded,hu,ha] with _ h u a
  constructor
  · intro x hx
    rw [jac_eq h]
    exact le_max_of_le_left (mul_le_mul_of_nonneg_right (u _ (src_ray hx)).le factor_pos.le)
  · intro x hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))
    rw [jac_eq h, det_eq, mul_comm _ factor, ← mul_assoc, div_mul_cancel₀ _ factor_pos.ne']
    exact le_trans (le_abs_self _) (a _ (src_ray hx))

def fee [Load] (s : Bool) (i : Fin 4) (z : V 4) :=
  stampScale i * (‖pd i curtain z‖ + 4 * ‖pd i (chart s) z‖)

lemma fee_nonneg [Load] (s : Bool) (i : Fin 4) (z : V 4) : 0 ≤ fee s i z :=
  mul_nonneg (stampScale_pos i).le (by positivity)

lemma fee_bound [Ready] [Pick] (s : Bool) :
    ∃ K : ℝ, 1 ≤ K ∧ Ev (∀ i, ∀ z ∈ slab ∩ disc r, fee s i z ≤ K) := by
  obtain ⟨C, _, hc⟩ := uniform_ceiling (fun z => z ∈ slab ∩ disc r)
    (fun z => ∑ i, fee s i z) (fun _ hz => Bound.sum fun i _ =>
      .const_mul _ (.add
        ((rayCut_season (n := 1) q₀_pos.le (ev_and.mp hz).2).pd i).val
        (.const_mul _ ((chart_season s hz).pd i).val)))
  exact ⟨max 1 C,le_max_left ..,hc.mono fun hi i z hz => le_max_of_le_right
    (le_trans (Finset.single_le_sum (fun j _ => fee_nonneg s j z) (Finset.mem_univ i))
      (hi z hz).le)⟩

lemma pd_bound [UIdx] [Load] (h : Loaded) (s : Bool) {f : Fld E}
    (hf : Fine f) (i : Fin 4) {x} (hx : x ∈ src) :
    ‖pd i (toRay s f) x‖ ≤
      fee s i (stamp x) * ‖(f (route s x), parts f (route s x))‖ := by
  rw [pd_to h s hf hx.1.2, norm_smul,Real.norm_eq_abs, abs_of_pos (stampScale_pos i),
    fee,mul_assoc,add_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add ?_ ?_)) (stampScale_pos i).le
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (norm_nonneg _)
  · rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (rayCut_bound ..)).trans ?_
    refine ((fderiv ℝ f _).le_opNorm _).trans ?_
    rw [mul_right_comm 4]
    refine mul_le_mul_of_nonneg_right ((norm_fderiv_le_sum_pd ..).trans ?_) (norm_nonneg _)
    rw [show (4:ℝ)= (Fintype.card (Fin 4) : ℝ) from by norm_num,
      ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j _ => (norm_le_pi_norm (parts f (route s x)) j).trans (le_max_right ..)

lemma control [Ready] [Pick] (s : Bool) :
    ∃ C : ℝ, 0 < C ∧ Ev (Control s C E) := by
  obtain ⟨J,hJ,hj⟩ := jac_bounds s
  obtain ⟨K,hK,hk⟩ := fee_bound s
  have Kp := one_pos.trans_le hK
  have hp : 0 < √J * K := by positivity
  refine ⟨_,hp,?_⟩
  filter_upwards [loaded,hj,hk] with _ h j k
  constructor
  · intro f hf Λ
    refine pull_le Λ h hf (to_fine h s hf) hJ.le Kp.le j.2
      (fun _ hx ho => (to_off h s f hx.2 ho).self_of_nhds) fun x hx => ?_
    rw [toRay,hx.1.2.center_eq,norm_smul]
    exact mul_le_mul_of_nonneg_right ((rayCut_bound ..).trans hK) (norm_nonneg _)
  · intro f hf Λ
    exact (push_le Λ h hf hJ.le j.1).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) hK) mass_nonneg)
  · intro f hf Λ i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (localMass.pair hf.cont hf.parts.cont) hp.le)
    refine pull_le Λ h (hf.pair hf.parts) ((to_fine h s hf).pd i) hJ.le Kp.le j.2 ?_ ?_
    · intro x hx ho
      rw [(to_off h s f hx.2 ho).pd_eq]
      simp [pd]
    · exact fun _ hx => (pd_bound h s hf i hx).trans
        (mul_le_mul_of_nonneg_right (k i _ (src_ray hx)) (norm_nonneg _))

end RayPull

theorem rayPullProvider : RayPullAPI where
  regular := RayPull.regular
  control s _ := RayPull.control s

/-!
## Hit: Tube hit volume

Part of tube continuation (ADS, `atube`). At speed scale `t`,
the fraction of ray-kernel velocities hitting the tube of radius
`a` is bounded by a constant times `(a/t)²`. Both for input hits
and output hits (reverse the sign); with slab restriction.
We use the sheet chart geometry (uniform Lipschitz local inverse).
-/

namespace Hit
open _root_.Set Metric
open scoped ENNReal NNReal

/-! ### Box volume -/

def box (z : V 4) (d a : ℝ) :=
  Icc (tx (z 0 - d) (tx (z 1 - d) (fun _ : Fin 2 => -a)))
      (tx (z 0 + d) (tx (z 1 + d) (fun _ : Fin 2 => a)))

lemma mem_box {z v : V 4} {d a : ℝ} (hd : dist v z ≤ d) (ha : v ∈ disc a) :
    v ∈ box z d a := by
  have h i : |v i - z i| ≤ d := (dist_le_pi_dist v z i).trans hd
  have g i : |transverse v i| ≤ a := (norm_le_pi_norm _ i).trans (le_of_lt ha)
  simp only [box, mem_Icc, Pi.le_def, @Fin.forall_fin_succ 3, @Fin.forall_fin_succ 2,
    tx_zero, tx_succ]
  have b i : z i - d ≤ v i ∧ v i ≤ z i + d := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (h i)
    exact ⟨by rarith [h₁], by rarith [h₂]⟩
  exact ⟨⟨(b 0).1,(b 1).1,fun i => (abs_le.mp (g i)).1⟩,
    (b 0).2,(b 1).2,fun i => (abs_le.mp (g i)).2⟩

lemma vol_box (z : V 4) {d a : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) :
    volume (box z d a) = ENNReal.ofReal ((2*d)^2 * (2*a)^2) := by
  simp only [box,Real.volume_Icc_pi, Fin.prod_univ_succ, tx_zero, tx_succ]
  have e (x : ℝ) : x+d-(x-d)=2*d := by rarith
  rw [Fin.prod_univ_zero,mul_one,e,e,sub_neg_eq_add, ← two_mul a,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), sq,sq,mul_assoc]

variable [Setup]

section
variable [UIdx] [Load]

def hits (s : Bool) (x : V 4) (t a : ℝ) : Set (V 4) :=
  {v | x + t • v ∈ slab ∩ tube s a}

variable {J d a t : ℝ} {s : Bool} {B : ℝ≥0} (x : V 4)

lemma vol_chart (h : Loaded) (hj : ∀ z ∈ slab ∩ disc r, |(fderiv ℝ (chart s) z).det| < J)
    (z : V 4) (hJ : 0 ≤ J) (hd : 0 ≤ d) (ha : 0 ≤ a) :
    volume (chart s '' (box z d a ∩ (slab ∩ disc r))) ≤
      ENNReal.ofReal (J * ((2*d)^2 * (2*a)^2)) := by
  have m : MeasurableSet (box z d a ∩ (slab ∩ disc r)) :=
    measurableSet_Icc.inter (meas_slab.inter (disc_open _).measurableSet)
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume m (fun y _ =>
    ((h.chartCd s).differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)).trans
      ((setLIntegral_mono' m (g := fun _ => ENNReal.ofReal J) (fun y hy =>
        ENNReal.ofReal_le_ofReal (hj y hy.2).le)).trans ?_)
  rw [setLIntegral_const, ENNReal.ofReal_mul hJ, ← vol_box z hd ha]
  exact mul_le_mul' le_rfl (measure_mono inter_subset_left)

lemma vol_ball (h : Loaded) (lip : RayLip s (r/2) r B d)
    (hj : ∀ z ∈ slab ∩ disc r, |(fderiv ℝ (chart s) z).det| < J)
    (p : V 4) (hJ : 0 ≤ J) (hd : 0 < d) (ha : 0 ≤ a) (ha' : a ≤ r/2)
    (ht : t ≠ 0) (ht' : |t| ≤ 1) :
    volume (hits s x t a ∩ ball p (d/3)) ≤
      ENNReal.ofReal ((J * (4*B*d)^2) * (a / |t|)^2) := by
  rcases (hits s x t a ∩ ball p (d/3)).eq_empty_or_nonempty with hem|hne
  · rw [hem, measure_empty]; exact bot_le
  obtain ⟨v,⟨hv, z,hz,k,e⟩,hv'⟩ := hne
  have hz' : z ∈ disc (r/2) := disc_mono ha' hz
  have hr : r/2 ≤ r := half_le_self Setup.r_pos.le
  have zs : z ∈ slab := ((show OnRay s (x + t • v) z from
    ⟨disc_mono hr hz',k,e⟩).inSlab h).mp hv
  let U := box z (B*(|t| * d)) a ∩ (slab ∩ disc r)
  have sub : hits s x t a ∩ ball p (d/3) ⊆
      (fun y => t • y) ⁻¹' ((fun y => (x - lat k) + y) ⁻¹' (chart s '' U)) := by
    rintro u ⟨⟨hu,hua⟩,hu'⟩
    have hdist : dist (x + t • u) (chart s z + lat k) < |t| * d := by
      rw [← e,dist_add_left, dist_smul₀,Real.norm_eq_abs]
      exact mul_lt_mul_of_pos_left
        ((dist_triangle_right u v p).trans_lt ((add_lt_add (mem_ball.mp hu') (mem_ball.mp hv')).trans
          (by rarith [hd]))) (abs_pos.mpr ht)
    obtain ⟨w,hw,ew,bw⟩ := lip.inv ⟨zs,hz'⟩ hu
      (hdist.trans_le (mul_le_of_le_one_left hd.le ht'))
    have hw' : OnRay s (x + t • u) w := ⟨hw,k,ew⟩
    refine ⟨w,⟨mem_box (bw.trans (mul_le_mul_of_nonneg_left hdist.le B.coe_nonneg))
      ((hw'.inTube h (ha'.trans hr)).mp hua), (hw'.inSlab h).mp hu,hw⟩, ?_⟩
    dsimp only
    rw [sub_add_eq_add_sub, ew, add_sub_cancel_right]
  refine (measure_mono sub).trans ?_
  rw [Measure.addHaar_preimage_smul _ ht, measure_preimage_add,
    show Module.finrank ℝ (V 4) = 4 by simp, abs_inv, abs_pow]
  refine (mul_le_mul' le_rfl (vol_chart h hj z hJ (by positivity) ha)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  have e2 := congrArg (· ^ 2) (mul_inv_cancel₀ (abs_ne_zero.mpr ht))
  rw [div_eq_mul_inv, ← inv_pow]
  rarith [(e2) * (J * (4*B*d)^2 * (a * |t|⁻¹)^2)]

end

/-! ### Velocity hit estimate -/

/-- Hit-volume control for a sheet at all small radii. -/
def Sights [UIdx] [Load] (s : Bool) (C : ℝ) :=
  ∀ {a t : ℝ}, 0 ≤ a → a ≤ r/2 → t ≠ 0 → |t| ≤ 1 →
    ∀ x, volume (hits s x t a ∩ closedBall 0 2) ≤
      ENNReal.ofReal (C * (a / |t|)^2)

lemma sights [Ready] [Pick] (s : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ Ev (Sights s C) := by
  obtain ⟨B,d,hd,lip⟩ := rayLip s (half_lt_self Setup.r_pos) le_rfl
  obtain ⟨J,hJ,hj⟩ := RayPull.chart_upper s
  obtain ⟨P,hP⟩ := (isCompact_closedBall (0 : V 4) 2).elim_finite_subcover
    (fun p => ball p (d/3)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (by positivity)⟩)
  refine ⟨P.card * (J * (4*B*d)^2), by positivity, ?_⟩
  filter_upwards [loaded,lip,hj] with _ h lip hj
  intro a t ha ha' ht ht' x
  refine (measure_mono (inter_subset_inter_right _ hP)).trans ?_
  rw [inter_iUnion₂]
  refine (measure_biUnion_finset_le ..).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p _ => vol_ball x h lip hj p hJ.le hd ha ha' ht ht'

lemma vol [Ready] [Pick] {d : ℝ} (hd : 0 < d) (s : Bool) :
    svol.real (tube s (w^d)) ≲ (w^d)^2 := by
  obtain ⟨C,hC,h⟩ := sights s
  refine le_bound (c := C) (.of_forall measureReal_nonneg) ?_
  filter_upwards [span,h,wp_lt hd (half_pos Setup.r_pos)] with _ hs h ha
  let x : V 4 := tx firstTime 0
  have v := h (wppos d).le ha.le one_ne_zero (by simp) x
  rw [abs_one,div_one] at v
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [svol,Measure.restrict_apply' meas_cell, ← measure_preimage_add volume x]
  refine (measure_mono ?_).trans v
  rintro y ⟨hy,hc⟩
  refine ⟨?_,mem_closedBall_zero_iff.mpr ?_⟩
  · change x + 1 • y ∈ slab ∩ tube s (w^d)
    rw [one_smul]
    exact ⟨cell_sub hc,hy⟩
  · have h₁ (i) : 0 ≤ y i := nonneg_of_le_add_right (hc.1 i)
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr fun i => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (h₁ i)]
    cases i using Fin.cases with
    | zero =>
      have ht : firstTime + y 0 ≤ topTime := hc.2 0
      darith [ht,hs.length]
    | succ i =>
      have ht : 0 + y i.succ ≤ 1 := hc.2 i.succ
      darith [ht]

lemma Sights.drum [UIdx] [Load] {s : Bool} {C t a : ℝ}
    (h : Sights s C) (hC : 0 ≤ C) (ha : 0 ≤ a) (ha' : a ≤ r/2)
    (ht : t ≠ 0) (ht' : |t| ≤ 1) (x : V 4) :
    volume.real (hits s x t a ∩ drum) ≤ C * (a / |t|)^2 :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono
    (inter_subset_inter_right _ (fun _ hv => mem_closedBall_zero_iff.mpr
      (drum_norm hv)))).trans (h ha ha' ht ht' x))

end Hit

/-!
## Sweep: A Schur estimate with velocity localization

Part of tube continuation (ADS, `atube`). At a fixed scale, if
input or output is localized, we gain by the fraction of velocities
actually contributing (to the power 1/2 in L²). For general input and
output regions, we pay the geometric mean of these fractions.
-/

namespace Hit
open _root_.Set

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [Setup] [UIdx]

def winners (S : Set (V 4)) (t : ℝ) (x : V 4) :=
  drum ∩ {v | x + t • v ∈ slab ∩ S}

structure Survey (S : Set (V 4)) (t A : ℝ) : Prop where
  meas : MeasurableSet S
  per (x k) : x + lat k ∈ S ↔ x ∈ S
  nn : 0 ≤ A
  vol (x) : volume.real (winners S t x) ≤ A

variable {S T : Set (V 4)} {t A B : ℝ}

lemma meas_win (hS : MeasurableSet S) (t : ℝ) (x : V 4) :
    MeasurableSet (winners S t x) :=
  compact_drum.measurableSet.inter ((meas_slab.inter hS).preimage
    (continuous_const.add (continuous_id.const_smul t)).measurable)

/-! ### Sweep through a window -/

section
omit [Setup] [UIdx]
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {p : X → V 4} {f : X → ℝ}

open Classical in
def see (s : Set (V 4)) (x : V 4) (a : ℝ) := if x ∈ s then a else 0

omit [MeasurableSpace X] in
lemma see_eq :
    (fun y => see S (p y) (f y)) = (p ⁻¹' S).indicator f := by
  funext y
  by_cases h : p y ∈ S
  · rw [indicator_of_mem (show y ∈ p ⁻¹' S from h), see, ite_eq_left h]
  · rw [indicator_of_notMem (show y ∉ p ⁻¹' S from h), see, ite_eq_right h]

lemma see_int (hm : MeasurableSet S) (hp : Measurable p) (hf : Integrable f μ) :
    Integrable (fun y => see S (p y) (f y)) μ := by
  rw [see_eq]
  exact hf.indicator (hm.preimage hp)

lemma see_set (hm : MeasurableSet S) (hp : Measurable p) {Q : Set X} :
    ∫ y in Q, see S (p y) (f y) ∂μ = ∫ y in Q ∩ (p ⁻¹' S), f y ∂μ := by
  rw [see_eq,setIntegral_indicator (hm.preimage hp)]

end

section
variable {H : Fld ℝ}

lemma Survey.cross (h : Survey S t A) (hp : SpacePer H) (hc : Continuous H) (b : V 4) :
    ∫ x in S, see slab (x-b) (H (x-b)) ∂svol =
      ∫ x, see (slab ∩ S) (x+b) (H x) ∂svol := by
  let g y := see S (y+b) (H y)
  have p : SpacePer g := by
    intro x k
    unfold g
    rw [hp,add_right_comm]
    by_cases hx : x+b ∈ S
    · rw [see,ite_eq_left ((h.per ..).mpr hx),see,ite_eq_left hx]
    · rw [see,ite_eq_right (mt (h.per ..).mp hx),see,ite_eq_right hx]
  have c := hc.comp (continuous_id.add (continuous_const (y := -b)))
  have e : (fun x => g (x + -b)) = fun x => see S x (H (x + -b)) := by
    simp only [g, neg_add_cancel_right]
  have k := integral_cross (-b) p (by
    rw [e]; exact see_int h.meas measurable_id' c.integrable_svol.restrict)
    (see_int h.meas (measurable_id'.add_const _) hc.integrable_svol.restrict)
  rw [neg_neg,e,see_set h.meas measurable_id',
    see_set h.meas (measurable_id'.add_const _)] at k
  simp only [sub_eq_add_neg]
  rw [see_set meas_slab (measurable_id'.add_const _), inter_comm, see_eq,
    integral_indicator ((meas_slab.inter h.meas).preimage (measurable_id'.add_const _))]
  exact k

lemma int_drum {f : V 4 × V 4 → ℝ} (hf : Continuous f) :
    Integrable f (svol.prod (volume.restrict drum)) := by
  rw [svol,Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (compact_cell.prod compact_drum)

def stream (H : Fld ℝ) (t : ℝ) (x : V 4) :=
  ∫ v in drum, see slab (x-t•v) (H (x-t•v))

lemma int_stream (hc : Continuous H) (t : ℝ) :
    Integrable (fun z => see slab (z.1-t•z.2) (H (z.1-t•z.2)))
      ((svol.restrict S).prod (volume.restrict drum)) := by
  have c : Continuous (fun z : V 4 × V 4 => z.1-t•z.2) :=
    continuous_fst.sub (continuous_snd.const_smul t)
  refine see_int meas_slab c.measurable ?_
  rw [svol,Measure.restrict_restrict' meas_cell,Measure.prod_restrict]
  exact ((hc.comp c).continuousOn.integrableOn_compact
    (compact_cell.prod compact_drum)).mono_set (prod_mono inter_subset_right subset_rfl)

lemma Survey.sweep (h : Survey S t A) (hp : SpacePer H) (hc : Continuous H)
    (hn : ∀ x, 0 ≤ H x) :
    ∫ x in S, stream H t x ∂svol ≤ A * ∫ x, H x ∂svol := by
  have hint : Integrable (fun z => see (slab ∩ S) (z.1+t•z.2) (H z.1))
      (svol.prod (volume.restrict drum)) :=
    see_int (meas_slab.inter h.meas) ((continuous_fst.add (continuous_snd.const_smul t)).measurable)
      (int_drum (hc.comp continuous_fst))
  unfold stream
  rw [integral_integral_swap (by exact int_stream hc t)]
  simp only [h.cross hp hc]
  rw [← integral_integral_swap (by exact hint), ← integral_const_mul]
  refine integral_mono hint.integral_prod_left (hc.integrable_svol.const_mul _) fun x => ?_
  dsimp only
  rw [see_set (p := fun y => x+t•y) (meas_slab.inter h.meas)
    ((continuous_const.add (continuous_id.const_smul t)).measurable), setIntegral_const]
  exact mul_le_mul_of_nonneg_right (h.vol x) (hn x)

end

omit [UIdx] in
lemma cauchy {R : Set (V 4)} (hR : R ⊆ drum) {g : Fld ℝ} (cg : Continuous g) :
    (∫ v in R, g v)^2 ≤ volume.real R * ∫ v in R, g v ^ 2 := by
  have int {f : Fld ℝ} (hf : Continuous f) : IntegrableOn f R :=
    (hf.continuousOn.integrableOn_compact compact_drum).mono_set hR
  have h : discrim (volume.real R) (2 * ∫ v in R, g v) (∫ v in R, g v ^ 2) ≤ 0 := by
    apply discrim_le_zero
    intro x
    have h : 0 ≤ ∫ v in R, x*x + 2*g v*x + g v^2 :=
      integral_nonneg fun v => show 0 ≤ _ from by rarith [sq_nonneg (x + g v)]
    rw [integral_add,integral_add,setIntegral_const,smul_eq_mul,
      integral_mul_const,integral_const_mul] at h
    · exact h
    · exact int continuous_const
    · exact int ((continuous_const.mul cg).mul continuous_const)
    · exact int (continuous_const.add ((continuous_const.mul cg).mul continuous_const))
    · exact int (cg.pow _)
  unfold discrim at h
  rarith [h]

variable (W : Wavelet E F) {f : Fld E} {M Λ : ℝ}

def Cap := fun M => ∀ v ∈ drum, ‖W.density v‖ ≤ M

omit [UIdx] in
lemma cap : ∃ M : ℝ, 0 ≤ M ∧ Cap W M := by
  obtain ⟨C,hC⟩ := compact_drum.exists_bound_of_continuousOn W.cd.continuous.continuousOn
  exact ⟨max 0 C,le_max_left ..,fun v hv => (hC v hv).trans (le_max_right ..)⟩

lemma Survey.row (h : Survey T (-t) B) (ht : 0 ≤ t) (hf : Quiet f) (hΛ : 0 ≤ Λ)
    (hm : Cap W M) (ho : ∀ y ∈ slab, y ∉ T → f y = 0) {x} (hx : x ∈ slab) :
    height Λ (W.skim t f) x ≤ M * ∫ v in winners T (-t) x, height Λ f (x-t•v) := by
  let G v := W.density v (trim f (x-t•v))
  have win {v} : v ∈ winners T (-t) x ↔ v ∈ drum ∧ x-t•v ∈ slab ∩ T := by
    simp only [winners, mem_inter_iff, mem_ofPred, neg_smul, sub_eq_add_neg]
  have e : W.skim t f x = ∫ v in winners T (-t) x, G v := by
    rw [Wavelet.skim,Wavelet.scale]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero compact_drum.measurableSet
      inter_subset_left ?_
    rintro v ⟨hv,hn⟩
    rcases le_total firstTime ((x-t•v) 0) with hl|hl
    · have hy : x-t•v ∈ slab := ⟨hl,(drum_earlier ht hv x).time.trans hx.2⟩
      rw [hf.trim_ge hl, ho _ hy (fun h => hn (win.mpr ⟨hv,hy,h⟩)),map_zero]
    · rw [trim_le hl,map_zero]
  rw [height,e]
  rw [← Real.norm_of_nonneg (wt_pos Λ (x 0)).le, ← norm_smul,
    ← integral_smul, ← integral_const_mul]
  have cg := (cont_height Λ hf.toFine.cont).comp
    ((continuous_const (y := x)).sub (continuous_id.const_smul t))
  refine norm_integral_le_of_norm_le (((continuous_const.mul cg).continuousOn.integrableOn_compact
    compact_drum).mono_set inter_subset_left) ?_
  refine (ae_restrict_mem (meas_win h.meas ..)).mono fun v hv => ?_
  obtain ⟨hv',hy,_⟩ := win.mp hv
  dsimp only [G]
  rw [norm_smul,Real.norm_of_nonneg (wt_pos ..).le, hf.trim_ge hy.1,
    height, mul_left_comm M]
  exact mul_le_mul (wt_anti hΛ (drum_earlier ht hv' x).time)
    (((W.density v).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hm v hv') (norm_nonneg _)))
    (norm_nonneg _) (wt_pos ..).le

lemma Survey.square (h : Survey T (-t) B) (ht : 0 ≤ t) (hf : Quiet f) (hΛ : 0 ≤ Λ)
    (hm : Cap W M) (ho : ∀ y ∈ slab, y ∉ T → f y = 0) {x} (hx : x ∈ slab) :
    height Λ (W.skim t f) x ^ 2 ≤
      (M^2 * B) * stream (fun y => height Λ f y ^ 2) t x := by
  refine (pow_le_pow_left₀ height_nonneg (h.row W ht hf hΛ hm ho hx) 2).trans ?_
  rw [mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have c : Continuous (fun v => x-t•v) := continuous_const.sub (continuous_id.const_smul t)
  have cg := (cont_height Λ hf.toFine.cont).comp c
  refine (cauchy inter_subset_left cg).trans (mul_le_mul (h.vol x) ?_
    (integral_nonneg fun _ => sq_nonneg _) h.nn)
  rw [stream,see_set meas_slab c.measurable]
  refine setIntegral_mono_set (((cg.pow _).continuousOn.integrableOn_compact compact_drum).mono_set
    inter_subset_left) (.of_forall fun _ => sq_nonneg _) ?_
  refine .of_forall fun v hv => ⟨hv.1,?_⟩
  change x-t•v ∈ slab
  rw [sub_eq_add_neg, ← neg_smul]
  exact hv.2.1

lemma schur (h : Survey S t A) (g : Survey T (-t) B) (ht : 0 ≤ t)
    (hf : Quiet f) (hΛ : 0 ≤ Λ) (hm : Cap W M) (hM : 0 ≤ M)
    (ho : ∀ y ∈ slab, y ∉ T → f y = 0) :
    localMass S Λ (W.skim t f) ≤ M * √(A * B) * mass Λ f := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) mass_nonneg)
  rw [localMass.sq', mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg h.nn g.nn)]
  have c := (cont_height Λ hf.toFine.cont).pow 2
  have cw : Continuous (W.skim t f) :=
    (W.cont_skim hf.toFine).comp (continuous_const.prodMk continuous_id)
  have i : Integrable (stream (fun y => height Λ f y ^ 2) t) (svol.restrict S) :=
    (int_stream c t).integral_prod_left
  refine (integral_mono_ae ((cont_height Λ cw).pow _).integrable_svol.restrict
    (i.const_mul (M^2 * B)) ((ae_restrict_of_ae ae_slab).mono fun _ hx =>
      g.square W ht hf hΛ hm ho hx)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h.sweep (fun x k => congrArg (· ^ 2)
      (spacePer_height Λ hf.toFine x k)) c (fun _ => sq_nonneg _))
    (mul_nonneg (sq_nonneg _) g.nn)).trans ?_
  rw [mass_sq]
  unfold height
  exact le_of_eq (by rarith)

end Hit

/-!
## Loc: Tube localization for wavelets

Part of tube continuation (ADS, `atube`). Proof of `LocAPI`.
Apply the velocity Schur estimate (`Sweep`) and the sheet geometry
(`Hit`) at each scale to obtain a full power of the tube width,
up to the subpower logarithmic loss when integrating over scales.
-/

namespace Hit
open scoped FilterAll Ultra.Grow
open _root_.Set

variable [Setup]

/-! ### The two surveys on the full slab and on tubes -/

section
variable [UIdx]

lemma survey_slab (t : ℝ) : Survey slab t (volume.real drum) where
  meas := meas_slab
  per x k := by simp only [slab,slabTo,mem_ofPred,Pi.add_apply,latTime,add_zero]
  nn := measureReal_nonneg
  vol _ := measureReal_mono inter_subset_left compact_drum.measure_lt_top.ne

lemma Survey.union {S T : Set (V 4)} {t A B : ℝ} (h : Survey S t A) (g : Survey T t B) :
    Survey (S ∪ T) t (A+B) where
  meas := h.meas.union g.meas
  per x k := by rw [mem_union,mem_union,h.per,g.per]
  nn := add_nonneg h.nn g.nn
  vol x := by
    have : winners (S ∪ T) t x = winners S t x ∪ winners T t x := by
      ext
      simp only [winners,mem_union,mem_inter_iff,mem_ofPred,and_or_left]
    rw [this]
    exact (measureReal_union_le ..).trans (add_le_add (h.vol x) (g.vol x))

variable [Load]

lemma Sights.survey {s : Bool} {C a t : ℝ} (h : Sights s C) (hC : 0 ≤ C) (l : Loaded)
    (ha : 0 ≤ a) (ha' : a ≤ r/2) (ht : t ≠ 0) (ht' : |t| ≤ 1) :
    Survey (tube s a) t (C * (a/|t|)^2) where
  meas := (l.open_tube s (ha'.trans (half_le_self Setup.r_pos.le))).measurableSet
  per := addLat_mem_tube
  nn := mul_nonneg hC (sq_nonneg _)
  vol x := by
    rw [winners, inter_comm]
    exact h.drum hC ha ha' ht ht' x

def tracks (d : ℝ) :=
  tube false (2*w^d) ∪ tube true (2*w^d)

def TollRoad (d K : ℝ) :=
  ∀ t : ℝ, t ≠ 0 → |t| ≤ reach → Survey (tracks d) t (K * (w^d/|t|)^2)

end

variable {d : ℝ}

lemma road [Ready] [Pick] (hd : 0 < d) :
    ∃ K, 0 ≤ K ∧ Ev (TollRoad d K) := by
  obtain ⟨C,hC,h₀⟩ := sights false
  obtain ⟨B,hB,h₁⟩ := sights true
  refine ⟨(C+B)*2^2,by positivity,?_⟩
  filter_upwards [loaded,h₀,h₁,wp_lt hd (half_pos (half_pos Setup.r_pos))]
    with _ l h₀ h₁ hw
  intro t ht ht'
  have ha : 0 ≤ 2*w^d := by rarith [wppos d]
  have ha' : 2*w^d ≤ r/2 := by rarith [hw]
  have hm : |t| ≤ 1 := ht'.trans (by norm_num [reach])
  rw [mul_assoc, ← mul_pow, ← mul_div_assoc, add_mul]
  exact (h₀.survey hC l ha ha' ht hm).union (h₁.survey hB l ha ha' ht hm)

/-! ### Scale integration -/

omit [Setup] in
lemma log_bill (g : ℝ → ℝ) (cg : Continuous g) {a p q : ℝ}
    (ha : 0 < a) (ha' : a ≤ reach)
    (hp : ∀ t, 0 ≤ t → g t ≤ p)
    (hq : ∀ t, 0 < t → t ≤ reach → g t ≤ q / t) :
    ∫ t in Icc 0 reach, g t ≤ a*p + q*(Real.log reach - Real.log a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le reach_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable 0 a)
      (cg.intervalIntegrable a reach)]
  apply add_le_add
  · refine (intervalIntegral.integral_mono_on ha.le (cg.intervalIntegrable ..)
      intervalIntegrable_const (g := fun _ => p) (fun t ht => hp t ht.1)).trans ?_
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  · have cq : ContinuousOn (fun t => q/t) (Icc a reach) :=
      continuousOn_const.div continuousOn_id fun _ ht => (ha.trans_le ht.1).ne'
    have iq := cq.intervalIntegrable_of_Icc (μ := volume) ha'
    refine (intervalIntegral.integral_mono_on ha' (cg.intervalIntegrable ..) iq
      (fun t ht => hq t (ha.trans_le ht.1) ht.2)).trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => q * Real.log t) _ iq,
      mul_sub]
    rw [uIcc_of_le ha']
    intro t ht
    rw [div_eq_mul_inv]
    exact (Real.hasDerivAt_log (ha.trans_le ht.1).ne').const_mul q

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (W : Wavelet E F)

section
variable [UIdx] [Load]

def Active (d : ℝ) (S : Set (V 4)) (f : Fld E) :=
  S = tracks d ∨ (S = slab ∧ ∀ y ∈ slab, y ∉ tracks d → f y = 0)

def price (W : Wavelet E F) (M K d : ℝ) :=
  W.fee + M * √(K * volume.real drum) * (Real.log reach - Real.log (w^d))

lemma bill {S : Set (V 4)} {K Λ M : ℝ} {f : Fld E} (hf : Quiet f) (hΛ : 0 ≤ Λ)
    (hm : Cap W M) (hM : 0 ≤ M) (hK : 0 ≤ K) (hw : w^d ≤ reach)
    (h : TollRoad d K) (act : Active d S f) :
    localMass S Λ (W.send f) ≤ price W M K d * (w^d * mass Λ f) := by
  have c := W.cont_skim hf.toFine
  let Vd := volume.real drum
  rw [Wavelet.send,W.run_integral]
  refine (localMass.integral (.of_cp isCompact_Icc) c).trans
    ((log_bill _ (localMass.cont c) (wppos d) hw (fun t ht =>
      (localMass.le_mass (c.comp (continuous_const.prodMk continuous_id))).trans
        (W.mass_skim hΛ ht hf))
      (q := M * √(K * Vd) * mass Λ f * w^d) ?_).trans (by unfold price Vd; exact le_of_eq (by rarith)))
  intro t ht ht'
  have ht'' : |t| ≤ reach := by rwa [abs_of_pos ht]
  have b : localMass S Λ (W.skim t f) ≤
      M * √((K * (w^d/|t|)^2) * Vd) * mass Λ f := by
    rcases act with e | ⟨e,ho⟩
    · subst S
      exact schur W (h t ht.ne' ht'') (survey_slab _) ht.le hf hΛ hm hM
        (fun _ hx hno => (hno hx).elim)
    · subst S
      have h' := h (-t) (neg_ne_zero.mpr ht.ne') (by rwa [abs_neg])
      rw [abs_neg] at h'
      rw [mul_comm _ Vd]
      exact schur W (survey_slab _) h' ht.le hf hΛ hm hM ho
  refine b.trans ?_
  rw [abs_of_pos ht,mul_right_comm _ _ Vd,
    Real.sqrt_mul (mul_nonneg hK measureReal_nonneg),
    Real.sqrt_sq (div_nonneg (wppos d).le ht.le)]
  simp only [div_eq_mul_inv]
  exact le_of_eq (by rarith)

end

lemma price_bound (M K d : ℝ) : price W M K d ≲[loss] 1 := by
  have hw : Real.log w ≲[loss] 1 := by
    simpa only [Real.log_inv,neg_neg] using! inv_huge.log_subpow.neg
  unfold price
  have e [UIdx] : Real.log (w^d) = d * Real.log w := Real.log_rpow wpos d
  simp only [e]
  vgrow [hw]

lemma charge [Ready] [Pick] {Λ : Hy ℝ} {f : HF E} {S : Zone}
    (hd : 0 < d) (hΛ : Ev (0 ≤ Λ)) (hf : Ev (Quiet f))
    (h : Ev (Active d S f)) :
    localMass S Λ (W.send f) ≲[loss] w^d * mass Λ f := by
  obtain ⟨M,hM,hm⟩ := cap W
  obtain ⟨K,hK,hk⟩ := road hd
  refine Budget.Bound.trans (.of_le (.of_forall localMass.nonneg)
    (filter_all _ => bill W ¡hf ¡hΛ hm hM hK (¡(wp_lt hd reach_pos)).le ¡hk ¡h)) ?_
  vgrow [price_bound W M K d]

/-! ### Splitting at the tube -/

section
variable [UIdx] [Load]

lemma divide (h : Loaded) (hw : w^d < r/2) {f : Fld E} (hf : Quiet f) (Λ : ℝ) :
    ∃ g : Fld E, Quiet g ∧ Active d slab g ∧ mass Λ g ≤ mass Λ f ∧
      mass Λ (f-g) ≤ localMass (awayZone d) Λ f := by
  let cut s := viaRay s (rayCut (w^d) (2*w^d))
  have h₀ := (wppos d).le
  have h₁ : w^d < 2*w^d := by rarith [wppos d]
  have h₂ : 2*w^d < r := by rarith [hw]
  have bound s x : cut s x ∈ Icc (0:ℝ) 1 := by
    unfold cut viaRay
    split
    · exact RayPull.rayCut_bounds ..
    · exact ⟨le_rfl,zero_le_one⟩
  let a x := (1-cut false x)*(1-cut true x)
  have nn s x : 0 ≤ 1-cut s x := sub_nonneg.mpr (bound s x).2
  have bnd x : a x ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (nn _ _) (nn _ _),
    (mul_le_of_le_one_left (nn _ _) (sub_le_self _ (bound ..).1)).trans (sub_le_self _ (bound ..).1)⟩
  have fa : Fine a :=
    ((Fine.const _).sub (h.rayCut_fine false h₀ h₁ h₂)).bilin (ContinuousLinearMap.mul ℝ ℝ)
      ((Fine.const _).sub (h.rayCut_fine true h₀ h₁ h₂))
  let u x := a x • f x
  have hu : Quiet u := Quiet.bilin (ContinuousLinearMap.lsmul ℝ ℝ) fa hf
  refine ⟨f-u, hf.sub hu, .inr ⟨rfl,?_⟩, ?_, ?_⟩
  · intro x _ hx
    have hf' : cut false x = 0 := via_rayCut_off h₀ h₁ (fun hm => hx (.inl hm))
    have ht : cut true x = 0 := via_rayCut_off h₀ h₁ (fun hm => hx (.inr hm))
    simp [u,a,hf',ht]
  · refine localMass.mono (hf.sub hu).toFine.cont hf.toFine.cont fun x _ => ?_
    have b := (bnd x).2
    rw [show (f-u) x = (1-a x) • f x by rw [sub_smul,one_smul]; rfl,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr b)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (bnd x).1)
  · rw [sub_sub_cancel]
    have off x (hx : x ∈ slab) (hn : x ∉ awayZone d) : u x = 0 := by
      obtain ⟨s,hs⟩ := not_forall.mp (show ¬ Away d x from fun ha => hn ⟨hx,ha⟩)
      have e : cut s x = 1 := h.rayCut_inner h₀ h₁ h₂ (subset_closure (not_not.mp hs))
      cases s <;> simp [u,a,e]
    have eq : mass Λ u = localMass (awayZone d) Λ u := by
      unfold mass localMass
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero meas_slab
        (show awayZone d ⊆ slab from fun _ hx => hx.1)]
      intro x hx; simp [off x hx.1 hx.2]
    rw [eq]
    refine localMass.mono hu.toFine.cont hf.toFine.cont fun x _ => ?_
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (bnd x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (bnd x).2

end

variable [CompleteSpace F] [Ready] [Pick] {Λ : Hy ℝ} {f : HF E}

lemma input (hd : 0 < d) (hΛ : Ev (0 ≤ Λ)) (hf : Ev (Quiet f)) :
    mass Λ (W.send f) ≲[loss] w^d * mass Λ f + localMass (awayZone d) Λ f := by
  obtain ⟨g,h⟩ := ev_exists.mp (filter_all _ =>
    divide ¡loaded (¡(wp_lt hd (half_pos Setup.r_pos))) ¡hf Λ)
  have hg := (ev_and.mp h).1
  have hu : Ev (Quiet (f-g)) := filter_all _ => (¡hf).sub ¡hg
  have add : Ev (mass Λ (W.send f) ≤ mass Λ (W.send g) + mass Λ (W.send (f-g))) := by
    filter_upwards [hg,hu] with _ hg hu
    have b := localMass.add (s := slab) (Λ := Λ) (W.fine_send hg.toFine).cont
      (W.fine_send hu.toFine).cont
    rwa [← W.send_add hg.toFine hu.toFine,add_sub_cancel] at b
  refine Budget.Bound.trans (.of_le (.of_forall mass_nonneg) add) (.add ?_ ?_)
  · exact (charge W hd hΛ hg (h.mono fun hi => hi.2.1)).trans
      (.of_le (.of_forall (mul_nonneg (wppos d).le mass_nonneg))
        (h.mono fun hi => le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_left hi.2.2.1 (wppos d).le) localMass.nonneg))
  · exact (loss.of_bound (W.bound_send' hΛ hu)).trans
      (.of_le (.of_forall mass_nonneg) (h.mono fun hi =>
        hi.2.2.2.trans (le_add_of_nonneg_left (mul_nonneg (wppos d).le mass_nonneg))))

lemma output (hd : 0 < d) (hΛ : Ev (0 ≤ Λ)) (hf : Ev (Quiet f)) (s : Bool) :
    localMass (tube s (w^d)) Λ (W.send f) ≲[loss] w^d * mass Λ f := by
  refine Budget.Bound.trans (.of_le (.of_forall localMass.nonneg) ?_)
    (charge W hd hΛ hf (.of_forall (.inl rfl)))
  filter_upwards [hf] with _ hf
  refine localMass.shrink (W.fine_send hf.toFine).cont
    ((tube_mono (show w^d ≤ 2*w^d by rarith [wppos d])).trans ?_)
  cases s
  · exact subset_union_left
  · exact subset_union_right

end Hit

theorem locProvider : LocAPI where
  vol := Hit.vol
  input W := Hit.input W
  output W := Hit.output W

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.rayPullProvider
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.locProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
