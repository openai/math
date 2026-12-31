module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.FittingPress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# The slid sheet and the final strip estimates

This file finishes extracting the seed estimates from the album prices.
The sharp costs are conormal to the slid sheet, using one Newton step
to place that sheet (`run`). The coarse costs can use the straight sheet.

Here and in comments, “sheet” for the slid sheet should not be taken
to mean an *exact* optical level. What matters is the accuracy (including
in derivatives) on our width scale. See Loom, Strip API files Ribbon
and Port.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

namespace ADS.Action.Strip.Fitting
open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction

open Set Filter
open Ultra Years WGeo Canvas CEFE Align Launch Ruler Soft.Geo
open scoped Real Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped Launch.Price
sb_fix_matrix

open Boarding (draft voyage)

attribute [local instance] makeSeed

/-! ## Jet remainder used for the Newton correction -/

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {b : Budget} {x : Hy E} {A : Hy ℝ} {g h : Hy (E → F)} {f : Hy (F → G)}

private lemma doubled {x y z : E} {p : E × E}
    (hp : p ∈ segment ℝ (x, y) (y, y)) (hz : z ∈ segment ℝ p.1 p.2) :
    z ∈ segment ℝ x y := by
  have hs : Convex ℝ (segment ℝ x y) := convex_segment ..
  obtain ⟨h₁, h₂⟩ := (hs.prod hs).segment_subset
    ⟨left_mem_segment .., right_mem_segment ..⟩
    ⟨right_mem_segment .., right_mem_segment ..⟩ hp
  exact hs.segment_subset h₁ h₂ hz

lemma turn_remainder [CompleteSpace G]
    (hg : AllJetAt b 1 g x) (hh : AllJetAt b 1 h x) (hd : AllJetAt b A (g - h) x)
    (hs : Ev (ContDiff ℝ ∞ f))
    (hf : ∀ z : Hy F, Ev (z ∈ segment ℝ (g x) (h x)) → AllJetAt b 1 f z) :
    AllJetAt b (A ^ 2) (fun y => f (g y) - f (h y) - fderiv ℝ f (h y) (g y - h y)) x := by
  have hp : AllJetAt b A (fun y => (g y, h y) - (h y, h y)) x :=
    (hd.prodMk (F := F) (G := F) .zero).fitAll fun _ => Prod.ext rfl (sub_self _)
  have hc : AllJetAt b (1*A) (fun y => chord f (g y, h y) - chord f (h y, h y)) x :=
    hp.comp_sub (hg.prodMk hh) (hh.prodMk hh) fun p hp =>
      AllJetAt.chord (x := p.1) (y := p.2) fun _ hz =>
        hf _ ((hp.and hz).mono fun h => doubled h.1 h.2)
  refine ((hc.clm_apply hd).mono (by aprice [])).congr ?_
  refine hs.mono fun h => .of_forall fun _ => ?_
  beta_reduce
  rw [chord_diag, sub_apply, Pi.sub_apply, chord_apply_sub]
  exact fun _ _ => h.contDiffAt.of_le (by decide)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.fitCont (h : AllJetAt b A g x) : Ev (ContinuousAt g x) :=
  (h 0).cd.mono fun h => h.continuousAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.fitScale {s : Hy (E → ℝ)}
    (hs : AllJetAt b A s x) (hg : AllJetAt b 1 g x) :
    AllJetAt b A (fun y => s y • g y) x :=
  (hs.smul hg).mono (by aprice [])

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.fitMod {s : Hy (E → ℝ)}
    (hs : AllJetAt b 1 s x) (hg : AllJetAt b A g x) :
    AllJetAt b A (fun y => s y • g y) x :=
  (hs.smul hg).mono (by aprice [])

end

/-! ## Wheel conventions -/

section

lemma clip_cd : ContDiff ℝ ∞ clip :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma hem_cd : ContDiff ℝ ∞ hem :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma hem_one : hem 1 = 1 := by
  rw [hem, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), one_mul]

lemma pin_mul {s : ℝ} (hs : 1/2 ≤ s) : pin1 s * s = 1 := by
  rw [pin1, Real.smoothTransition.one_of_one_le (by linarith only [hs]),
    div_mul_cancel₀ _ (by linarith only [hs])]

def crown := {θ : V 3 | rad θ ∈ Icc (1/2) 2}

lemma hem_zero {θ : V 3} (h : θ ∉ crown) : hem (rad θ) = 0 := by
  rcases not_and_or.mp h with h|h
  · rw [hem, Real.smoothTransition.zero_of_nonpos (by linarith only [not_le.mp h]), zero_mul]
  · rw [hem, Real.smoothTransition.zero_of_nonpos (x := 8-4*rad θ)
      (by linarith only [not_le.mp h]), mul_zero]

lemma crown_compact : IsCompact crown :=
  (isCompact_rad_le 2).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    (fun _ h => h.2)

lemma crown_ne {θ : V 3} (h : θ ∈ crown) : θ ≠ 0 :=
  rad_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans_le h.1)

lemma crown_unit {θ : V 3} (h : rad θ = 1) : θ ∈ crown := by
  change rad θ ∈ Icc (1/2) 2
  rw [h]
  constructor <;> norm_num

lemma unify_unit {θ : V 3} (h : rad θ = 1) : unify θ = θ := by
  rw [unify, h, inv_one, one_smul]

lemma unify_cd {θ : V 3} (h : θ ∈ crown) : ContDiffAt ℝ ∞ unify θ :=
  contDiffAt_dir (crown_ne h)

lemma spoke_rad {θ : V 3} (h : rad θ = 1) {χ : ℝ} (hp : 0 ≤ χ) (t : ℝ) :
    ρ (spoke t θ χ) = χ := by
  rw [ρ, spoke, space_vecT, rad_smul, abs_of_nonneg hp, h, mul_one]

lemma spoke_polar (t : ℝ) (θ : V 3) (χ : ℝ) :
    polar t θ χ = ESU.exp (spoke t θ χ) := by
  rw [polar, ESU.exp, spoke, space_vecT, vecT_zero]

lemma spoke_diff (t : ℝ) (θ : V 3) (a b : ℝ) :
    spoke t θ a - spoke t θ b = (a - b) • vecT 0 θ := by
  funext i
  cases i using Fin.cases <;> simp [spoke, vecT_succ, sub_mul]

variable [Request] [Design] [Moment]

abbrev season := Icc (time (-64)) (time 7)
abbrev collar := Icc (0.7*r0) (1.3*r0)

lemma span_season : span ⊆ season :=
  Icc_subset_Icc (time_mono.monotone (by norm_num)) (time_mono.monotone (by norm_num))

lemma season_fabric : season ⊆ fabric :=
  Icc_subset_Icc (time_mono.monotone (by norm_num)) (time_mono.monotone (by norm_num))

lemma clip_zero {t : ℝ} (h : t ∉ season) : clip (now t) = 0 := by
  rcases not_and_or.mp h with h|h
  · have := (now_mono (le_of_not_ge h)).trans_eq (now_time _)
    rw [clip,
      Real.smoothTransition.zero_of_nonpos (by linarith only [this]), zero_mul]
  · have := (now_time _).symm.trans_le (now_mono (le_of_not_ge h))
    have : 14 - 2*now t ≤ 0 := by linarith only [this]
    rw [clip, Real.smoothTransition.zero_of_nonpos this, mul_zero]

lemma clip_one {t : ℝ} (ht : t ∈ span) : ∀ᶠ s in 𝓝 t, clip (now s) = 1 := by
  have hl := (now_time _).symm.trans_le (now_mono ht.1)
  have hu := (now_mono ht.2).trans_eq (now_time _)
  refine ((now_cd.continuous.continuousAt (x := t)).eventually (Icc_mem_nhds
    (show -11 < now t by linarith only [hl]) (show now t < 6.5 by linarith only [hu]))).mono ?_
  intro s hs
  rw [clip, Real.smoothTransition.one_of_one_le (by linarith only [hs.1]),
    Real.smoothTransition.one_of_one_le (by linarith only [hs.2]), one_mul]

lemma run_zero (a : V 4 → ℝ) {x} (hx : x ∉ season ×ˢ crown) :
    Function.uncurry (run a) =ᶠ[𝓝 x] 0 := by
  refine ((isClosed_Icc.prod crown_compact.isClosed).isOpen_compl.eventually_mem hx).mono ?_
  rintro ⟨t, θ⟩ h
  rcases not_and_or.mp h with h|h
  · simp [run, clip_zero h]
  · simp [run, hem_zero h]

lemma run_cd {a : V 4 → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (Function.uncurry (run a)) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : y ∈ season ×ˢ crown
  · have hd := (unify_cd hy.2).comp y contDiffAt_snd
    have hx : ContDiffAt ℝ ∞ (fun p => spoke p.1 (unify p.2) (ray p.1)) y :=
      joinT.contDiff.contDiffAt.comp _ (contDiffAt_fst.prodMk
        ((contDiffAt_fst.sub contDiffAt_const).smul hd))
    have hs := ((((ha.fderiv_right (m := ∞) (by decide)).contDiffAt.comp y hx).clm_apply
      (joinT.contDiff.contDiffAt.comp _ ((contDiffAt_const (c := 0)).prodMk hd)))).neg
    exact ((((clip_cd.comp now_cd).contDiffAt.comp _ contDiffAt_fst).mul
      (hem_cd.contDiffAt.comp _ ((contDiffAt_rad (crown_ne hy.2)).comp _ contDiffAt_snd)))).mul
      (((pin1_cd.contDiffAt.comp y hs).mul (ha.contDiffAt.comp _ hx)).neg)
  · exact contDiffAt_const.congr_of_eventuallyEq (run_zero a hy)

lemma collar_hi {χ : ℝ} (h : χ ∈ collar) : r0/4 < χ := by
  linarith only [r0_pos, h.1]

lemma hi_pos {χ : ℝ} (h : r0/4 < χ) : 0 < χ := by
  linarith only [r0_pos, h]

lemma spoke_optic {θ : V 3} (h : rad θ = 1) {χ : ℝ} (hp : r0/4 < χ) (t : ℝ) :
    optic (spoke t θ χ) = t - χ := by
  have he := spoke_rad h (hi_pos hp).le t
  rw [optic, soft_eq (hp.le.trans_eq he.symm), he, spoke, vecT_zero]

lemma optic_u {x : V 4} (hx : r0/4 < ρ x) : optic =ᶠ[𝓝 x] Launch.u :=
  (continuous_ρ.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ h =>
    congrArg (_ - ·) (soft_eq h.le)

lemma spoke_dir {θ : V 3} (h : rad θ = 1) {χ : ℝ} (hp : r0/4 < χ) (t : ℝ) (v : V 3) :
    fderiv ℝ optic (spoke t θ χ) (vecT 0 v) = -(θ ⬝ᵥ v) := by
  have hr := spoke_rad h (hi_pos hp).le t
  rw [(optic_u (hp.trans_eq hr.symm)).fderiv_eq]
  let x := spoke t θ χ
  have hn : side x ≠ 0 := rad_pos_iff.mp ((hi_pos hp).trans_eq hr.symm)
  have hd := (eye.hasFDerivAt (x := x)).sub
    (((contDiffAt_rad hn (k := 1)).differentiableAt (by decide)).hasFDerivAt.comp _
      side.hasFDerivAt)
  change HasFDerivAt Launch.u _ _ at hd
  rw [hd.fderiv]
  change 0 - fderiv ℝ rad (side x) (space (vecT 0 v)) = _
  rw [fderiv_rad hn, show side x = χ • θ from space_vecT t _, space_vecT, zero_sub,
    dir_smul (hi_pos hp), show dir θ = θ from unify_unit h]

lemma spoke_launch {θ : V 3} (h : rad θ = 1) {t : ℝ} (hp : 0 ≤ ray t) :
    spoke t θ (ray t) = offset + tx (rad (ray t • θ)) (ray t • θ) := by
  rw [rad_smul, h, abs_of_nonneg hp, mul_one, spoke, offset]
  funext i
  cases i using Fin.cases <;> simp [ray, edgeTime, vecT_succ]

end

lemma segment_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : Hy E} {b : Budget}
    (hx : ‖x‖ ≲[b] 1) (hy : ‖y‖ ≲[b] 1) (hz : Ev (z ∈ segment ℝ x y)) : ‖z‖ ≲[b] 1 := by
  have : Ev (‖z‖ ≤ max ‖x‖ ‖y‖) := by
    simp only [← mem_closedBall_zero_iff]
    exact hz.mono fun h => (convex_closedBall ..).segment_subset
      (mem_closedBall_zero_iff.mpr (le_max_left ..))
      (mem_closedBall_zero_iff.mpr (le_max_right ..)) h
  aprice [this, hx, hy]

section
variable [Request] [Design] [Scene] [Sparse]

lemma edge_time_fee : Ev (0 < edgeTime ∧ edgeTime < r2) := by
  have : Years.alpha ≤ 1/2 := by unfold alpha; price []
  unfold edgeTime Years.N; price [this]

lemma season_fee {t : Hy ℝ} (ht : Ev (t ∈ season)) : ‖t‖ ≲[strap] 1 := by
  have : Ev (0 < t ∧ t ≤ 1) := (ht.and fabTime).mono fun z =>
    ⟨z.2.1.trans_le (season_fabric z.1).1, (season_fabric z.1).2.trans z.2.2.le⟩
  aprice [this]

lemma safe_ray {t s : Hy ℝ} (ht : Ev (t ∈ season)) (hs : s ≲[rope] m) :
    Ev (ray t - s ∈ collar) := by
  have h : Ev (|s| ≤ r2 ∧ 1000*r2 ≤ r0) := by price [hs, mFine]
  filter_upwards [ht, h, edge_time_fee] with i ht h he
  change _ - _ ∈ Icc _ _
  unfold ray
  unfold season time at ht
  constructor
  · linarith only [h.2, (abs_le.mp h.1).2, ht.1, he.2, r2_pos]
  · linarith only [h.2, (abs_le.mp h.1).1, ht.2, he.1, r2_pos]

lemma collar_fee {χ : Hy ℝ} (h : Ev (χ ∈ collar)) : χ ≲[strap] 1 := by
  price [h.left, h.right]

/-- Cost of the pale coordinate drift. -/
def frost [UIdx] := M ^ (0.35:ℝ)

attribute [local price_def] frost

lemma frost_small : frost ≺[strap] 1 := by price [MSmall]

lemma drift_optic {x : Hy (V 4)} {g h : Hy (V 4 → V 4)} {A : Hy ℝ} {b : Budget}
    (hg : AllJetAt coin 1 g x) (hh : AllJetAt coin 1 h x)
    (hb : coin ≤ b) (hd : AllJetAt b A (g - h) x) :
    AllJetAt b A (optic ∘ g - optic ∘ h) x :=
  (hd.comp_sub (hg.mono_budget hb) (hh.mono_budget hb) (h := optic) fun _ hz =>
    (opticJet (segment_bound hg.val hh.val hz)).mono_budget hb).mono (by aprice [])

end

attribute [local price_def] frost

/-! ## Ring geometry -/

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [RM.Primitive] [Boarding]

-- Fixed working assumptions in these internal lemmas.

set_option linter.unusedSectionVars false
variable [StageOK] [Sparse] [Match] [Voyage]
variable [Arenas] [StandsAPI]
variable {q : Hy Control} {t : Hy ℝ} {θ : Hy (V 3)} {χ : Hy ℝ}

section
variable [UIdx]

/-- Pale point map. -/
def tous (q : Control) := read (voyage q).pale

/-- Optical parameter made from the pale point map. -/
def aza (q : Control) := (voyage q).opt

lemma aza_cd {q : Control} (h : Marked q) : ContDiff ℝ ∞ (aza q) :=
  cd_optic.comp (contDiff_iff_contDiffAt.mpr fun _ => cd_read (h.pale _))

end

namespace View
variable {x : Hy (V 4)} (h : View q x)
include h

lemma path {y z : Hy (V 4)} (hy : View q y) (hz : Ev (z ∈ segment ℝ x y)) : View q z :=
  ⟨h.play, ((h.mem.and hy.mem).and hz).mono fun z =>
    (convexPlate (convex_Icc ..)).segment_subset z.1.1 z.1.2 z.2⟩

lemma basis : AllJetAt coin 1 id x := .id (dishBound h.here)

lemma ghost : AllJetAt coin frost (tous q - id) x :=
  h.smooth_quote.2.2

lemma tous_fee : AllJetAt coin 1 (tous q) x :=
  h.basis.fitAfter (h.ghost.mono (by price []))

lemma motion : AllJetAt rope m (tous q - stand.map) x := by
  refine (Boarding.sew.price h.play.mem h.mem).2.2.1.congr ?_
  filter_upwards [Boarding.admits.stand, h.play.mem, h.fab] with i hs hq hx
  exact .sub (.refl ..) (hs _ hq _ hx).symm

lemma stand_drift : AllJetAt coin frost (stand.map - id) x :=
  (h.motion.fitSwap.fitCash (by price [MPay, mSmall])).fitLink h.ghost

lemma stand_fee : AllJetAt coin 1 stand.map x :=
  h.basis.fitAfter (h.stand_drift.mono (by price []))

lemma drift : AllJetAt coin frost (aza q - optic) x :=
  drift_optic h.tous_fee h.basis le_rfl h.ghost

lemma aza_close : AllJetAt rope m (aza q - optic ∘ stand.map) x :=
  drift_optic h.tous_fee h.stand_fee coinRope.le h.motion

lemma aza_fee : AllJetAt coin 1 (aza q) x :=
  h.tous_fee.comp_left (opticJet h.tous_fee.val)

/-- Gradient comparison, also used tangentially. -/
lemma slope_fee {v : Hy (V 3)} (hv : ‖v‖ ≲[coin] 1) :
    slope (aza q) v x - slope optic v x ≲[coin] frost := by
  have j : AllJetAt coin 1 (fun _ => vecT 0 v) x :=
    ((AllJetAt.zero (F := ℝ)).prodMk (.const hv)).map joinT
  have hr := (h.drift.fderiv.clm_apply j).val
  have he : Ev (slope (aza q) v x - slope optic v x =
      -(fderiv ℝ (aza q - optic) x (vecT 0 v))) := by
    filter_upwards [h.play.marked] with i hm
    rw [fderiv_sub ((aza_cd hm).differentiable (by decide) _)
      (cd_optic.differentiable (by decide) _), sub_apply, slope, slope, neg_sub']
  aprice [hr, he]

end View

structure Hub (q : Hy Control) (t : Hy ℝ) (θ : Hy (V 3)) : Prop where
  play : Playing q
  time : Ev (t ∈ season)
  unit : Ev (rad θ = 1)

structure Stud (q : Hy Control) (t : Hy ℝ) (θ : Hy (V 3)) (χ : Hy ℝ) : Prop
    extends Hub q t θ where
  radius : Ev (χ ∈ collar)

lemma Hub.ray_stud (h : Hub q t θ) : Stud q t θ (ray t) :=
  ⟨h, by simpa only [sub_zero] using safe_ray h.time (s := 0) (by aprice [])⟩

lemma Hub.θ_fee (h : Hub q t θ) {b : Budget} : ‖θ‖ ≲[b] 1 := by
  aprice [h.unit, show Ev (‖θ‖ ≤ rad θ) from .of_forall (norm_le_rad _)]

namespace Stud
variable (h : Stud q t θ χ)
include h

lemma high : Ev (r0/4 < χ) := h.radius.mono fun h => collar_hi h

lemma pos : Ev (0 < χ) := h.high.mono fun h => hi_pos h

lemma dist : Ev (ρ (spoke t θ χ) = χ) :=
  (h.unit.and h.pos).mono fun z => spoke_rad z.1 z.2.le t

lemma view : View q (spoke t θ χ) := by
  have hb : Ev (χ ≤ π/2) := by price [h.radius.right, Real.pi_pos]
  refine ⟨h.play, ((h.time.and h.dist).and hb).mono fun z => ⟨z.1.1, ?_⟩⟩
  exact z.1.2.trans_le z.2

lemma slope_close {v : Hy (V 3)} (hv : ‖v‖ ≲[coin] 1) :
    slope (aza q) v (spoke t θ χ) - θ ⬝ᵥ v ≲[coin] frost :=
  .trans (.of_ev_eq ((h.unit.and h.high).mono fun z => by
    rw [slope, slope, spoke_dir z.1 z.2, neg_neg])) (h.view.slope_fee hv)

lemma slanted : Ev (slope (aza q) θ (spoke t θ χ) ∈ Ioo (1/2) 2) := by
  have he : Ev (θ ⬝ᵥ θ = 1) := h.unit.mono fun e => by rw [←rad_sq, e, one_pow]
  have hp : Ev (|slope (aza q) θ (spoke t θ χ) - θ ⬝ᵥ θ| < 1/2) := by
    price [h.slope_close h.toHub.θ_fee, frost_small, coinStrap]
  filter_upwards [hp, he] with i hp he
  obtain ⟨hl, hu⟩ := abs_lt.mp hp
  exact ⟨by linarith only [hl, he], by linarith only [hu, he]⟩

lemma far {y : Hy (V 4)} (hy : ‖y - spoke t θ χ‖ ≲[coin] frost) :
    Ev (r0/4 < ρ y) := by
  have hd : Ev (|ρ y - ρ (spoke t θ χ)| ≤ 2*‖y - spoke t θ χ‖) :=
    .of_forall (ρ_sub ..)
  have hp : Ev (2*‖y - spoke t θ χ‖ < r0/4) := by
    price [hy, r0Pay, frost_small, coinStrap]
  filter_upwards [hd, hp, h.dist, h.radius] with i hd hp he hr
  rw [he] at hd
  linarith only [(abs_lt.mp (hd.trans_lt hp)).1, hr.1, r0_pos]

lemma stand_germ :
    Ev (optic ∘ stand.map =ᶠ[𝓝 (spoke t θ χ)] Launch.u ∘ stand.map) :=
  ((h.far h.view.stand_drift.val).and h.view.stand_fee.fitCont).mono
    fun z => (optic_u z.1).comp_tendsto z.2

end Stud

/-! ## Moving along the rim

We test in smooth parameters, keeping the direction field *unit*.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Fan (q : Hy Control) (x : Hy E) (T : Hy (E → ℝ)) (D : Hy (E → V 3)) : Prop where
  hub : Hub q (T x) (D x)
  clock : AllJetAt strap 1 T x
  rotor : AllJetAt strap 1 D x
  unit : Ev (∀ᶠ y in 𝓝 x, rad (D y) = 1)

section
variable [UIdx]

def track (T : E → ℝ) (D : E → V 3) (R : E → ℝ) (y : E) :=
  spoke (T y) (D y) (R y)

def applyTD {G} (T : E → ℝ) (D : E → V 3) (s : ℝ → V 3 → G) (y : E) :=
  s (T y) (D y)

def post (q : Control) (t : ℝ) (θ : V 3) :=
  slope (aza q) θ (spoke t θ (ray t))

def correction (q : Control) (t : ℝ) (θ : V 3) :=
  -(pin1 (post q t θ) * aza q (spoke t θ (ray t)))

lemma corrected {q : Control} {t : ℝ} {θ : V 3} (hu : rad θ = 1)
    (hc : clip (now t) = 1) (hp : 1/2 ≤ post q t θ) :
    let g := spoke t θ (ray t)
    aza q g + fderiv ℝ (aza q) g (spoke t θ (rim (slide q) t θ) - g) = 0 := by
  intro g
  have hs : slide q t θ = correction q t θ := by
    change run _ t θ = _
    simp only [run, unify_unit hu, hc, hu, hem_one, one_mul]
    rfl
  have hr : rim (slide q) t θ - ray t = pin1 (post q t θ) * aza q g := by
    rw [rim, hs, correction, sub_neg_eq_add]
    exact add_sub_cancel_left ..
  have hd : fderiv ℝ (aza q) g (vecT 0 θ) = -post q t θ := (neg_neg _).symm
  rw [spoke_diff, map_smul, hd, smul_eq_mul, hr]
  linear_combination -aza q g * pin_mul hp

end

variable {x : Hy E} {T : Hy (E → ℝ)} {D : Hy (E → V 3)}

namespace Fan
variable (h : Fan q x T D)
include h

lemma ray_fee : AllJetAt strap 1 (ray ∘ T) x :=
  h.clock.sub (.const (by price [edge_time_fee]))

lemma vector : AllJetAt strap 1 (fun y => vecT 0 (D y)) x :=
  ((AllJetAt.zero (F := ℝ)).prodMk h.rotor).map joinT

lemma along {R : Hy (E → ℝ)} (hR : AllJetAt strap 1 R x) :
    AllJetAt strap 1 (track T D R) x :=
  (h.clock.prodMk (hR.fitScale h.rotor)).map joinT

lemma crossing {R S : Hy (E → ℝ)} {b : Budget} {A : Hy ℝ}
    (hb : strap ≤ b) (hd : AllJetAt b A (R - S) x) :
    AllJetAt b A (track T D R - track T D S) x :=
  (hd.fitScale (h.vector.mono_budget hb)).fitAll fun _ => spoke_diff ..

lemma post_fee : AllJetAt strap 1 (applyTD T D (post q)) x :=
  ((((h.along h.ray_fee).comp_left
    (h.hub.ray_stud.view.aza_fee.fderiv.mono_budget coinStrap.le)).clm_apply
      h.vector).neg).mono (by aprice [])

lemma straight_stand :
    AllJetAt rope m ((optic ∘ stand.map) ∘ track T D (ray ∘ T)) x := by
  have he := h.hub.ray_stud
  have hr : Ev (r0/100 ≤ rad (ray (T x) • D x) ∧ rad (ray (T x) • D x) ≤ 100*r0) := by
    filter_upwards [h.hub.unit, he.pos, he.radius] with i hu hp hr
    rw [rad_smul, hu, mul_one, abs_of_pos hp]
    exact ⟨by linarith only [hr.1, r0_pos], by linarith only [hr.2, r0_pos]⟩
  refine (((h.ray_fee.fitScale h.rotor).mono_budget strapRope.le).comp_left
    (StandsAPI.offset_cost hr)).congr ?_
  filter_upwards [h.unit, he.pos, h.ray_fee.fitCont, (h.along h.ray_fee).fitCont, he.stand_germ]
    with i hu hp hc hc' hg
  filter_upwards [hu, hc.eventually (lt_mem_nhds hp), hc'.eventually hg] with y hu hp hg
  exact hg.trans (congrArg (Launch.u ∘ stand.map) (spoke_launch hu hp.le))

lemma straight :
    AllJetAt rope m (aza q ∘ track T D (ray ∘ T)) x :=
  h.straight_stand.fitAfter
    (((h.along h.ray_fee).mono_budget strapRope.le).comp_left h.hub.ray_stud.view.aza_close)

lemma correct : AllJetAt rope m (applyTD T D (correction q)) x :=
  (((h.post_fee.comp_left (.of_compact isCompact_Icc (fun _ _ => pin1_cd.contDiffAt)
    (h.hub.ray_stud.slanted.mono fun h => Ioo_subset_Icc_self h))).mono_budget
      strapRope.le).fitMod h.straight).neg

end Fan

lemma make_fan (hq : Playing q) (hc : Ev (T x ∈ season)) (hu : Ev (D x ∈ crown))
    (ht : AllJetAt strap 1 T x) (hd : AllJetAt strap 1 D x) : Fan q x T (unify ∘ D) :=
  ⟨⟨hq, hc, hu.mono fun h => rad_dir (crown_ne h)⟩, ht,
    hd.comp_left (.of_compact crown_compact (fun _ => unify_cd) hu),
    (hu.and hd.fitCont).mono fun z => (z.2.eventually (eventually_ne_nhds
      (crown_ne z.1))).mono fun _ => rad_dir⟩

lemma Playing.slip (hq : Playing q) (t : Hy ℝ) (θ : Hy (V 3)) :
    AllJetAt rope m (Function.uncurry (slide q)) (t, θ) := by
  by_cases h : Ev ((t, θ) ∈ season ×ˢ crown)
  · have hc : Ev (t ∈ season) := h.left
    have hu : Ev (θ ∈ crown) := h.right
    have hi : AllJetAt strap 1 id (t, θ) := .id (by
      simp only [Prod.norm_def]
      have : Ev (‖θ‖ ≤ 2) := hu.mono fun h => (norm_le_rad _).trans h.2
      aprice [season_fee hc, this])
    have hn : AllJetAt strap 1 (now ∘ Prod.fst) (t, θ) :=
      (((AllJetAt.const (c := r2⁻¹) (by price [r2Pay])).fitScale
        (hi.fst.sub (.const (c := r0) (by price [])))).fitAll fun _ => div_eq_inv_mul ..)
    have hcl := hn.comp_left (.of_compact isCompact_Icc (fun _ _ => clip_cd.contDiffAt)
      (hc.mono fun h => now_fabric (season_fabric h)))
    have hh := hi.snd.comp_left (g := hem ∘ rad) (.of_compact crown_compact
      (fun _ h => hem_cd.contDiffAt.comp _ (contDiffAt_rad (crown_ne h))) hu)
    have hf := make_fan hq (T := Prod.fst) (D := Prod.snd) (x := (t, θ)) hc hu hi.fst hi.snd
    exact ((hcl.fitScale hh).mono_budget strapRope.le).fitMod hf.correct
  · exact AllJetAt.zero.congr ((ev_not.mpr h).mono fun h => run_zero _ h)

lemma Hub.slide_fee (h : Hub q t θ) : slide q t θ ≲[rope] m := by
  have hv : ‖slide q t θ‖ ≲[rope] m := (h.play.slip t θ).val
  aprice [hv]

lemma Hub.true_stud (h : Hub q t θ) : Stud q t θ (rim (slide q) t θ) :=
  ⟨h, safe_ray h.time h.slide_fee⟩

namespace Fan
variable (h : Fan q x T D)
include h

lemma slide_cost : AllJetAt rope m (applyTD T D (slide q)) x :=
  ((h.clock.prodMk h.rotor).mono_budget strapRope.le).comp_left (h.hub.play.slip _ _)

lemma rim_cost : AllJetAt strap 1 (applyTD T D (rim (slide q))) x :=
  h.ray_fee.sub (h.slide_cost.fitCash mSmall)

lemma tracks_true :
    AllJetAt rope m
      (track T D (applyTD T D (rim (slide q))) - track T D (ray ∘ T)) x :=
  h.crossing strapRope.le (h.slide_cost.neg.fitAll fun _ => sub_sub_cancel_left ..)

lemma precise (ht : Ev (T x ∈ span)) :
    AllJetAt rope (m^2) (aza q ∘ track T D (applyTD T D (rim (slide q)))) x := by
  have hs := h.hub.ray_stud
  have hm := turn_remainder
    ((h.along h.rim_cost).mono_budget strapRope.le)
    ((h.along h.ray_fee).mono_budget strapRope.le)
    h.tracks_true (h.hub.play.marked.mono fun h => aza_cd h)
    (fun _ hz => (h.hub.true_stud.view.path hs.view hz).aza_fee.mono_budget coinRope.le)
  refine hm.congr ?_
  filter_upwards [ht, h.unit, hs.slanted, h.clock.fitCont, h.post_fee.fitCont]
    with i ht hu hp hc hp'
  have he := hp'.eventually (lt_mem_nhds hp.1)
  filter_upwards [hc.eventually (clip_one ht), hu, he] with y hc hu he
  rw [←sub_add_eq_sub_sub]
  exact (sub_eq_self.mpr (corrected hu hc he.le)).symm

variable {R : Hy (E → ℝ)} {A : Hy ℝ}

lemma coarse (hs : Stud q (T x) (D x) (R x))
    (hR : AllJetAt strap 1 R x) (hdu : AllJetAt rope A (ray ∘ T - R) x)
    (hm : m ≲[rope] A) : AllJetAt rope A (aza q ∘ track T D R) x :=
  (h.straight.mono hm).fitAfter
    (((h.crossing strapRope.le hdu.fitSwap).comp_sub
      ((h.along hR).mono_budget strapRope.le)
      ((h.along h.ray_fee).mono_budget strapRope.le)
      (fun _ hz => (hs.view.path h.hub.ray_stud.view hz).aza_fee.mono_budget coinRope.le)).mono
        (by aprice []))

lemma track_germ (hs : Stud q (T x) (D x) (R x)) (hR : AllJetAt strap 1 R x) :
    Ev (optic ∘ track T D R =ᶠ[𝓝 x] T - R) :=
  ((h.unit.and hs.high).and hR.fitCont).mono fun z =>
    (z.1.1.and (z.2.eventually (lt_mem_nhds z.1.2))).mono fun _ he => spoke_optic he.1 he.2 _

lemma sharp (ht : Ev (T x ∈ span)) (hs : Stud q (T x) (D x) (R x))
    (hR : AllJetAt strap 1 R x)
    (hdu : AllJetAt strap A (applyTD T D (rim (slide q)) - R) x)
    (hm : m ≲[strap] A) :
    AllJetAt strap (frost*A) (aza q ∘ track T D R - (applyTD T D (rim (slide q)) - R)) x := by
  have hp := h.hub.true_stud
  have hd := (h.crossing le_rfl hdu.fitSwap).comp_sub (h.along hR) (h.along h.rim_cost)
    (fun _ hz => (hs.view.path hp.view hz).drift.mono_budget coinStrap.le)
  refine (hd.add ((h.precise ht).fitCash (by price [hm, mSmall, strapRope, MPay]))).congr ?_
  filter_upwards [h.track_germ hs hR, h.track_germ hp h.rim_cost] with i h₁ h₂
  filter_upwards [h₁, h₂] with y h₁ h₂
  simp only [Function.comp_apply, Pi.sub_apply] at *
  rw [h₁, h₂]
  abel

end Fan

/-! ### Comparing widths -/

abbrev Shift := ℝ → V 3 → ℝ

variable {s : Hy Shift}

lemma width_props (s : Hy Shift) (t : Hy ℝ) (θ : Hy (V 3)) (χ : Hy ℝ) :
    Ev (0 < m ∧ width s t θ χ = m + |rim s t θ - χ|) :=
  .of_forall ⟨m_pos, rfl⟩

lemma width_size (h : Stud q t θ χ) (h' : Stud q t θ (rim s t θ)) :
    width s t θ χ ≲[strap] 1 := by
  unfold width
  price [collar_fee h.radius, collar_fee h'.radius]

lemma rim_base [UIdx] (t : ℝ) (θ : V 3) : rim 0 t θ = ray t := sub_zero _

lemma Hub.zero_stud (h : Hub q t θ) : Stud q t θ (rim 0 t θ) := by
  simp only [rim_base]
  exact h.ray_stud

structure Wheel (q : Hy Control) (t : Hy ℝ) (θ : Hy (V 3)) (χ : Hy ℝ) : Prop
    extends Stud q t θ χ where
  span : Ev (t ∈ Strip.span)

namespace Wheel
variable (h : Wheel q t θ χ)
include h

lemma accurate :
    aza q (spoke t θ χ) - (rim (slide q) t θ - χ) ≲[strap] frost * width (slide q) t θ χ := by
  have hf : Fan (E := ℝ) q 0 (fun _ => t) (fun _ => θ) :=
    ⟨h.toHub, .const (season_fee h.time), .const h.toHub.θ_fee,
      h.unit.mono fun h => .of_forall fun _ => h⟩
  have hp := width_props (slide q) t θ χ
  have hw : ‖rim (slide q) t θ - χ‖ ≲[strap] width (slide q) t θ χ := by aprice [hp]
  have ha : ‖aza q (spoke t θ χ) - (rim (slide q) t θ - χ)‖ ≲[strap]
      frost * width (slide q) t θ χ :=
    (hf.sharp (R := fun _ => χ) h.span h.toStud (.const (by aprice [collar_fee h.radius]))
      (.const hw) (by aprice [hp])).val
  aprice [ha]

lemma width_sharp : width (slide q) t θ χ ≐[strap] seamWidth q (spoke t θ χ) := by
  change _ ≐[strap] min r2 (m + |aza q (spoke t θ χ)|)
  aprice [width_props (slide q) t θ χ, h.accurate, width_size h.toStud h.toHub.true_stud,
    frost_small, r2Pay, show Ev (0 < r2) from .of_forall r2_pos]

lemma width_coarse : width 0 t θ χ ≐[rope] seamWidth q (spoke t θ χ) := by
  have he : Ev (rim (slide q) t θ - χ = (rim 0 t θ - χ) - slide q t θ) :=
    .of_forall (by intro; rw [rim_base, rim, ray, sub_right_comm])
  aprice [he, h.toHub.slide_fee, width_props (slide q) t θ χ, width_props 0 t θ χ,
    h.width_sharp, strapRope]

end Wheel

/-! ## Chart as a probe -/

abbrev Marks := ℝ × V 3 × ℝ

section

def traceT (t : ℝ) (y : Marks) := t + y.1
def traceD (θ : V 3) (y : Marks) := unify (θ + y.2.1)

variable [UIdx]

def traceU (s : Shift) (t : ℝ) (θ : V 3) (χ : ℝ) (y : Marks) :=
  rim s t θ - χ + width s t θ χ * y.2.2

def traceR (s : Shift) (t : ℝ) (θ : V 3) (χ : ℝ) :=
  applyTD (traceT t) (traceD θ) (rim s) - traceU s t θ χ

def traceX (s : Shift) (t : ℝ) (θ : V 3) (χ : ℝ) :=
  track (traceT t) (traceD θ) (traceR s t θ χ)

lemma trace_chart (s : Shift) (t : ℝ) (θ : V 3) (χ : ℝ) (y : Marks) :
    chart s t θ χ y = ESU.exp (traceX s t θ χ y) :=
  spoke_polar ..

lemma trace_origin (s : Shift) (t : ℝ) {θ : V 3} (h : rad θ = 1) (χ : ℝ) :
    traceR s t θ χ 0 = χ ∧ traceX s t θ χ 0 = spoke t θ χ := by
  simp [traceX, traceR, applyTD, traceT, traceD, traceU, track, unify_unit h]

end

variable {b : Budget}

lemma trace_gap :
    AllJetAt b (width s t θ χ)
      (applyTD (traceT t) (traceD θ) (rim s) - traceR s t θ χ) 0 := by
  have hi : AllJetAt b 1 (fun y : Marks => y) 0 := .id (.const _)
  have hu : AllJetAt b (width s t θ χ) (traceU s t θ χ) 0 :=
    (.add (.const (by aprice [width_props s t θ χ]))
      ((AllJetAt.const (c := width s t θ χ) (by aprice [])).fitScale hi.snd.snd))
  exact hu.fitAll fun _ => sub_sub_cancel ..

structure Printed (b : Budget) (q : Hy Control) (s : Hy Shift)
    (t : Hy ℝ) (θ : Hy (V 3)) (χ : Hy ℝ) : Prop where
  budget : strap ≤ b
  size : width s t θ χ ≐[b] seamWidth q (spoke t θ χ)
  path : AllJetAt strap 1 (traceX s t θ χ) 0
  opt : AllJetAt b (width s t θ χ) (aza q ∘ traceX s t θ χ) 0

namespace Wheel
variable (h : Wheel q t θ χ)
include h

lemma trace_span : Ev (traceT t 0 ∈ Strip.span) := by simpa [traceT] using h.span

lemma fan : Fan q 0 (traceT t) (traceD θ) := by
  have hi : AllJetAt strap 1 (fun y : Marks => y) 0 := .id (.const _)
  refine make_fan h.play (h.trace_span.mono fun h => span_season h) ?_
    (.add (.const (season_fee h.time)) hi.fst)
    (.add (.const h.toHub.θ_fee) hi.snd.fst)
  simpa using h.unit.mono (fun h => crown_unit h)

lemma trace_stud :
    Stud q (traceT t 0) (traceD θ 0) (traceR s t θ χ 0) :=
  ⟨h.fan.hub, (h.unit.and h.radius).mono fun z => (trace_origin s t z.1 χ).1.symm ▸ z.2⟩

lemma trace_fee (hp : Stud q t θ (rim s t θ))
    (hf : AllJetAt strap 1 (applyTD (traceT t) (traceD θ) (rim s)) 0) :
    AllJetAt strap 1 (traceR s t θ χ) 0 :=
  hf.fitAfter (trace_gap.fitSwap.mono (width_size h.toStud hp))

lemma printed_sharp : Printed strap q (slide q) t θ χ := by
  have hr := h.trace_fee h.toHub.true_stud h.fan.rim_cost
  refine ⟨le_rfl, h.width_sharp, h.fan.along hr, ?_⟩
  have hs := h.fan.sharp h.trace_span h.trace_stud hr trace_gap
    (by aprice [width_props (slide q) t θ χ])
  exact trace_gap.fitAfter (hs.mono (by price [frost_small]))

lemma printed_coarse : Printed rope q 0 t θ χ := by
  have he : Ev (applyTD (traceT t) (traceD θ) (rim 0) = ray ∘ traceT t) :=
    .of_forall (funext fun _ => rim_base ..)
  have hr := h.trace_fee h.toHub.zero_stud
    (h.fan.ray_fee.congr (he.mono fun e => e ▸ .refl ..))
  refine ⟨strapRope.le, h.width_coarse, h.fan.along hr,
    h.fan.coarse h.trace_stud hr ?_ (by aprice [width_props 0 t θ χ])⟩
  exact trace_gap.congr (he.mono fun e => e ▸ .refl ..)

end Wheel

lemma Printed.probe (hp : Printed b q s t θ χ) (h : Wheel q t θ χ) (k : ℕ) :
    Probe b k (aza q) r2 (seamWidth q (spoke t θ χ)) (spoke t θ χ) (traceX s t θ χ) := by
  have ht := h.unit.mono fun hu => (trace_origin s t hu χ).2
  refine ⟨ht, ?_, ?_⟩
  · exact (((hp.path.sub (.const (dishBound h.view.here))).mono
      (by aprice [r2Pay])).mono_budget hp.budget) k
  · have hv : ‖aza q (spoke t θ χ)‖ ≲[b] width s t θ χ :=
      .trans (.of_ev_eq (ht.mono fun e => by rw [←e]; rfl)) hp.opt.val
    exact ((hp.opt.sub (.const hv)).mono hp.size.1) k

/-! ## Band estimates -/

variable {f : Hy (ESU → E)} {d : ℕ}

def Installment (q : Hy Control) (d : ℕ) (f : Hy (ESU → E)) :=
  ∀ {x : Hy (V 4)} (h : View q x), Pay h.rack (m/r2 / seamWidth q x ^ d) f

lemma Printed.collect (hp : Printed b q s t θ χ) (h : Wheel q t θ χ)
    (hf : Installment q d f) :
    AllJetAt b (m / width s t θ χ ^ d) (f ∘ chart s t θ χ) 0 := by
  have hi : AllJetAt b (m/r2 / seamWidth q (spoke t θ χ) ^ d)
      (read f ∘ traceX s t θ χ) 0 :=
    fun k => h.view.rack.sp.send (hf h.view k) (coinStrap.le.trans hp.budget) (hp.probe h k)
  exact (hi.mono (by aprice [r2Pay, hp.budget, hp.size])).fitAll
    fun _ => congrArg f (trace_chart ..)

lemma print_wheel (hq : Playing q) (hp : Ev (t ∈ span ∧ rad θ = 1 ∧ χ ∈ collar)) :
    Wheel q t θ χ :=
  ⟨⟨⟨hq, hp.mono (fun h => span_season h.1), hp.right.left⟩, hp.right.right⟩, hp.left⟩

lemma Installment.band (hf : Installment q d f) (hq : Playing q) :
    Band span (slide q) d f := by
  refine ⟨?_, fun _ _ _ hp =>
    (print_wheel hq hp).printed_sharp.collect (print_wheel hq hp) hf, fun _ _ _ hp =>
    (print_wheel hq hp).printed_coarse.collect (print_wheel hq hp) hf⟩
  intro v hv
  have h := in_span hq (hv.left.and hv.right.left)
  have he : Ev (seamWidth q v = r2) := by
    refine h.cell.full sharpScales (hv.mono fun hv e => hv.2.2 ?_)
    exact Ioo_subset_Ioo (by linarith only [r0_pos]) (by linarith only [r0_pos]) e
  have hw : seamWidth q v ≐[strap] 1 := by aprice [he, r2Pay]
  have hi : AllJetAt strap (m/r2 / seamWidth q v ^ d) (read f) v :=
    fun k => (h.rack.sp.wider coinStrap.le).ordinary (h.rack.sp.send (hf h k) coinStrap.le) hw.2
  exact hi.mono (by aprice [r2Pay, hw])

lemma hush_near (hf : Ev (Hush f)) (hn : Strip.Near span b s d f) :
    Strip.Near univ b s d f := by
  intro t θ χ hp
  by_cases h : Ev (t ∈ span)
  · exact hn t θ χ (h.and hp.right)
  refine AllJetAt.zero.congr ?_
  filter_upwards [hf, ev_not.mpr h] with i hf ht
  have hc : ContinuousAt (traceT t) 0 := continuousAt_const.add continuousAt_fst
  have hp : traceT t 0 ∉ span := by simpa [traceT] using ht
  exact (hc.eventually (isClosed_Icc.isOpen_compl.eventually_mem hp)).mono fun _ h => hf _ h

lemma hush_band (hf : Ev (Hush f)) (hn : Band span s d f) : Band univ s d f := by
  refine ⟨fun v hv => ?_, hush_near hf hn.sharp, hush_near hf hn.coarse⟩
  by_cases h : Ev (v 0 ∈ span)
  · exact hn.off v (h.and hv.right)
  refine AllJetAt.zero.congr ?_
  filter_upwards [hf, ev_not.mpr h] with i hf ht
  exact (eye.continuous.continuousAt.eventually (isClosed_Icc.isOpen_compl.eventually_mem ht)).mono
    fun _ h => hf _ h

lemma Playing.folds (hq : Playing q) : Folds q := by
  have hh : Ev (Hush (Res.F ∘ pu q)) :=
    hq.hush.right.mono fun h p hp => congrArg Res.F (h p hp)
  refine ⟨hq.slip, hq.tubes.1, Installment.band ?_ hq, Installment.band ?_ hq, hq.tubes.2,
    hush_band hq.hush.right (Installment.band ?_ hq), hush_band hh (Installment.band ?_ hq)⟩
  · intro x h
    exact h.rack_graph.mono
      (show m / seamWidth q x ≲[coin] _ by price [r2Fine])
  · intro x h
    exact h.charge.conn.mono (show m ≲[coin] _ by price [r2Fine])
  · intro x h
    simp only [pow_one]
    exact h.pulse
  · intro x h
    simp only [pow_zero, div_one]
    exact h.bell

lemma tail [UIdx] {q : Control} (h : Marked q) (hp : Cm ESU ∞ pump) : Tail q := by
  have h₁ : Cm ESU ∞ (sm q) := head_cm (f := calm q) h.quiet.smooth hp
  exact ⟨h₁, (head_cm (f := seed q) h.live.smooth hp).sub h₁,
    fun _ ht => support h ht, run_cd (aza_cd h)⟩

end

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [RM.Primitive] [Boarding]

theorem makeRibbon [StageOK] [Sparse] [Match] [Arenas] [StandsAPI] : Ribbon where
  folds := Playing.folds
  tail := (Boarding.sew.valid.and StageOK.background).mono
    fun z _ hq => tail (z.1 _ hq).1 z.2.smooth

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Strip.Fitting.makeRibbon

end

/-! ## The point map

We read off the small map and displacement estimates.
For its Hessian with a tangential input, a first-order probe suffices.
-/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : Budget} {A : Hy ℝ} {x v : Hy E} {f g : Hy (E → F)}

lemma ticket_one (hf : Ev (ContDiff ℝ ∞ f))
    (hv : ‖f x‖ ≲[b] A) (hd : ‖fderiv ℝ f x‖ ≲[b] A) :
    JetAt b 1 A f x :=
  .of_hasFDerivAt
    (.of_order_zero (hf.mono fun h => (h.fderiv_right (by decide)).contDiffAt) hd)
    hv (hf.mono fun h => .of_forall fun _ => (h.differentiable (by decide) _).hasFDerivAt)

def pace (x v : E) (r : ℝ) := x + r • v

lemma diff_pace {x v : E} {f : E → F} (hf : ContDiff ℝ ∞ f) :
    HasDerivAt (f ∘ pace x v) (fderiv ℝ f x v) 0 := by
  have h : HasDerivAt (pace x v) v 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    rw [one_smul] at h
    exact h
  have hx : pace x v 0 = x := by simp [pace]
  exact (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 h hx.symm

lemma line_pay (hf : Ev (ContDiff ℝ ∞ f)) (hd : ‖fderiv ℝ f x v‖ ≲[b] A) :
    JetAt b 1 A (fun s => f (pace x v s) - f x) 0 := by
  refine ticket_one (hf.mono fun h =>
    (h.comp (by unfold pace; fun_prop)).sub contDiff_const) (by simp [pace]; aprice []) ?_
  refine .trans (.of_ev_eq (hf.mono fun h => ?_)) hd
  rw [← norm_deriv_eq_norm_fderiv]
  exact congrArg _ ((diff_pace h).sub_const _).deriv

lemma first_probe {a : Hy (E → ℝ)} {l w : Hy ℝ}
    (ha : Ev (ContDiff ℝ ∞ a))
    (hv : ‖v‖ ≲[b] l) (hd : ‖fderiv ℝ a x v‖ ≲[b] w)
    (hf : Ev (ContDiff ℝ ∞ f)) (ht : Tight b 1 a l w x A f) :
    ‖fderiv ℝ f x v‖ ≲[b] A := by
  have hp : Probe b 1 a l w x (pace x v) :=
    ⟨.of_forall (by simp [pace]),
     line_pay (.of_forall contDiff_id) (by simpa using hv),
     line_pay ha hd⟩
  refine .trans (.of_ev_eq (hf.mono fun h => ?_)) (JetAt.fderiv (k := 0) (ht hp)).val
  rw [← norm_deriv_eq_norm_fderiv, (diff_pace h).deriv]

lemma Hessian_add {f g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (f + g)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (f + g) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g :=
    ((hf.eventually (by decide)).and (hg.eventually (by decide))).mono
      fun _ h => fderiv_add (h.1.differentiableAt (by decide)) (h.2.differentiableAt (by decide))
  rw [he.fderiv_eq, fderiv_add]
  · exact (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  · exact (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)

end

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [RM.Primitive] [Boarding]

-- Fixed working assumptions in these internal lemmas.

set_option linter.unusedSectionVars false
variable [StageOK] [Sparse] [Match] [Voyage]
variable [Arenas] [StandsAPI]
variable {q : Hy Control} {t : Hy ℝ} {θ : Hy (V 3)} {χ : Hy ℝ}

/-- The actual launch coordinates. -/
def tang [UIdx] (q : Control) := read (seam q)

lemma tang_cd [UIdx] {q : Control} (h : Marked q) : ContDiff ℝ ∞ (tang q) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_read (h.exit _)

lemma Playing.tongue (h : Playing q) : Ev (ContDiff ℝ ∞ (tang q - tous q)) :=
  h.marked.mono fun h =>
    (tang_cd h).sub (contDiff_iff_contDiffAt.mpr fun _ => cd_read (h.pale _))

namespace View
variable {x : Hy (V 4)} (h : View q x)
include h

lemma map_bill (k : ℕ) : MapBill (aza q) (tang q - tous q) k x :=
  (Boarding.sew.price h.play.mem h.mem).2.1 k

lemma small_move : ‖tang q x - tous q x‖ ≲[coin] r2*m :=
  h.rack.sp.val (h.map_bill 0).1

lemma small_angle : JetAt coin 1 m (tang q - tous q) x :=
  ticket_one h.play.tongue (h.small_move.trans (by price [])) (h.rack.sp.val (h.map_bill 0).2)

lemma point_drift : JetAt coin 1 frost (tang q - id) x := by
  have hd : m ≲[coin] frost := by price []
  exact ((h.small_angle.mono hd).add (h.ghost 1)).congr
    (.of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm))

lemma port_size : Ev (jnorm 1 (tang q - id) x ≤ M ^ (0.3:ℝ)) := by
  price [h.point_drift.bound, MSmall, coinStrap]

lemma fit_size : Ev (jnorm 1 (tang q - stand.map) x ≤ m ^ (0.9:ℝ)) := by
  have hj : JetAt rope 1 m (tang q - stand.map) x :=
    ((h.small_angle.mono_budget coinRope.le).add (h.motion 1)).congr
      (.of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm))
  price [hj.bound, mSmall]

/-- Hessian of the sharp shift (tang minus tous), estimated in a
first slot that is cheap for the pale optical parameter. -/
lemma angle_H {v : Hy (V 4)}
    (hv : ‖v‖ ≲[strap] 1)
    (hd : ‖fderiv ℝ (aza q) x v‖ ≲[strap] frost) :
    ‖fderiv ℝ (fderiv ℝ (tang q - tous q)) x v‖ ≲[strap]
      m * (1 + frost / seamWidth q x) := by
  let s : Hy ℝ := (1 + frost / seamWidth q x)⁻¹
  have hn : ‖s • v‖ ≲[strap] r2 := by
    simp only [norm_smul, s]
    price [h.width, r2Pay, hv]
  have hs : ‖fderiv ℝ (aza q) x (s • v)‖ ≲[strap] seamWidth q x := by
    simp only [map_smul, norm_smul, s]
    price [h.width, hd]
  have hh := first_probe (h.play.marked.mono fun h => aza_cd h) hn hs
    (h.play.tongue.mono fun h => h.fderiv_right (by decide))
    (h.rack.sp.send (h.map_bill 1).2 coinStrap.le)
  simp only [map_smul, norm_smul, s] at hh
  price [hh, h.width]

lemma tang_H {v : Hy (V 4)}
    (hv : ‖v‖ ≲[strap] 1)
    (hd : ‖fderiv ℝ (aza q) x v‖ ≲[strap] frost) :
    ‖fderiv ℝ (fderiv ℝ (tang q - stand.map)) x up v‖ ≲[strap]
      m ^ (0.9:ℝ) + frost * (m / seamWidth q x) := by
  have he : Ev (‖fderiv ℝ (fderiv ℝ (tang q - stand.map)) x up v‖ ≤
      (‖fderiv ℝ (fderiv ℝ (tang q - tous q)) x v‖ +
        ‖fderiv ℝ (fderiv ℝ (tous q - stand.map)) x‖ * ‖v‖) * ‖up‖) := by
    filter_upwards [h.play.tongue, (h.motion 2).cd] with i h₁ h₂
    norm_cast at h₂
    have h₁ := (h₁.contDiffAt (x := x)).of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
    have hs : ContDiffAt ℝ 2 (tang q - tous q + (tous q - stand.map)) x := h₁.add h₂
    rw [← sub_add_sub_cancel (tang q) (tous q),
      hs.isSymmSndFDerivAt (by simp), Hessian_add h₁ h₂, add_apply]
    exact (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul_of_nonneg_right
      ((norm_add_le ..).trans (by gcongr; exact ContinuousLinearMap.le_opNorm ..))
      (norm_nonneg _))
  price [he, h.angle_H hv hd, h.motion.fderiv.fderiv.val, hv, mSmall, strapRope, h.width]

end View

lemma Playing.window (hq : Playing q) : Ev (Strip.Window q) := by
  have hs : Ev (∀ p ∈ Strip.window, jnorm 1 (tang q - id) (ESU.log p) ≤ M ^ (0.3:ℝ)) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => (in_span hq ?_).port_size
    exact hp.mono fun h => mapsLog ⟨⟨(time_mono.monotone (by norm_num)).trans h.1.1, h.1.2⟩, h.2⟩
  filter_upwards [hq.marked, hs] with i hm hs
  exact ⟨hm.exit, hs, fun _ hp => (hm.dock _ hp).1,
    fun _ hp => (hm.dock _ hp).2.1, fun _ hp => (hm.dock _ hp).2.2.1,
    fun _ hp => (hm.dock _ hp).2.2.2⟩

lemma optic_lip [UIdx] (x y : V 4) : |optic x - optic y| ≤ 3 * ‖x-y‖ := by
  rw [optic, optic, sub_sub_sub_comm]
  have h := eye_le (x-y)
  rw [Pi.sub_apply] at h
  refine (abs_sub ..).trans ((add_le_add h ((soft_lip ..).trans (ρ_le _))).trans ?_)
  linarith only

namespace Wheel
variable (h : Wheel q t θ χ)
include h

lemma retarded :
    Ev (|Launch.u (tang q (spoke t θ χ)) - (rim (slide q) t θ - χ)| ≤
      r2 ^ (0.8:ℝ) * width (slide q) t θ χ) := by
  have he : Ev (|Launch.u (tang q (spoke t θ χ)) - aza q (spoke t θ χ)| ≤
      3*‖tang q (spoke t θ χ) - tous q (spoke t θ χ)‖) := by
    filter_upwards [h.far h.view.point_drift.val] with i hi
    rw [←(optic_u hi).self_of_nhds]
    exact optic_lip ..
  have hd : Ev (|Launch.u (tang q (spoke t θ χ)) - (rim (slide q) t θ - χ)| ≤
      |Launch.u (tang q (spoke t θ χ)) - aza q (spoke t θ χ)| +
      |aza q (spoke t θ χ) - (rim (slide q) t θ - χ)|) :=
    .of_forall (abs_sub_le ..)
  price [he, hd, h.view.small_move, h.accurate, r2Fine, MSmall, r2Pay,
    width_props (slide q) t θ χ]

lemma angular {v : Hy (V 3)} (hv : Ev (θ ⬝ᵥ v = 0)) (hn : Ev (‖v‖ ≤ 1)) :
    Ev (‖fderiv ℝ (fderiv ℝ (tang q - stand.map)) (spoke t θ χ) up (vecT 0 v)‖ ≤
      M ^ (0.2:ℝ) * (m / width (slide q) t θ χ + m ^ (0.8:ℝ))) := by
  have hj : AllJetAt strap 1 (fun _ : ℝ => vecT 0 v) 0 :=
    ((AllJetAt.zero (F := ℝ)).prodMk (.const (by aprice [hn]))).map joinT
  have hd : ‖fderiv ℝ (aza q) (spoke t θ χ) (vecT 0 v)‖ ≲[strap] frost := by
    have ha := h.slope_close (v := v) (by aprice [hn])
    unfold slope at ha
    aprice [ha, hv, coinStrap]
  price [h.view.tang_H hj.val hd, h.width_sharp, width_props (slide q) t θ χ,
    h.view.width, mSmall, MSmall, MPay, strapRope]

end Wheel
end

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [RM.Primitive] [Boarding]

variable [StageOK] [Sparse] [Match] [Arenas] [StandsAPI]

theorem makePort : PortAPI where
  window := ev_forall.mpr fun _ => ev_imp.mpr Playing.window

theorem makeFitup : Fitup where
  estimates := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq =>
      ev_forall.mpr fun t => ev_imp.mpr fun ht =>
        ev_forall.mpr fun θ => ev_imp.mpr fun hθ =>
          ev_forall.mpr fun χ => ev_imp.mpr fun hχ => ?_
    have h : Wheel q t θ χ :=
      print_wheel hq ((ht.and (hθ.and hχ)).mono fun z =>
        ⟨Icc_subset_Icc (time_mono.monotone (by norm_num)) (time_mono.monotone (by norm_num)) z.1,
         z.2.1, Icc_subset_Icc (by linarith only [r0_pos]) (by linarith only [r0_pos]) z.2.2⟩)
    exact h.view.fit_size.and (h.retarded.and
      (ev_forall.mpr fun _ => ev_imp.mpr fun hv => ev_imp.mpr (h.angular hv)))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Strip.Fitting.makePort
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Strip.Fitting.makeFitup

end

end ADS.Action.Strip.Fitting

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
