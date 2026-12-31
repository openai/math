module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSPathCourseBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.PathFlightIncidence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathFlightAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseReverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts

/-!
# Profile and rates

* Quantitative gentle rates
* Turning the chambers; provides `ReverseAPI`
* Proves `Profile`
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

/-!
# Rate estimates in shrinking time

In strong comparison over a fixed echo, long ray propagation toward
the past has controlled rates. For safe launches, ray ends converge
to the selected sinks. These use the high Gentle estimates at
ordinary or nearby starts.
-/

section
namespace PRS
open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Flight

/-! ## High comparison -/

namespace Calm
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Calm k n p f g)
include H

theorem two : (2 : ℕ∞ω) ≤ k := by exact_mod_cast (le_trans (by decide : 2 ≤ 5) H.five)
theorem three : (3 : ℕ∞ω) ≤ k := by exact_mod_cast (le_trans (by decide : 3 ≤ 5) H.five)

omit H in
theorem uncorrect {h : Sheet} {m} (hv : h.Valid m) (z) :
    (h.corrected Corr.unit).state z = h.state z := by
  refine Prod.ext rfl ?_
  change (rad (h.p z.1 z.2))⁻¹ • h.p z.1 z.2 = _
  rw [hv.unit, inv_one, one_smul]
  rfl

variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]

theorem high (b) :
    High (sheet f b) (shrink b f) (sheet g b) (shrink b g) (H.basic.pace b) wide where
  labeling := ⟨_, (H.basic.ha b).labeling⟩
  target := ⟨_, H.matching.target.mono fun h => ⟨_, le_rfl, _, (h.ha b).labeling⟩⟩
  inside := (H.matching.tw b).inside
  base := (H.weak b).toBaseLimit
  metric z _ := (H.metr b z).of_le H.two
  better _ _ := (H.metr b _).of_le H.three
  sheet := TendsCOn.congr (H.matching.tw b).tracks
    (fun _ _ => (tendsto_fst.eventually H.matching.target).mono fun z h => by
      rw [Sheet.shift_zero, uncorrect (h.valid b)]) (fun _ _ => .rfl)

end Calm

end Flight
open Flight

namespace Course.Basic

variable {n p : ℕ} {g : Fabric} (H : Basic n p g)
include H

theorem calm : Calm 5 n p g g :=
  ⟨le_rfl, H, H.cd, Ev.of_forall H.echo, fun _ hr => .of_forall fun _ => by
    rw [sub_self]; exact CdBall.mono (cdGauge_valid _).zero hr.le⟩

theorem here [BasinAPI] (b) (s) {e : Phase} (h : rad e.1 ≤ radius) (hn : e.2 ≠ 0) :
    RayHere (sheet g b) (shrink b g) wide s e := by
  refine ⟨(H.ha b).approaches s h hn, fun t ht => disk_subset ?_⟩
  rw [← shell_eq_disk]
  exact ((H.ha b).through_past h hn t ht).mem t right_mem_uIcc

end Course.Basic

namespace Flight

/-! ## Long-time costs -/

theorem phase_disk_compact : IsCompact {e : Phase | rad e.1 ≤ radius ∧ rad e.2 = 1} :=
  (isCompact_rad_le _).prod (isCompact_rad_eq _)

open Real (exp log)

theorem cost_aux {ξ c t d M J : ℝ}
    (hp : 0 < ξ) (hc : ξ < c) (ht : t ≤ 0) (hd : -t ≤ 1.2*d)
    (hm : 0 < M)
    (lo : 1 ≤ exp (1.1*ξ*(-t)) * M)
    (hi : exp (0.9*ξ*(-t)) * M ≤ 1)
    (jac : exp (2*ξ*t) * J ≤ 1) :
    |log M| ≤ 1.5*c*d ∧ J ≤ exp (3*c*d) := by
  have hd' : 0 ≤ d := by linarith
  have he := mul_le_mul_of_nonneg_left hd hp.le
  have he' := mul_le_mul_of_nonneg_right hc.le hd'
  constructor
  · have hlo := Real.log_nonneg lo
    have hhi := Real.log_nonpos (by positivity) hi
    rw [Real.log_mul (Real.exp_pos _).ne' hm.ne', Real.log_exp] at hlo hhi
    rw [abs_le]
    have := mul_nonpos_of_nonneg_of_nonpos hp.le ht
    constructor <;> linarith
  · apply le_of_mul_le_mul_left _ (Real.exp_pos (2*ξ*t))
    apply jac.trans
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [mul_nonneg hp.le hd']

theorem disk_past [BasinAPI] {n p : ℕ} {g : Fabric} (h : Course.Basic n p g)
    {e : Phase} (he : rad e.1 ≤ radius ∧ rad e.2 = 1)
    (b) {s t} (ht : t ≤ s) : Through (shrink b g) disk s e t := by
  rw [← shell_eq_disk]
  exact (h.ha b).through_past he.1 (unit_ne he.2) t ht

namespace Calm
open Ultra.Extensions
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Calm k n p f g)
include H

theorem costs [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
    [GentleHighAPI] (b) {s t : Hy ℝ} {e : Hy Phase}
    (ht : Near atTop (s-t)) (he : Ev (rad e.1 ≤ radius ∧ rad e.2 = 1)) :
    Ev (|log (mult (shrink b f) s e t)| ≤ 1.5*cap n*(s-t) ∧
      ‖phaseD (ray (shrink b f)) s e t‖ ≤ exp (3*cap n*(s-t))) := by
  obtain ⟨e₀, h₀, hne⟩ := phase_disk_compact.exists_near he
  obtain ⟨a, k, hs⟩ := H.matching.aligned s
  let τ : Hy ℝ := shift (k*p)
  change Near (𝓝 a) (s-τ) at hs
  have hnt : Near atBot (t-τ) := by
    have h : Near atBot (s-τ + -(s-t)) := hs.tendsto.add_atBot (ht.map tendsto_neg_atTop_atBot)
    exact h.congr (Ev.of_forall (by intro; ring))
  have high := (H.high b).tail (H.basic.here b a h₀.1 (unit_ne h₀.2)) hs hne hnt
  have hd : Ev (-(t-τ) ≤ 1.2*(s-t)) := by
    filter_upwards [ht.ev (eventually_ge_atTop (5*(1-a))),
      hs.ev (le_mem_nhds (show a-1 < a by linarith))] with i ht hs
    linarith
  filter_upwards [he, H.matching.target, ht.ev (eventually_ge_atTop 0), hd,
    hnt.ev (eventually_le_atBot 0), high.lower.ev (eventually_ge_atTop 1),
    high.upper.ev (ge_mem_nhds zero_lt_one), high.jac.ev (ge_mem_nhds zero_lt_one)]
    with i he h ht hd hz lo hi jac
  have hm := (disk_past h he b (sub_le_sub_right (sub_nonneg.mp ht) τ)).lives.mult_pos
  have res := cost_aux (H.basic.pace_pos b) (H.basic.pace_lt b) hz hd hm lo hi jac
  have eq : Bichar.shift τ (shrink b f) = shrink b f := echo_eq h.echo b k
  rwa [← eq, mult_shift, phaseD_shift, sub_add_cancel, sub_add_cancel] at res

end Calm

/-! ## Sky kernels -/

theorem radialKer {v w : V 3} (hv : v ≠ 0) {F : V 3 → V 3} {D N : V 3 →L[ℝ] V 3}
    (hd : HasFDerivAt F D v) (hn : HasFDerivAt F N (dir v))
    (hF : ∀ x {r : ℝ}, 0 < r → F (r • x) = F x)
    (hk : ∀ y, dir v ⬝ᵥ y = 0 → N y = 0 → y = 0) (hw : D w = 0) :
    ∃ r : ℝ, w = r • v := by
  have he := hn.comp v ((contDiffAt_dir hv).differentiableAt one_ne_zero).hasFDerivAt
  have eq : F =ᶠ[𝓝 v] F ∘ dir := by
    filter_upwards [eventually_ne_nhds hv] with x hx
    exact (hF x (inv_pos.mpr (rad_pos_iff.mpr hx))).symm
  rw [hd.unique (he.congr_of_eventuallyEq eq), ContinuousLinearMap.comp_apply,
    fderiv_dir hv] at hw
  have ez := hk _ (by
    simp [dotProduct_smul, dotProduct_sub, ← rad_sq, rad_dir hv]) hw
  rw [smul_eq_zero] at ez
  have := sub_eq_zero.mp (ez.resolve_left (inv_ne_zero (rad_pos_iff.mpr hv).ne'))
  exact ⟨_, this.trans (smul_smul _ _ _)⟩

section
variable {n p : ℕ} {g : Fabric} {b : Bool} {x : V 3} {u v : Sky} {s t : ℝ} {w : V 3}
namespace Cast
open PRS.Extensions
variable (H : Cast n p g b u)
include H

theorem switch {x} (hx : x ≠ 0) : Cast n p g b (u.1, x) := ⟨H.toDeck, hx⟩

theorem rd : rad (dir u.2) = 1 := rad_dir H.ne

theorem normal : Cast n p g b (u.1, dir u.2) := H.switch (unit_ne H.rd)

theorem pos_dil : 0 < (rad u.2)⁻¹ := inv_pos.mpr (rad_pos_iff.mpr H.ne)

theorem seat_normal : (seat g b (u.1, dir u.2)).t = (seat g b u).t :=
  congrArg Sky.t (seat_dilate H.pos_dil g b u) |>.trans (Sky.t_dilate ..)

omit H in
theorem slice {F : Phase → V 3} {e D} (hf : HasFDerivAt F D e) :
    HasFDerivAt (fun v => F (e.1, v))
      (D.comp ((0 : V 3 →L[ℝ] V 3).prod (.id ..))) e.2 := by
  exact HasFDerivAt.comp (f := fun v => (e.1, v)) e.2 hf
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))

theorem home_ker (ht : goes g b u t) (hne : t ≠ u.t)
    (hw : (phaseD (ray (shrink b g)) u.t u.phase t (0, w)).1 = 0) :
    ∃ r : ℝ, w = r • u.2 := by
  have h := goes_shell ht
  have h' := (through_rescale H.pos_dil).mpr h
  have hd := ((cd_ray h.lives).differentiableAt one_ne_zero).hasFDerivAt
  have hd' := ((cd_ray h'.lives).differentiableAt one_ne_zero).hasFDerivAt
  refine radialKer H.ne (slice hd.fst) (slice hd'.fst) ?_ ?_ hw
  · intro x r hr
    change (ray _ _ (rescale r (sp u.1, x)) _).1 = _
    rw [ray_rescale hr]
    rfl
  · exact H.vertex.lens _ H.rd _ hne h'

variable [BasinAPI]

theorem cd_label [RayAPI] [LabelAPI] :
    ContDiffAt ℝ 1 ((sheet g b).label (shrink b g) u.t) u.phase :=
  ((contDiffAt_const (c := u.t)).prodMk (contDiffAt_id (x := u.phase))).andThenCd
    ((H.ha b).labeling.label_cd (H.approaches H.start.hd H.ne))

theorem label_ker [RayAPI] [LabelAPI]
    (hw : fderiv ℝ ((sheet g b).label (shrink b g) u.t) u.phase (0, w) = 0) :
    ∃ r : ℝ, w = r • u.2 :=
  radialKer H.ne (slice (H.cd_label.differentiableAt one_ne_zero).hasFDerivAt)
    (slice (H.normal.cd_label.differentiableAt one_ne_zero).hasFDerivAt)
    (fun x _ hr => label_rescale _ _ _ (sp u.1, x) hr)
    (H.vertex.rank _ H.rd) hw

variable [ChangeAPI]

theorem cd_outPos (ht : t ≤ (seat g b u).t) :
    ContDiffAt ℝ 2 (outPos g b u.1 t) u.2 := (H.start.cd_palm ht).fst

theorem away_ker (ht : t ≤ (seat g b u).t)
    (hw : fderiv ℝ (outPos g b u.1 t) u.2 w = 0) :
    ∃ r : ℝ, w = r • u.2 := by
  have ht' := le_of_le_of_eq ht H.seat_normal.symm
  refine radialKer H.ne ((H.cd_outPos ht).differentiableAt (by decide)).hasFDerivAt
    ((H.normal.cd_outPos ht').differentiableAt (by decide)).hasFDerivAt ?_
    ((H.normal.view H.rd).lens _ ht') hw
  intro x r hr
  change sp (away _ _ (Sky.dilate r (u.1, x)) _).1 = _
  rw [away_dilate hr]
  rfl

theorem mark_radial [RayAPI] [LabelAPI]
    (hw : fderiv ℝ (mark g b u.1 u.t) u.2 w = 0) :
    ∃ r : ℝ, w = r • u.2 :=
  radialKer H.ne
    ((H.start.cd_mark u.t).differentiableAt one_ne_zero).hasFDerivAt
    ((H.normal.start.cd_mark u.t).differentiableAt one_ne_zero).hasFDerivAt
    (fun x _ hr => congrFun (awayLabel_dilate hr g b (u.1, x)) u.t)
    (H.normal.view H.rd).rank hw

end Cast

end

@[elab_without_expected_type]
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.sky_t {u : Sky} {v : Hy Sky} (h : Near (𝓝 u) v) :
    Near (𝓝 u.t) v.t :=
  h.map_nhds (Sky.cd_t (k := 1)).continuous.continuousAt

@[elab_without_expected_type]
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.sky_phase {u : Sky} {v : Hy Sky} (h : Near (𝓝 u) v) :
    Near (𝓝 u.phase) v.phase :=
  h.map_nhds (Sky.cd_phase (k := 1)).continuous.continuousAt

namespace Calm
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Calm k n p f g)
include H

variable {b : Bool} {u : Sky} {v : Hy Sky} {w : V 3} {w' : Hy (V 3)}

theorem boost (b) {t : Hy ℝ} (ht : Near atBot t)
    {x : Hy (V 3)}
    (hx : Near atTop (exp (0.001*H.basic.pace b*(-t)) * ‖x‖)) :
    Near atTop (exp (cap n*(-t)) * ‖x‖) := by
  refine tendsto_atTop_mono' uf ?_ hx
  filter_upwards [ht.ev (eventually_le_atBot 0)] with i ht
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith [cap_pos n, H.basic.pace_lt b]) (neg_nonneg.mpr ht)))
    (norm_nonneg _)

variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI] [LabelAPI]

theorem slow_home [GentleHighAPI] (U : Cast n p g b u) (hv : Near (𝓝 u) v)
    (hw : ∀ r : ℝ, w ≠ r • u.2) (hw' : Near (𝓝 w) w')
    {t : Hy ℝ} (ht : Near atBot t) :
    Near atTop (exp (cap n*(-t)) *
      ‖(phaseD (ray (shrink b f)) v.t v.phase t (0, w')).1‖) := by
  refine H.boost b ht (((H.high b).tail (H.basic.here b u.t (e := u.phase) U.start.hd U.ne)
    hv.sky_t hv.sky_phase ht).slow ((Near.const _).prodMk hw') fun he => ?_)
  exact (U.label_ker he).elim fun r => hw r

variable [ChangeAPI] [LensAPI]

theorem cast (U : Cast n p g b u) (hv : Near (𝓝 u) v) : Ev (Cast n p f b v) := by
  filter_upwards [H.matching.target, H.track U.track hv.sky_phase.fst,
    hv.snd.ev_ne (Near.const _) U.ne] with i h h' hn
  exact ⟨⟨h, h'⟩, hn⟩

theorem slow_away [GentleHighAPI] (U : Cast n p g b u) (hv : Near (𝓝 u) v)
    (hw : ∀ r : ℝ, w ≠ r • u.2) (hw' : Near (𝓝 w) w')
    {t : Hy ℝ} (ht : Near atBot t) :
    Near atTop (exp (cap n*(-t)) * ‖fderiv ℝ (outPos f b v.1 t) v.2 w'‖) := by
  obtain ⟨s, hs⟩ := exists_lt (seat g b u).t
  have hp : TendsCAt (k-1 : ℕ) uf (fun _ => palm f b v.1 s) (palm g b u.1 s) u.2 :=
    ((((tendsCAt_const hv.fst.tendsto).prodMk (tendsCAt_id (x := u.2))).prodMk
      (tendsCAt_const (Near.const s).tendsto)).andThen (H.strong.awayC U.start hs.le)).andThen
      Sky.cd_phase.contDiffAt.tendsCAt
  have hn := near_fd_apply hp (by exact_mod_cast H.strong.one) hv.snd hw'
  have hr := H.basic.here (!b) s (U.start.palm_disk hs.le) (U.start.palm_ne hs.le)
  have h := ((H.high (!b)).tail hr (Near.const _) (hp.near hv.snd) ht).slow hn fun he =>
    (U.mark_radial ((U.start.mark_palm hs.le _ _).mpr he)).elim fun r => hw r
  refine (H.boost (!b) ht h).congr ?_
  filter_upwards [H.cast U hv, ht.ev (eventually_le_atBot s),
    ((H.strong.seatC U.start).near hv).sky_t.ev (le_mem_nhds hs)] with i h ht hs
  rw [h.start.outPos_D hs (ht.trans hs)]

end Calm

/-! ## Sink -/

theorem aligned_of_near {s} {t : Hy ℝ} (ht : Near (𝓝 s) t) (p) : Aligned p t s :=
  ⟨0, by simpa⟩

theorem state_add [BasinAPI] {n p : ℕ} {g : Fabric} (h : Course.Basic n p g) (b s x) (j : ℤ) :
    (sheet g b).state (s+shift (j*p), x) = (sheet g b).state (s, x) :=
  congrArg (fun z : Sheet => z.state (s, x)) ((echoShift h j).sheet_eq b).symm

namespace Calm
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Calm k n p f g)
include H
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  {s : ℝ} {t : Hy ℝ}

theorem state (b) (ht : Aligned p t s) {x} (hx : rad x = 1) {y : Hy (V 3)}
    (hy : Near (𝓝 x) y) :
    Near (𝓝 ((sheet g b).state (s, x))) ((sheet f b).state (t, y)) := by
  obtain ⟨j, hj⟩ := ht
  refine (((H.high b).sheet (s, x) hx).near (hj.prodMk hy)).congr ?_
  filter_upwards [H.matching.target] with i h
  rw [← state_add h _ _ _ j, sub_add_cancel]

variable (h : Course n p g)
include h

theorem unlimited (b) (ht : Near atBot t) (ha : Aligned p t s)
    {r} {a : Hy ℝ} (hr : Near (𝓝 r) a)
    {x} {y : Hy (V 3)} (hy : Near (𝓝 x) y) (hu : Ev (rad y = 1)) (hx : x ≠ src g b r) :
    Near (𝓝 (sink g b s)) ((sheet f b).step (shrink b f) a y t) := by
  have hv := (h.valid b).raw
  have hq := hr.map_nhds ((h.poles b).ns.sourcePole.orbit.cd hv).continuous.continuousAt
  have hl : Near atTop (-1 * (t-a)) := by
    simp only [neg_mul, one_mul, neg_sub]
    simp only [sub_eq_add_neg]
    exact hr.tendsto.add_atTop (ht.map tendsto_neg_atBot_atTop)
  have hlim := (H.matching.family h b).unlimited hl hu
    (fun e => hx (hy.unique (near_dist hq e)))
  refine near_dist ?_ hlim
  obtain ⟨j, hj⟩ := ha
  refine (hj.map_nhds
    ((h.poles b).ns.sinkPole.orbit.cd hv).continuous.continuousAt).congr ?_
  refine Ev.of_forall ?_
  intro
  rw [← per_int (h.poles b).r_period j, sub_add_cancel]

/-- A ray whose label misses the source converges, projectively, to the sink
generator. This uses angular projection at arbitrary large ages. -/
theorem ends (b) {u : Sky} {v : Hy Sky} (hu : u.2 ≠ 0)
    (hne : (sheet g b).label (shrink b g) u.t u.phase ≠ src g b u.t)
    (hv : Near (𝓝 u) v) (hd : Ev (v.1 ∈ disk))
    (ht : Near atBot t) (ha : Aligned p t s) :
    Near (𝓝 ((sheet g b).phase s (sink g b s))) (pRay (shrink b f) v.t v.phase t) := by
  have tail := H.matching.tail (b := b) hu hv hd
  let e : Hy Phase := pRay (shrink b f) v.t v.phase t
  have ht' : Near atBot (t - 0) := by simpa
  have han : Near (𝓝 (sink g b s)) (angle e.1) := by
    refine (H.unlimited h b ht ha hv.sky_t (tail.project t ht')
      (Ev.of_forall (rad_step ..)) hne).congr ?_
    filter_upwards [H.matching.target] with i h
    have hv := (h.valid b).raw
    rw [project, hv.step_comp, hv.step_self]
    simp [e]
  have hz := (h.poles b).ns.sinkPole.orbit.rad s
  have hs : Near (𝓝 ((sheet g b).state (s, sink g b s))) (toState e) := by
    simpa only [e, Sheet.defect, sub_add_cancel, zero_add] using!
      (tail.defect t ht').add (H.state b ha hz han)
  unfold Sheet.phase toPhase
  have he : angle (sink g b s) = sink g b s := by simpa [hz] using rad_smul_angle (sink g b s)
  rw [he]
  exact ((hs.fst.smul han).prodMk hs.snd).congr (Ev.of_forall (toPhase_toState e))

end Calm
end Flight
end PRS
end

/-!
# Turning the charts

Transport between the two time conventions. In particular quantitative
growth bounds toward the shrinking past become bounds toward outward future.
-/

section
namespace PRS
open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Flight

/-! ## Opposite-time metrics -/

theorem taus_sub (x y) : taus (x-y) = taus x - taus y := map_sub tausCLM ..

theorem taus_neg (x) : taus (-x) = -taus x := map_neg tausCLM ..

@[simp] theorem taus_eq_zero {x} : taus x = 0 ↔ x = 0 := by
  have hz : taus 0 = 0 := map_zero tausCLM
  exact ⟨fun h => by rw [← taus_taus x, h, hz], by rintro rfl; exact hz⟩

structure Opposite (l m : Met) : Prop where
  eqn (z) : l z = pull (m (taus z)) tausMat

namespace Opposite
variable {l m : Met} (H : Opposite l m)
include H

theorem symm : Opposite m l where
  eqn z := by rw [H.eqn, taus_taus, ← pull_mul, tausMat_sq, pull_one]

theorem sliced {z} (h : Sliced (m (taus z))) : Sliced (l z) := by
  rw [H.eqn]
  exact h.pull_of_zero tausMat_det (fun v hv => by simp [tausMat_mulVec, hv])

theorem timelike (z v) : (Cone.ofSlice (l z)).time v ↔
    (Cone.ofSlice (m (taus z))).time (-taus v) := by
  simp only [H.eqn, Cone.ofSlice_time, bil_pull, tausMat_mulVec, bil_neg_neg,
    Pi.neg_apply, taus_zero, neg_neg]

theorem causal {z} (h : Sliced (m (taus z))) (v) :
    (Cone.ofSlice (l z)).causal v ↔ (Cone.ofSlice (m (taus z))).causal (-taus v) := by
  rw [(H.sliced h).causal_iff, h.causal_iff]
  rw [H.eqn, bil_pull, tausMat_mulVec, bil_neg_neg, Pi.neg_apply, taus_zero, neg_neg]

end Opposite

theorem out_in (g b) : Opposite (gout b g) (shrink b g) := ⟨gout_eq b g⟩

theorem in_out (g b) : Opposite (shrink b g) (gout b g) := (out_in g b).symm

theorem belt_in {g : Fabric} {b} (h : Base (face b g)) {z}
    (hz : rad (sp z) ∈ belt) :
    (Cone.ofSlice (gout b g z)).temporal (- tx 0 (sp z)) := by
  have hz' : rad (sp (taus z)) ∈ belt := by simpa
  have hn := rad_pos_iff.mp (belt_pos hz')
  intro v hv hv0
  have hc := ((out_in g b).causal (h.sliced_i hz'.2) v).mp hv
  have := (rising_rad hn).mp (h.rad_i hz') _ hc (by simpa)
  simpa [dotProduct, Fin.sum_univ_succ, taus] using! this

def clapper : Change := ⟨taus, fun _ => 1, -1⟩

theorem jac_clapper (z) : clapper.jac z = tausMat := jacmat_taus z

theorem clapper_metric (m z) :
    clapper.metric m z = pull (m (taus z)) tausMat := by
  simp [Change.metric, Change.frame, jac_clapper]
  simp [clapper]

theorem push_clapper (m z v) : clapper.push m z v = -v := by
  have he : tausMatᵀ = tausMat := Matrix.diagonal_transpose _
  rw [Change.push, jac_clapper, Matrix.inv_eq_right_inv tausMat_sq, he, tausMat_mulVec]
  simp [clapper, sp_neg]

namespace Opposite
variable {l m : Met} (H : Opposite l m)
include H

theorem metric : l = clapper.metric m :=
  funext fun z => by rw [clapper_metric, H.eqn]

omit H in
theorem positive {z} (h : Sliced (l z)) : clapper.Positive l z := by
  obtain ⟨v, hv⟩ := h.good.exists_time
  refine ⟨v, hv, ?_⟩
  rw [jac_clapper, tausMat_mulVec, taus_zero]
  simpa [clapper] using hv.2

variable [ChangeAPI]

theorem pullAt {z} (h : Regular m (taus z)) : clapper.At l m z := by
  rw [H.metric]
  have hs : Sliced (clapper.metric m z) := H.metric ▸ H.sliced h.sliced
  apply Change.Ready.toAt
  exact ⟨h, tausCLM.contDiff.contDiffAt, contDiffAt_const, one_pos, by norm_num [clapper], hs,
    positive hs⟩

theorem pushAt {z} (h : Regular l z) : clapper.At l m z :=
  H.pullAt (H.symm.pullAt (z := taus z) (by simpa)).source

end Opposite

/-! ## Turning rays -/

/-- Turning phase is a linear isometry. -/
def turnP : Phase →L[ℝ] Phase :=
  ((LinearMap.fst ℝ (V 3) (V 3)).prod (-LinearMap.snd ..)).toContinuousLinearMap

@[simp] theorem turnP_fst (e) : (turnP e).1 = e.1 := rfl
@[simp] theorem turnP_snd (e) : (turnP e).2 = -e.2 := rfl
@[simp] theorem turnP_turnP (e) : turnP (turnP e) = e := Prod.ext rfl (neg_neg _)

@[simp] theorem norm_turnP (e) : ‖turnP e‖ = ‖e‖ := by simp [Prod.norm_def]

theorem normed_turnP (e) : normed (turnP e) = turnP (normed e) := by
  apply Prod.ext <;> simp [normed]

theorem phase_clapper (m s e) : clapper.phase m s e = turnP e := by
  rw [Change.phase, push_clapper]
  simp [clapper]
  rfl

namespace Opposite
variable {l m : Met} (H : Opposite l m)
include H
variable [ChangeAPI] {s t : ℝ} {e : Phase}

theorem through {K : Set (V 3)} (h : Through l {z | sp z ∈ K} s e t) :
    Through m {z | sp z ∈ K} (-s) (turnP e) (-t) := by
  have h' : Through l {z | sp z ∈ K ∧ Regular l z} s e t :=
    ⟨h.lives, fun u hu => ⟨h.mem _ hu, (h.lives.sub hu).finish.1⟩⟩
  have hm := h'.map (fun _ hz => H.pushAt hz.2)
  rw [phase_clapper] at hm
  refine hm.mono ?_
  rintro _ ⟨z, hz, rfl⟩
  simpa [clapper] using hz.1

theorem ray_eq (h : Lives l s e t) :
    ray m (-s) (turnP e) (-t) = turnP (ray l s e t) := by
  have h' : Through l {z | Regular l z} s e t := ⟨h, fun u hu => (h.sub hu).finish.1⟩
  simpa only [phase_clapper] using! h'.ray_map (fun _ hz => H.pushAt hz)

theorem disk_through (h : Through l disk s e t) :
    Through m disk (-s) (turnP e) (-t) :=
  H.through (K := {x | rad x ≤ radius}) h

theorem lives (h : Lives l s e t) : Lives m (-s) (turnP e) (-t) :=
  (H.through (K := univ) ⟨h, fun _ _ => trivial⟩).lives

theorem pRay_eq (h : Lives l s e t) :
    pRay m (-s) (turnP e) (-t) = turnP (pRay l s e t) := by
  rw [pRay, H.ray_eq h, normed_turnP, pRay]

theorem mult_eq (h : Lives l s e t) :
    mult m (-s) (turnP e) (-t) = mult l s e t := by simp [mult, H.ray_eq h]

theorem freq {ν K} (h : Damping.Freq ν m K) : Damping.Freq ν l K := by
  obtain ⟨b, hb, C, hC⟩ := h
  refine ⟨b, hb, C, fun s e t ht => ?_⟩
  have := hC (H.through ht)
  rwa [H.mult_eq ht.lives, neg_sub_neg, abs_sub_comm] at this

theorem rayD (h : Lives l s e t) (v) :
    phaseD (ray m) (-s) (turnP e) (-t) (turnP v) = turnP (phaseD (ray l) s e t v) := by
  have hd := ((cd_ray h).differentiableAt one_ne_zero).hasFDerivAt
  have hd' := ((cd_ray (H.lives h)).differentiableAt one_ne_zero).hasFDerivAt
  refine DFunLike.congr_fun ((hd'.comp e turnP.hasFDerivAt).unique
    ((turnP.hasFDerivAt.comp e hd).congr_of_eventuallyEq ?_)) v
  filter_upwards [(tendsto_const_nhds.prodMk_nhds
    (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually h.eventually] with x hx
  exact H.ray_eq hx

theorem rayD_le (h : Lives l s e t) :
    ‖phaseD (ray m) (-s) (turnP e) (-t)‖ ≤ ‖phaseD (ray l) s e t‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [← turnP_turnP v, H.rayD h, norm_turnP, norm_turnP]
  exact ContinuousLinearMap.le_opNorm _ _

end Opposite

def turnL : Sky →L[ℝ] Sky := tausCLM.prodMap (-ContinuousLinearMap.id ..)

@[simp] theorem turnSky_fst (u) : (turnSky u).1 = taus u.1 := rfl
@[simp] theorem turnSky_snd (u) : (turnSky u).2 = -u.2 := rfl

@[simp] theorem turnSky_phase (u) : (turnSky u).phase = turnP u.phase :=
  Prod.ext (sp_taus _) rfl

@[simp] theorem turnSky_twice (u) : turnSky (turnSky u) = u :=
  Prod.ext (taus_taus _) (neg_neg _)

theorem cd_turn {k} : ContDiff ℝ k turnSky := turnL.contDiff

theorem turn_shift (u : Sky) (T) : turnSky (u.shift T) = (turnSky u).shift (-T) := by
  apply Sky.ext_t <;> simp [add_comm]

namespace Opposite
variable {l m : Met} (H : Opposite l m)
include H
variable [ChangeAPI] {t : ℝ} {u : Sky}

theorem livesTo (h : u.LivesTo l t) : (turnSky u).LivesTo m (-t) := by
  simpa [Sky.LivesTo] using H.lives h

theorem throughTo (h : u.ThroughTo l disk t) : (turnSky u).ThroughTo m disk (-t) := by
  simpa [Sky.ThroughTo] using H.disk_through h

theorem atTime (h : u.LivesTo l t) :
    (turnSky u).atTime m (-t) = turnSky (u.atTime l t) := by
  refine Sky.ext_t rfl ?_
  rw [Sky.phase_atTime, turnSky_phase, turnSky_t, H.ray_eq h, turnSky_phase, Sky.phase_atTime]

theorem dot (h : Regular l u.1) (v) :
    (turnSky u).cov m ⬝ᵥ taus v = -(u.cov l ⬝ᵥ v) := by
  simpa only [onSky, push_clapper, jac_clapper, tausMat_mulVec] using!
    push_dot (H.pushAt h) rfl v

end Opposite

/-! ## Rate statements -/

open Real (log exp)

theorem log_unit {m : Met} {s t} {e : Phase} (he : rad e.2 = 1) :
    log (mult m s e t) = -log (rad (ray m s e t).2) := by
  rw [mult, he, one_div, Real.log_inv]

namespace Calm
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Calm k n p f g)
include H
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI] [GentleHighAPI] [ChangeAPI]

theorem cost (b) {s t : Hy ℝ} {e : Hy Phase}
    (ht : Near atTop (t-s)) (he : Ev (rad e.1 ≤ radius ∧ rad e.2 = 1)) :
    Ev (Cost (3 * cap n) f b s e t) := by
  have ht' : Near atTop (-s - -t) := by simpa only [neg_sub_neg]
  have he' : Ev (rad (turnP e).1 ≤ radius ∧ rad (turnP e).2 = 1) := by simpa
  filter_upwards [H.costs b ht' he', H.matching.target, he, he',
    ht'.ev (eventually_ge_atTop 0)] with i c h he he' ht
  have hg := disk_past h he' b (sub_nonneg.mp ht)
  have hr := hg.lives
  have who : Through (gout b f) disk s e t := by simpa using (in_out f b).disk_through hg
  rw [neg_sub_neg] at c ht
  have hlog := c.1.trans
    (mul_le_mul_of_nonneg_right (show 1.5*cap n ≤ 3*cap n by linarith [cap_pos n]) ht)
  rw [← (in_out f b).mult_eq hr, turnP_turnP, neg_neg, neg_neg, log_unit he.2,
    abs_neg, abs_le] at hlog
  have hp := who.lives.rad_pos
  refine ⟨who, ?_, (Real.log_le_iff_le_exp hp).mp hlog.2, ?_⟩
  · rw [neg_mul, ← Real.le_log_iff_exp_le hp]
    exact hlog.1
  · simpa using ((in_out f b).rayD_le hr).trans c.2

end Calm

theorem shrink_freq [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
    [GentleHighAPI] {n p : ℕ} {g : Fabric} (h : Course.Basic n p g) (b) :
    Damping.Freq (2*cap n) (shrink b g) {x | rad x ≤ radius} := by
  let a := 1.5*cap n
  have hlong : ∀ᶠ r in atTop, ∀ s e t,
      r ≤ s-t → Through (shrink b g) disk s e t →
      |log (mult (shrink b g) s e t)| ≤ a*(s-t) := by
    refine eventually_iff_near.mpr (fun r hr => ev_forall.mpr fun s => ev_forall.mpr fun e =>
      ev_forall.mpr fun t => ev_imp.mpr fun ht => ev_imp.mpr fun hgo => ?_)
    have htop : Near atTop (s-t) := tendsto_atTop_mono' uf ht hr
    have he : Ev (rad (normed e).1 ≤ radius ∧ rad (normed e).2 = 1) :=
      hgo.mono fun h => ⟨tx_mem_disk.mp h.start, rad_normed h.lives.start.2⟩
    simpa only [mult_normed] using (h.calm.costs b htop he).left
  obtain ⟨r, hr0, hr⟩ := ((eventually_ge_atTop 0).and hlong).exists
  refine ⟨a, ⟨by unfold a; linarith [cap_pos n], by unfold a; linarith [cap_pos n]⟩,
    2*a*r, fun s e t ht => ?_⟩
  let w := min s t - r
  have hs : r ≤ s - w := by unfold w; linarith [min_le_left s t]
  have ht' : r ≤ t - w := by unfold w; linarith [min_le_right s t]
  have hw : Through (shrink b g) disk s e w := by
    rw [← shell_eq_disk]
    exact (h.ha b).through_past (tx_mem_disk.mp ht.start) ht.lives.start.2 w (by linarith)
  have hu := ht.changeStart hw
  have he := congrArg log (ht.lives.mult_comp hw.lives)
  rw [Real.log_mul ht.lives.mult_pos.ne' hu.lives.mult_pos.ne'] at he
  rw [eq_sub_of_add_eq he]
  apply (abs_sub ..).trans
  apply (add_le_add (hr _ _ _ hs hw) (hr _ _ _ ht' hu)).trans
  apply le_of_eq
  unfold w
  rcases le_total s t with h | h
  · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

theorem makeReverse [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
    [ChangeAPI] [GentleHighAPI] : ReverseAPI where
  sliced h _ hz := (out_in _ _).sliced (h.sliced_i (by simpa))
  inward h _ := belt_in h
  freq_iff _ _ _ _ := ⟨(in_out _ _).freq, (out_in _ _).freq⟩
  freq h b := (out_in _ _).freq (shrink_freq h b)

end Flight
end PRS
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Flight.makeReverse

/-!
# Profile of a through-ray

Outward API along single launches. Also germ agreement of metrics along
a through-ray (so one can trace it through the overlap).
-/

namespace PRS
open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Flight
open Flight.Extensions

/-- A through-ray in the outward convention starts at a tracked vertex. -/
structure Air (n p : ℕ) (g : Fabric) (b : Bool) (u : Sky) : Prop
    extends Course.Basic n p g, OK g b u

/-- Chamber initial phase in shrinking time, given outward launch. -/
def bud (g : Fabric) (b d : Bool) (u : Sky) : Sky :=
  if d = b then turnSky u else seat g b (turnSky u)

variable {n p : ℕ} {g : Fabric} {b d : Bool} {u v : Sky} {t s r : ℝ}

theorem side (d b : Bool) : d = b ∨ d = (!b) := by cases d <;> cases b <;> simp

theorem bud_wall : bud g b b u = turnSky u := ite_eq_left rfl

theorem bud_seat : bud g b (!b) u = seat g b (turnSky u) := ite_eq_right (by simp)

theorem sky_home : sky g b b u t = turnSky (home g b (turnSky u) (-t)) := by simp [sky]

theorem sky_away : sky g b (!b) u t = turnSky (away g b (turnSky u) (-t)) := by simp [sky]

theorem sky_bud :
    sky g b d u t = turnSky (home g d (bud g b d u) (-t)) := by
  rcases side d b with rfl | rfl
  · rw [sky_home, bud_wall]
  · rw [sky_away, bud_seat]; rfl

theorem sky_vertex : sky g b b u u.t = u := by
  rw [sky_home, ← turnSky_t, home_self, turnSky_twice]

theorem cross_home : cross g b b u r = -pass g b (turnSky u) r := by simp [cross]

theorem cross_away : cross g b (!b) u r = -awayPass g b (turnSky u) r := by simp [cross]

theorem reached (ht : cross g b (!b) u radius ≤ t) : -t ≤ (seat g b (turnSky u)).t := by
  simpa only [cross_away, awayPass_radius, neg_le] using ht

theorem OK.air (h : OK g b u) (hg : Course.Basic n p g) : Air n p g b u := ⟨hg, h⟩

namespace Air
variable (U : Air n p g b u)
include U

theorem deck : Deck n p g b (sp u.1) := ⟨U.toBasic, U.track⟩

theorem cast : Cast n p g b (turnSky u) := by
  refine ⟨?_, by simpa using U.ne⟩
  simpa using U.deck

theorem start : Start n p g b (turnSky u) := U.cast.start

theorem vertex_r : rpos u.1 < 0.11 := by simpa [rpos] using U.start.small_launch

variable [BasinAPI]

theorem before (hr : r ∈ collar) : cross g b b u r < u.t := by
  rw [cross_home, neg_lt]
  exact U.start.lt_pass hr

theorem homeGoes (ht : cross g b b u radius ≤ t) : goes g b (turnSky u) (-t) :=
  U.start.home_iff.mpr (by simpa only [cross_home, neg_le] using ht)

variable [ChangeAPI]

theorem enterGoes (ht : cross g b d u radius ≤ t) : goes g d (bud g b d u) (-t) := by
  rcases side d b with rfl | rfl
  · rw [bud_wall]; exact U.homeGoes ht
  · rw [bud_seat]; exact U.start.away_goes (reached ht)

theorem passed (d) (hr : r ∈ collar) :
    Passed g d (bud g b d u) r (-cross g b d u r) := by
  rcases side d b with rfl | rfl
  · rw [bud_wall, cross_home, neg_neg]; exact U.start.crossed hr
  · rw [bud_seat, cross_away, neg_neg]; exact U.start.away_crossed hr

theorem throughBud (ht : cross g b d u radius ≤ t) :
    (turnSky (bud g b d u)).ThroughTo (gout d g) disk t := by
  simpa using (in_out g d).throughTo (U.enterGoes ht)

theorem germ (ht : cross g b d u radius ≤ t) :
    sky g b d u =ᶠ[𝓝 t] (turnSky (bud g b d u)).atTime (gout d g) := by
  have h := (U.enterGoes ht).livesTo.eventually
  filter_upwards [(tendsto_const_nhds.prodMk_nhds continuousAt_id.neg).eventually h]
    with s hs
  rw [sky_bud]
  simpa using! ((in_out g d).atTime hs).symm

theorem sky_eq (ht : cross g b d u radius ≤ t) :
    sky g b d u t = (turnSky (bud g b d u)).atTime (gout d g) t :=
  (U.germ ht).self_of_nhds

theorem sky_home_eq (ht : cross g b b u radius ≤ t) :
    sky g b b u t = u.atTime (gout b g) t := by
  rw [U.sky_eq ht, bud_wall, turnSky_twice]

theorem sky_home_through (ht : cross g b b u radius ≤ t) :
    u.ThroughTo (gout b g) disk t := by simpa [bud_wall] using U.throughBud ht

theorem anti (d) : StrictAntiOn (cross g b d u) collar := by
  intro r hr s hs h
  rw [← neg_lt_neg_iff, ← (U.passed d hs).lt (U.passed d hr).run, (U.passed d hr).rad]
  exact h

theorem rim_le (d) (hr : r ∈ collar) : cross g b d u radius ≤ cross g b d u r :=
  (U.anti d).antitoneOn hr radius_mem hr.2

theorem across (d) (hr : r ∈ collar) :
    turnSky (sky g b (!d) u (cross g b (!d) u (invR r))) =
      acrossSky g d (turnSky (sky g b d u (cross g b d u r))) := by
  rcases side d b with rfl | rfl
  · rw [sky_away, sky_home, cross_away, cross_home, neg_neg, neg_neg, turnSky_twice, turnSky_twice,
      U.start.matching (invR_mem hr), invR_invR]
  · rw [Bool.not_not, sky_home, sky_away, cross_away, cross_home, neg_neg, neg_neg,
      turnSky_twice, turnSky_twice, U.start.matching hr]
    exact (U.across_twice (U.start.at_collar (invR_mem hr))).symm

end Air

theorem sky_rpos :
    rad (sp (sky g b d u t).1) = rpos (home g d (bud g b d u) (-t)).1 := by
  rw [sky_bud, turnSky_fst, sp_taus, rpos]

/-! ## Finite times: strong comparison -/

def viz (g : Fabric) (b d : Bool) (x : Sky × ℝ) := sky g b d x.1 x.2

def cut (g : Fabric) (b d : Bool) (x : Sky × ℝ) := cross g b d x.1 x.2

namespace Strong
variable [BasinAPI] [ChangeAPI] {f : Hy Fabric} {k} (H : Strong k f g)
  (U : Air n p g b u)
include H U

theorem skyC (ht : cross g b d u radius ≤ t) :
    TendsCAt k uf (fun _ => viz f b d) (viz g b d) (u, t) := by
  have ch : ContDiffAt ℝ k (fun x : Sky × ℝ => (turnSky x.1, -x.2)) (u, t) :=
    ((cd_turn.comp contDiff_fst).prodMk contDiff_snd.neg).contDiffAt
  unfold viz
  rcases side d b with rfl | rfl
  · simp only [sky_home]
    exact (ch.tendsCAt.andThen (H.homeC (U.homeGoes ht))).andThen
      cd_turn.contDiffAt.tendsCAt
  · simp only [sky_away]
    exact (ch.tendsCAt.andThen (H.awayC U.start (reached ht))).andThen
      cd_turn.contDiffAt.tendsCAt

theorem crossC (d) (hr : r ∈ collar) :
    TendsCAt k uf (fun _ => cut f b d) (cut g b d) (u, r) := by
  have ch : ContDiffAt ℝ k (fun x : Sky × ℝ => (turnSky x.1, x.2)) (u, r) :=
    ((cd_turn.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  unfold cut
  rcases side d b with rfl | rfl
  · simp only [cross_home]
    exact (ch.tendsCAt.andThen (H.passC U.start hr)).neg
  · simp only [cross_away]
    exact (ch.tendsCAt.andThen (H.awayPassC U.start hr)).neg

end Strong

/-! ## Contact -/

theorem through_pair [BasinAPI] [ChangeAPI]
    {x} {u : ℝ → Sky} {t : ℝ → ℝ} (H : Air n p g b (u x))
    (hx : cross g b d (u x) radius ≤ t x)
    {v} (hu : HasDerivAt u v x) (ht : DifferentiableAt ℝ t x)
    {w} (hw : HasDerivAt (fun a => (sky g b d (u a) (t a)).1) w x) :
    (sky g b d (u x) (t x)).cov (gout d g) ⬝ᵥ w =
      (if d = b then 1 else -1) * ((u x).cov (gout b g) ⬝ᵥ v.1) := by
  have hv : HasDerivAt (fun a => turnSky (u a)) (turnSky v) x :=
    turnL.hasFDerivAt.comp_hasDerivAt x hu
  have hy : HasDerivAt (fun a => taus (sky g b d (u a) (t a)).1) (taus w) x :=
    tausCLM.hasFDerivAt.comp_hasDerivAt x hw
  have h0 := (in_out g b).dot (u := turnSky (u x)) H.start.run.start.1 (turnSky v).1
  rw [turnSky_twice, turnSky_fst, taus_taus] at h0
  rw [h0]
  rcases side d b with rfl | rfl
  · have hr := (H.homeGoes hx).livesTo
    simp only [sky_home, turnSky_fst, taus_taus] at hy
    rw [sky_home, home, ← taus_taus w, (in_out g _).dot hr.finish.1]
    simpa using! congrArg Neg.neg (rayPairing (u := fun a => turnSky (u a))
        (t := fun a => -(t a)) hr hv ht.neg hy)
  · have hr := (H.start.away_goes (reached hx)).livesTo
    simp only [sky_away, turnSky_fst, taus_taus] at hy
    rw [sky_away, away, ← taus_taus w, (in_out g _).dot hr.finish.1]
    simpa using! congrArg Neg.neg
      (H.start.pairing (u := fun a => turnSky (u a))
        (t := fun a => -(t a)) (reached hx) hv ht.neg hy)

theorem curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    ∃ c, c 0 = x ∧ HasDerivAt c v (0:ℝ) :=
  ⟨fun t => x + t • v, by simp, by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x⟩

namespace Air
variable [BasinAPI] [ChangeAPI]
variable (U : Air n p g b u)
include U

theorem cd_viz (ht : cross g b d u radius ≤ t) :
    ContDiffAt ℝ 2 (viz g b d) (u, t) :=
  (U.static.skyC U ht).contDiffAt.of_le (by decide)

theorem cd_cut (d) (hr : r ∈ collar) :
    ContDiffAt ℝ 2 (cut g b d) (u, r) :=
  (U.static.crossC U d hr).contDiffAt.of_le (by decide)

theorem diff_viz (ht : cross g b d u radius ≤ t) :
    DifferentiableAt ℝ (viz g b d) (u, t) :=
  (U.cd_viz ht).differentiableAt (by decide)

theorem dot (ht : cross g b d u radius ≤ t) (v : Sky × ℝ) :
    (sky g b d u t).cov (gout d g) ⬝ᵥ
      (fderiv ℝ (viz g b d) (u, t) v).1 =
    (if d = b then 1 else -1) * (u.cov (gout b g) ⬝ᵥ v.1.1) := by
  obtain ⟨a, rfl, ha⟩ := curve u v.1
  obtain ⟨c, rfl, hc⟩ := curve t v.2
  exact through_pair U ht ha hc.differentiableAt
    (((U.diff_viz ht).hasFDerivAt.comp_hasDerivAt 0 (ha.prodMk hc)).leftPartD)

end Air

/-! ## Vertical derivative -/

def beamD (g : Fabric) (b d : Bool) (u : Sky) (t : ℝ) (w : V 3) :=
  sp (fderiv ℝ (viz g b d) (u, t) ((0, w), 0)).1

namespace Air
variable [BasinAPI] [ChangeAPI]
variable (U : Air n p g b u)
include U

theorem via (ht : cross g b d u radius ≤ t)
    {F : V 3 → V 3} {D : V 3 →L[ℝ] V 3} (hf : HasFDerivAt F D (-u.2))
    (he : ∀ v, sp (sky g b d (u.1, v) t).1 = F (-v)) (w) :
    beamD g b d u t w = D (-w) := by
  have hi := hasFDerivAt_id u.2 (𝕜 := ℝ)
  have hie := ((hasFDerivAt_const u.1 _).prodMk hi).prodMk (hasFDerivAt_const t _)
  have hl := (spCLM 3).hasFDerivAt.comp _ (HasFDerivAt.comp
    (f := fun v => ((u.1, v), t)) u.2 (U.diff_viz ht).hasFDerivAt.fst hie)
  have hr := hf.comp _ hi.neg
  exact DFunLike.congr_fun (hl.unique
    (hr.congr_of_eventuallyEq (Eventually.of_forall he))) w

theorem awayD (ht : cross g b (!b) u radius ≤ t) (w) :
    beamD g b (!b) u t w =
      fderiv ℝ (outPos g b (turnSky u).1 (-t)) (turnSky u).2 (-w) :=
  U.via ht ((U.cast.cd_outPos (reached ht)).differentiableAt (by decide)).hasFDerivAt
    (fun v => by rw [sky_away, turnSky_fst, sp_taus]; rfl) w

theorem homeD (ht : cross g b b u radius ≤ t) (w) :
    beamD g b b u t w =
      (phaseD (ray (shrink b g)) (turnSky u).t (turnSky u).phase (-t) (0, -w)).1 := by
  have h := ((cd_ray (U.homeGoes ht).lives).differentiableAt one_ne_zero).hasFDerivAt.fst
  refine U.via ht (Cast.slice h) ?_ w
  intro v
  rw [sky_home, turnSky_fst, sp_taus]
  exact congrArg Prod.fst (Sky.phase_atTime _ (turnSky (u.1, v)) _)

theorem not_blind (ht : cross g b d u radius ≤ t)
    (hne : d = b → t ≠ u.t) {w} (hw : beamD g b d u t w = 0) :
    ∃ r : ℝ, w = r • u.2 := by
  suffices ∃ r : ℝ, -w = r • (turnSky u).2 by simpa using this
  rcases side d b with rfl | rfl
  · rw [U.homeD ht] at hw
    exact U.cast.home_ker (U.homeGoes ht) (by simpa using hne rfl) hw
  · rw [U.awayD ht] at hw
    exact U.cast.away_ker (reached ht) hw

theorem lens (ht : cross g b b u radius ≤ t) (hne : t ≠ u.t) :
    Lens (gout b g) u.t u.phase t := by
  intro w horth hw
  have he : beamD g b b u t w = 0 := by
    rw [U.homeD ht, turnSky_phase, turnSky_t]
    rw [show ((0, -w) : Phase) = turnP (0, w) from rfl,
      (out_in g b).rayD (U.sky_home_through ht).lives _, turnP_fst, hw]
  obtain ⟨r, rfl⟩ := U.not_blind ht (fun _ => hne) he
  change u.2 ⬝ᵥ _ = _ at horth
  rw [dotProduct_smul, ← rad_sq, smul_eq_mul] at horth
  rw [eq_zero_of_ne_zero_of_mul_right_eq_zero (pow_ne_zero 2 (rad_pos_iff.mpr U.ne).ne') horth,
    zero_smul]

end Air

/-! ## Profile -/

namespace Air
variable [BasinAPI] [ChangeAPI]
variable (U : Air n p g b u)
include U

theorem deriv_sky (ht : cross g b d u radius ≤ t) :
    HasDerivAt (sky g b d u) ((sky g b d u t).rayGen (gout d g)) t := by
  rw [U.sky_eq ht]
  exact (U.throughBud ht).livesTo.deriv.congr_of_eventuallyEq (U.germ ht)

theorem point (ht : cross g b d u radius ≤ t) : At g b d u t where
  rad_le := by rw [U.sky_eq ht]; exact (U.throughBud ht).finish
  ne := by rw [U.sky_eq ht]; exact (U.throughBud ht).livesTo.finish.2
  through hs := by
    rw [U.sky_eq ht]
    exact (U.throughBud ht).changeStart (U.throughBud hs)
  atTime hs := by
    rw [U.sky_eq ht, U.sky_eq hs]
    exact (U.throughBud ht).livesTo.comp (U.throughBud hs).livesTo
  hasDerivAt := U.deriv_sky ht
  event_deriv := (U.deriv_sky ht).leftPartD.deriv
  cd := U.cd_viz ht
  contact := U.dot ht
  lens hne w hw := U.not_blind ht hne (by
    unfold beamD viz
    rw [hw]
    rfl)
  rad_le_iff hr := by rw [sky_rpos, (U.passed d hr).le (U.enterGoes ht).livesTo, neg_le_neg_iff]
  rad_lt_iff hr := by rw [sky_rpos, (U.passed d hr).lt (U.enterGoes ht).livesTo, neg_lt_neg_iff]
  rad_eq_iff hr := by rw [sky_rpos, (U.passed d hr).eq (U.enterGoes ht).livesTo, neg_inj, eq_comm]

theorem crosses (d) (hr : r ∈ collar) : Crosses g b d u r where
  ge := U.rim_le d hr
  rad_eq := by rw [sky_rpos, (U.passed d hr).rad]
  transverse := by
    simp only [sky_rpos]
    rw [deriv_comp_neg (fun t => rpos (home g d (bud g b d u) t).1), neg_lt_zero]
    exact (U.passed d hr).transverse
  cd := U.cd_cut d hr
  across := U.across d hr
  put_eq := by
    rw [putAt, putAt, ← turnSky_fst, ← turnSky_fst, U.across d hr]
    apply (swap_into_near d _).self_of_nhds.symm
    rw [rpos, turnSky_fst, sp_taus, sky_rpos, (U.passed d hr).rad]
    exact hr

theorem profile : Profile g b u where
  nonzero := U.ne
  before := U.before
  point _ := U.point
  crosses d := U.crosses d
  anti := U.anti
  vertex := sky_vertex
  home := U.sky_home_eq
  through ht := U.sky_home_through ht
  lens := U.lens
  outgoing ht := by
    rw [sky_rpos, bud_wall]
    exact U.small_of_gap (U.start.past_inside (neg_le_neg ht)).le

theorem higher (j : ℕ) (hc : IsCd (j+1 : ℕ) g) (d) :
    (∀ t ≥ cross g b d u radius, ContDiffAt ℝ j (viz g b d) (u, t)) ∧
    (∀ r ∈ ringSet, ContDiffAt ℝ j (cut g b d) (u, r)) := by
  cases j with
  | zero =>
    exact ⟨fun t ht => (U.cd_viz ht).of_le (by decide),
      fun r hr => (U.cd_cut d hr).of_le (by decide)⟩
  | succ j =>
    have H := U.strong (by omega) hc
    exact ⟨fun t ht => (H.skyC U ht).contDiffAt,
      fun r hr => (H.crossC U d hr).contDiffAt⟩

end Air

/-! ## Long derivatives -/

namespace Calm
variable {k} {f : Hy Fabric} (H : Calm k n p f g)
include H
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI]

omit [LensAPI] [LabelAPI] [RayAPI] [TransferAPI] [GentleTransferAPI] in
theorem cross_near (U : Air n p g b u) {v : Hy Sky} (hv : Near (𝓝 u) v)
    (d) (hr : r ∈ collar) :
    Near (𝓝 (cross g b d u r)) (cross f b d v r) :=
  by
    have hx := (H.strong.crossC U d hr).near (hv.prodMk (Near.const r))
    exact hx

theorem air (U : Air n p g b u) {v : Hy Sky} (hv : Near (𝓝 u) v) :
    Ev (Air n p f b v) := by
  filter_upwards [H.matching.target, H.track U.track hv.sky_phase.fst,
    hv.snd.ev_ne (Near.const _) U.ne] with i h hr hn
  exact ⟨h, hr, hn⟩

theorem beam_long [GentleHighAPI] (U : Air n p g b u) {v : Hy Sky} (hv : Near (𝓝 u) v)
    {w} {w' : Hy (V 3)} (hw : ∀ r : ℝ, w ≠ r • u.2) (hw' : Near (𝓝 w) w')
    (d) {t : Hy ℝ} (ht : Near atTop t) :
    Near atTop (Real.exp (cap n * t) * ‖beamD f b d v t w'‖) := by
  have hu := hv.map_nhds (cd_turn (k := 1)).continuous.continuousAt
  have hn : ∀ r : ℝ, -w ≠ r • (turnSky u).2 := by simpa using hw
  have hs := ht.map tendsto_neg_atTop_atBot
  have hr := (H.cross_near U hv d radius_mem).tendsto
  have hic : Ev (cross f b d v radius ≤ t) :=
    (ht.tendsto.atTop_add hr.neg).eventually (eventually_ge_atTop 0) |>.mono
      fun _ h => sub_nonneg.mp h
  rcases side d b with rfl | rfl
  · refine (H.slow_home U.cast hu hn hw'.neg hs).congr ?_
    filter_upwards [H.air U hv, hic] with i h hi
    rw [h.homeD hi, neg_neg]
  · refine (H.slow_away U.cast hu hn hw'.neg hs).congr ?_
    filter_upwards [H.air U hv, hic] with i h hi
    rw [h.awayD hi, neg_neg]

theorem slow [GentleHighAPI] (h : OK g b u) {v : Hy Sky} (hv : Near (𝓝 u) v)
    {w} {w' : Hy (V 3)} (hw : ∀ r : ℝ, w ≠ r • u.2) (hw' : Near (𝓝 w) w')
    (d) (t : Hy ℝ) (ht : Near atTop t) :
    Near atTop (Real.exp (cap n * t) *
      ‖(fderiv ℝ (viz f b d) (v, t) ((0, w'), 0)).1‖) :=
  tendsto_atTop_mono (fun _ => mul_le_mul_of_nonneg_left (norm_sp_le _) (Real.exp_pos _).le)
    (H.beam_long (h.air H.basic) hv hw hw' d ht)

end Calm

/-! ## Agreement under germ changes -/

variable {g' : Fabric}

theorem gout_germ {z} (he : g =ᶠ[𝓝 (putAt b z)] g') :
    gout b g =ᶠ[𝓝 z] gout b g' := by
  filter_upwards [((contDiff_putAt b).continuous.tendsto z).eventually he] with y h
  simp only [gout, met, h]

theorem across_germ (he : g =ᶠ[𝓝 (putAt b u.1)] g') :
    acrossSky g b (turnSky u) = acrossSky g' b (turnSky u) := by
  have h : shrink b g (turnSky u).1 = shrink b g' (turnSky u).1 := by
    rw [(in_out g b).eqn, (in_out g' b).eqn, turnSky_fst, taus_taus, (gout_germ he).self_of_nhds]
  simp only [acrossSky, Change.push, h]

namespace Profile
variable (H : Profile g b u) (H' : Profile g' b u)
include H

theorem phase_ray {t} (hs : cross g b d u radius ≤ s) (ht : cross g b d u radius ≤ t) :
    ray (gout d g) s (sky g b d u s).phase t = (sky g b d u t).phase := by
  have e := congrArg Sky.phase ((H.point d hs).atTime ht)
  rwa [Sky.phase_atTime, sky_t] at e

theorem cross_in {R S} (hR : R ∈ collar) (h : cross g b d u enter ≤ S)
    {r} (hr : r ∈ Icc enter R) : cross g b d u r ∈ Icc (cross g b d u R) S :=
  let h' : r ∈ collar := ⟨hr.1, hr.2.trans hR.2⟩
  ⟨(H.anti d).antitoneOn h' hR hr.2, ((H.anti d).antitoneOn enter_mem h' hr.1).trans h⟩

include H'

theorem keep_branch {R S} (hR : R ∈ collar) (h : cross g b d u enter ≤ S)
    (he : ∀ t ∈ Icc (cross g b d u R) S, g =ᶠ[𝓝 (putAt d (sky g b d u t).1)] g')
    (hs : s ∈ Icc (cross g b d u R) S)
    (hs' : cross g' b d u radius ≤ s) (hy : sky g b d u s = sky g' b d u s) :
    (∀ r ∈ Icc enter R, cross g b d u r = cross g' b d u r) ∧
    (∀ t ∈ Icc (cross g b d u R) S, sky g b d u t = sky g' b d u t) := by
  have ha := (H.crosses d hR).ge
  have agree (t) (ht : t ∈ Icc (cross g b d u R) S) (ht' : cross g' b d u radius ≤ t) :
      sky g b d u t = sky g' b d u t := by
    have hs0 := ha.trans hs.1
    have hg : Through (gout d g) {z | gout d g' =ᶠ[𝓝 z] gout d g} s (sky g b d u s).phase t := by
      refine ⟨((H.point d hs0).through (ha.trans ht.1)).lives, fun v hv => ?_⟩
      have hv' := uIcc_subset_Icc hs ht hv
      rw [H.phase_ray hs0 (ha.trans hv'.1)]
      have e := (sky g b d u v).tx_phase
      rw [sky_t] at e
      rw [e]
      exact (gout_germ (he v hv')).symm
    refine Sky.ext_t (by simp) ?_
    rw [← H.phase_ray hs0 (ha.trans ht.1), ← (hg.congr (fun _ hz => hz)).2, hy, H'.phase_ray hs' ht']
  have h0 : cross g' b d u radius ≤ cross g b d u R := by
    by_contra! hlt
    have hw := (H.point d (ha.trans hlt.le)).rad_lt_iff hR |>.mpr hlt
    rw [agree _ ⟨hlt.le, hs'.trans hs.2⟩ le_rfl, (H'.crosses d radius_mem).rad_eq] at hw
    exact hw.not_ge hR.2
  refine ⟨fun r hr => ?_, fun t ht => agree t ht (h0.trans ht.1)⟩
  have hr' : r ∈ collar := ⟨hr.1, hr.2.trans hR.2⟩
  have ht := H.cross_in hR h hr
  apply Eq.symm
  apply ((H'.point d (h0.trans ht.1)).rad_eq_iff hr').mp
  rw [← agree _ ht (h0.trans ht.1)]
  exact (H.crosses d hr').rad_eq

theorem keep {R : ℝ} (hR : R ∈ Icc 0.125 radius)
    {S : ℝ} (hs : u.t ≤ S) (hc : cross g b (!b) u enter ≤ S)
    (he : ∀ d, ∀ t ∈ Icc (cross g b d u R) S,
      g =ᶠ[𝓝 (putAt d (sky g b d u t).1)] g') (d) :
    (∀ r ∈ Icc enter R, cross g b d u r = cross g' b d u r) ∧
    (∀ t ∈ Icc (cross g b d u R) S, sky g b d u t = sky g' b d u t) := by
  have hr : R ∈ collar := ⟨(enter_range.2.le.trans (by norm_num)).trans hR.1, hR.2⟩
  have hhome := (H.before enter_mem).le.trans hs
  have hg := H.keep_branch H' hr hhome (he b) ⟨(H.before hr).le, hs⟩
    (H'.before radius_mem).le (H.vertex.trans H'.vertex.symm)
  rcases side d b with rfl | rfl
  · exact hg
  have hm : 0.125 ∈ Icc enter R := ⟨enter_range.2.le.trans (by norm_num), hR.1⟩
  have hm' : 0.125 ∈ collar := ⟨hm.1, hm.2.trans hR.2⟩
  have hem : invR 0.125 = 0.125 := by norm_num [invR]
  have htx := H.cross_in hr hhome hm
  have em : sky g b (!b) u (cross g b (!b) u (invR 0.125)) =
      sky g' b (!b) u (cross g' b (!b) u (invR 0.125)) := by
    apply (Function.Involutive.injective turnSky_twice)
    rw [(H.crosses b hm').across, (H'.crosses b hm').across,
      across_germ (he b _ htx), hg.2 _ htx, hg.1 _ hm]
  rw [hem] at em
  have et := congrArg Sky.t em
  simp only [sky_t] at et
  refine H.keep_branch H' hr hc (he _) (H.cross_in hr hc hm) ?_ ?_
  · rw [et]; exact (H'.crosses _ hm').ge
  · rw [em, et]

end Profile
end Flight
end PRS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
