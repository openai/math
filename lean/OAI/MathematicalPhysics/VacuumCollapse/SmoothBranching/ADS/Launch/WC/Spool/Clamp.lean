module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Inking
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepDiracAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc
import Mathlib.Analysis.ODE.ExistUnique
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# The PEC step: clamping the lifted trial

Given trial metric g through a (short) open time interval, centered on
the initial slice, form a single PEC problem over all times. The warp
brings times back into this interval. Use it for all trial fields;
include an adjustment of the temporal gauge, to preserve the temporal
scale equation in spite of warping. This adjustment vanishes for
the empty trial. The boundary gap survives, and compatibility gives
the corner. Force is the clamped trial's residual times a given
scalar, which we'll use to select regions of genuine vacuum or of
literal agreement with the trial.

First we study the standard problem.
We check that we can run PEC, assuming threading. Given the run, the
scale of our PEC solution is *exactly* right. This lets us read out
the metric equation directly in regions with full CEFE. We package
the region criteria that will be used with various choices of the
scalar cutoff.

Then we prove quantitative estimates, existence and continuity. The
criterion `Basis` takes estimates on a short input and produces
a solution with controlled output (`delivered`, `cost_empty`,
`twin`). `Saving` sharpens the cost. `Delivered.tends` provides
ordinary parameter continuity in smooth topology under the delivery criteria.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Spool

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Ultra Canvas Sweep Sweep.Gauge CEFE Cartan
open scoped ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

-- Internal development over fixed upstream APIs

set_option linter.unusedSectionVars false

section Standard

/-! ## Scheduling -/

structure Schedule where
  warp : ℝ → ℝ
  mix : V 4 → ℝ

structure Scheduled (T : ℝ) (s : Schedule) : Prop where
  warp : ContDiff ℝ ∞ s.warp
  mix : ContDiff ℝ ∞ s.mix
  short (t : ℝ) : |s.warp t| < T
  same {t : ℝ} : |t| < 0.78 * T → s.warp t = t
  zero {t : ℝ} : T < |t| → s.warp t = 0

def fold (s : Schedule) (p : V 4) := tx (s.warp (p 0)) (sp p)
def brakeGain (s : Schedule) (p : V 4) := 1 - deriv s.warp (p 0)

variable [Canvas.API] [EmptyAPI] [CoreAPI] [SheetAPI] [LiftAPI] [WallFrameAPI]
variable [TransformAPI] [StateAPI] [PlateAPI] [InkAPI] [InitialAPI]
variable {T : ℝ} {s : Schedule} {p q : V 4}

lemma sp_fold (s : Schedule) (p : V 4) : sp (fold s p) = sp p := sp_tx ..

lemma fold_wall (hp : p ∈ drum.wall) (s) : fold s p ∈ drum.wall :=
  wall_after hp (sp_fold ..)

namespace Scheduled
open SmoothBranching.Extensions

variable (h : Scheduled T s)
include h

lemma pos : 0 < T := (abs_nonneg _).trans_lt (h.short 0)

lemma slack : 0.78 * T < T := by linarith [h.pos]

lemma bottom (x : V 3) : |(tx 0 x) 0| < 0.78 * T := by
  rw [tx_zero, abs_zero]; linarith [h.pos]

lemma folds (hp : p ∈ tube) : InBox T (fold s p) :=
  ⟨by rw [fold, tx_zero]; exact h.short _, tube_after hp (sp_fold ..)⟩

lemma cd_fold : ContDiff ℝ ∞ (fold s) :=
  (h.warp.comp tick.contDiff).tx contDiff_sp

lemma cd_gain : ContDiff ℝ ∞ (brakeGain s) :=
  contDiff_const.sub ((ContDiff.deriv' h.warp).comp tick.contDiff)

lemma same_fold (hp : |p 0| < 0.78 * T) : fold s p = p := by
  rw [fold, h.same hp, tx_sp]

lemma same_gain (hp : |p 0| < 0.78 * T) : brakeGain s p = 0 := by
  have e : s.warp =ᶠ[𝓝 (p 0)] id :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds hp)).mono fun _ => h.same
  rw [brakeGain, e.deriv_eq, deriv_id, sub_self]

lemma out_fold (hp : T < |p 0|) : fold s p = tx 0 (sp p) := by
  rw [fold, h.zero hp]

lemma out_gain (hp : T < |p 0|) : brakeGain s p = 1 := by
  have e : s.warp =ᶠ[𝓝 (p 0)] fun _ => 0 :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ => h.zero
  rw [brakeGain, e.deriv_eq, deriv_const, sub_zero]

lemma pd_fold {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : V 4 → F}
    (hv : DifferentiableAt ℝ v (fold s p)) :
    pd 0 (v ∘ fold s) p = deriv s.warp (p 0) • pd 0 v (fold s p) := by
  have hd : DifferentiableAt ℝ (v ∘ fold s) (tx (p 0) (sp p)) := by
    rw [tx_sp]; exact hv.comp p (h.cd_fold.differentiable (by decide) p)
  have e := der_time hd
  simp only [Function.comp_apply, fold, sp_tx, tx_zero, tx_sp] at e
  exact e.unique ((der_time hv).scomp _ (h.warp.differentiable (by decide) _).hasDerivAt)

end Scheduled

/-! ## Clamped trial -/

def mount (s : Schedule) (g : Tensor) : Kit :=
  let a := knob g ∘ fold s + brakeGain s • (brake g ∘ fold s)
  let v := tape g ∘ fold s
  ⟨a, v, s.mix • nominal a v⟩

variable {g : Tensor}

lemma mount_a (s g) :
    (mount s g).a = knob g ∘ fold s + brakeGain s • (brake g ∘ fold s) := rfl

lemma mount_v (s g) : (mount s g).v = tape g ∘ fold s := rfl

lemma mount_force (s g) :
    (mount s g).force = s.mix • nominal (mount s g).a (mount s g).v := rfl

lemma resid_mount (s g) :
    ((mount s g).problem shade).resid (mount s g).v =
      (1 - s.mix) • nominal (mount s g).a (mount s g).v := by
  rw [sub_smul, one_smul, resid_eq, mount_force]

lemma legs_congr {a a' : V 4 → TAlg} {v v' : Stream} (ha : a p = a' q) (hv : v p = v' q) :
    legsField a v p = legsField a' v' q :=
  congrArg₂ State.cof hv ha

lemma read_congr {a a' : V 4 → TAlg} {v v' : Stream} (ha : a p = a' q) (hv : v p = v' q) :
    readout a v p = readout a' v' q :=
  congrArg (pull (eta 4)) (legs_congr ha hv)

lemma nominal_congr {a a' : V 4 → TAlg} {v v' : Stream}
    (ha : a =ᶠ[𝓝 p] a') (hv : v =ᶠ[𝓝 p] v') :
    nominal a v p = nominal a' v' p := by
  rw [nominal, nominal]
  refine Problem.resid_congr hv.eq_of_nhds ?_ ha.eq_of_nhds ?_ rfl rfl <;>
    ext i : 1 <;> simp only [slowParts, parts, pd, ha.fderiv_eq, hv.fderiv_eq]

lemma hood_time {r : ℝ} (hp : |p 0| < r) :
    ∀ᶠ q in 𝓝 p, |q 0| < r :=
  (continuous_apply _).abs.continuousAt.eventually (gt_mem_nhds hp)

namespace Scheduled

variable (h : Scheduled T s)
include h

lemma same_a (hp : |p 0| < 0.78 * T) : (mount s g).a p = knob g p := by
  rw [mount_a, Pi.add_apply, Pi.smul_apply', h.same_gain hp, zero_smul, add_zero,
    Function.comp_apply, h.same_fold hp]

lemma same_v (hp : |p 0| < 0.78 * T) : (mount s g).v p = tape g p := by
  rw [mount_v, Function.comp_apply, h.same_fold hp]

lemma same_nominal (hp : |p 0| < 0.78 * T) :
    nominal (mount s g).a (mount s g).v p = noise g p :=
  nominal_congr ((hood_time hp).mono fun _ => h.same_a) ((hood_time hp).mono fun _ => h.same_v)

lemma out_legs (hp : T < |p 0|) (hq : T < |q 0|) (he : sp p = sp q) :
    legsField (mount s g).a (mount s g).v p = legsField (mount s g).a (mount s g).v q := by
  rw [mount_a, mount_v]
  apply legs_congr
  · simp only [Pi.add_apply, Pi.smul_apply', Function.comp_apply, h.out_gain hp,
      h.out_gain hq, h.out_fold hp, h.out_fold hq, he]
  · simp only [Function.comp_apply, h.out_fold hp, h.out_fold hq, he]

lemma empty_a (hp : p ∈ tube) : (mount s emptyMetric).a p = knob emptyMetric p := by
  rw [mount_a, Pi.add_apply, Pi.smul_apply', Function.comp_apply, Function.comp_apply,
    brake_empty (h.folds hp).mem, smul_zero, add_zero, knob_static hp (sp_fold ..)]

lemma empty_v (hp : p ∈ tube) : (mount s emptyMetric).v p = tape emptyMetric p :=
  tape_static hp (sp_fold ..)

lemma reg_a (hg : Inked T g) (hp : p ∈ tube) : Smooth (mount s g).a p := by
  have r := h.folds hp
  have c : Smooth (fold s) p := smooth_of h.cd_fold
  rw [mount_a]
  exact ((hg.knob_reg r).comp c).add ((smooth_of h.cd_gain).smul ((hg.brake_reg r).comp c))

lemma reg_v (hg : Inked T g) (hp : p ∈ tube) : Smooth (mount s g).v p :=
  (hg.tape_reg (h.folds hp)).comp (smooth_of h.cd_fold)

end Scheduled

/-! ## PEC setup -/

private lemma gap_empty {z₀ : Shadow} {x : V 3} {u : State}
    (he : traceGap drum x z₀ u = 0) (v) :
    traceGap drum x z₀ v = traceL drum x (tail u.I.n) (v - u) := by
  have e : u.I = z₀.I := sub_eq_zero.mp (congrArg (fun s : State => s.I) he)
  rw [e, ← Shadow.normal, ← traceGap_sub, he, sub_zero]

lemma gap_static (hp : p ∈ drum.wall) (e : sp q = sp p) (v) :
    traceGap drum (sp q) (shade q) v = traceGap drum (sp p) (shade p) v := by
  have hm := drum.wall_subset_tube hp
  have hq := wall_after hp e
  rw [gap_empty (inked_empty.trace (inBox_some (tube_after hm e)) hq),
    gap_empty (inked_empty.trace (inBox_some hm) hp), tape_static hm e, e]

/-- Key condition: trial remains threaded under clamping. -/
structure Mounted (T : ℝ) (s : Schedule) (g : Tensor) : Prop where
  sched : Scheduled T s
  inked : Inked T g
  strong (p : V 4) : p ∈ tube → Thread (legsField (mount s g).a (mount s g).v p) 0

namespace Mounted
variable (h : Mounted T s g)
include h

lemma smooth_force (hp : p ∈ tube) : Smooth (mount s g).force p := by
  rw [mount_force]
  exact (smooth_of h.sched.mix).smul
    (smooth_nominal (h.sched.reg_a h.inked hp) (h.sched.reg_v h.inked hp) (h.strong p hp))

lemma gap (hp : p ∈ drum.wall) :
    traceGap drum (sp p) (shade p) ((mount s g).v p) = 0 := by
  rw [← gap_static hp (sp_fold s p), mount_v]
  exact h.inked.trace (h.sched.folds (drum.wall_subset_tube hp)) (fold_wall hp s)

lemma plate (hp : p ∈ tube) :
    (onPlate (mount s g).a).Valid drum ∞ p := by
  refine onPlate_valid hp (h.sched.reg_a h.inked hp) (fun hw => ?_)
  have hm := h.sched.folds hp
  have hw' := fold_wall hw s
  rw [mount_a, Pi.add_apply, Pi.smul_apply', Function.comp_apply, Function.comp_apply,
    h.inked.brake_wall hm hw', smul_zero, add_zero, h.inked.knob_shade hm hw',
    shade_time hw', shade_time hw, knob_static hp (sp_fold ..)]

lemma unforced (hp : p ∈ tube) :
    ((onPlate (mount s g).a).problem drum).Valid drum p :=
  valid_problem (by decide) (h.plate hp)

lemma tang_nominal (hp : p ∈ drum.wall) :
    tangTr drum (sp p) (nominal (mount s g).a (mount s g).v p).tr = 0 :=
  Problem.tangTr_resid (P := (onPlate (mount s g).a).problem drum) hp
    (eventually_mem_nhdsWithin.mono fun _ hw =>
      h.unforced (drum.wall_subset_tube hw))
    (h.sched.reg_v h.inked (drum.wall_subset_tube hp)).diff
    (eventually_mem_nhdsWithin.mono fun _ => h.gap)

lemma tang_force (hp : p ∈ drum.wall) :
    tangTr drum (sp p) ((mount s g).force p).tr = 0 := by
  rw [mount_force, Pi.smul_apply']
  change tangTrL _ _ (s.mix p • (nominal _ _ p).tr) = _
  rw [map_smul, tangTrL_apply, h.tang_nominal hp, smul_zero]

end Mounted

lemma nice_of {k : Kit} (hu : ((onPlate k.a).problem drum).Valid drum p)
    (hs : p ∈ drum.wall → Smooth shade p)
    (hf : Smooth k.force p)
    (ht : p ∈ drum.wall → tangTr drum (sp p) (k.force p).tr = 0) :
    (k.problem shade).Nice drum p := by
  have hr (τ) : Smooth (k.problem shade).force (p, τ) :=
    hf.comp (f := Prod.fst) (smooth_of contDiff_fst)
  exact {
    allows := hu.allows
    cd_a := hu.cd_a
    cd_force := fun τ => (hr τ).cd.of_le (by decide)
    cd_shadow := hu.cd_shadow
    wallLaw := fun hw => ⟨(hu.wallLaw hw).law, (hu.wallLaw hw).time, ht hw⟩
    smooth_force := hr
    smooth_wall := hs }

lemma smooth_shade (hw : p ∈ drum.wall) : Smooth shade p :=
  ((tint_empty_valid (drum.wall_subset_tube hw)).reg_H hw).mono fun _ h => cd_shadow h

lemma flat_force {a : V 4 → ℝ} {u : Stream}
    (ha : ContDiff ℝ ∞ a) (hu : FlatAt u p) : FlatAt (a • u) p := by
  have e := (Agree.refl ha.contDiffAt).prodMk hu.agree
  refine (e.post (contDiffAt_id.fst.smul contDiffAt_id.snd)).flat_left ?_
  exact FlatAt.zero.congr (Eventually.of_forall fun x => (smul_zero (a x)).symm)

lemma corner_of {k : Kit} (hv : ∀ p ∈ tube, Smooth k.v p)
    (hg : ∀ p ∈ drum.wall, traceGap drum (sp p) (shade p) (k.v p) = 0)
    {x} (hx : x ∈ drum.rim) (hr : FlatAt ((k.problem shade).resid k.v) (tx 0 x)) :
    (k.problem shade).Corner drum (slice k.v) x := by
  have hp := Drum.tx_mem_wall (t := 0) |>.mpr hx
  exact ⟨k.v, (hv _ (drum.wall_subset_tube hp)).cd,
    FlatAt.zero.congr (Eventually.of_forall fun _ => (sub_self _).symm),
    hr, Problem.gap_flat hp (eventually_mem_nhdsWithin.mono hg)⟩

namespace Mounted
variable (h : Mounted T s g)
include h

lemma ready : Ready shade (mount s g) where
  nice _ hp := nice_of (h.unforced hp) smooth_shade (h.smooth_force hp) h.tang_force
  gauge _ := h.sched.reg_a h.inked
  trial _ := h.sched.reg_v h.inked
  gap _ := h.gap
  corner x hx := by
    refine corner_of (fun _ => h.sched.reg_v h.inked) (fun _ => h.gap) hx ?_
    rw [resid_mount]
    have hp := in_bottom (drum.rim_subset_base hx) h.sched.pos
    exact flat_force (contDiff_const.sub h.sched.mix)
      ((h.inked.wall_noise hp (Drum.tx_mem_wall.mpr hx)).congr
        ((hood_time (h.sched.bottom x)).mono fun _ ht => (h.sched.same_nominal ht).symm))

lemma read (hp : InBox (0.78 * T) p) :
    readout (mount s g).a (mount s g).v p = g p :=
  (read_congr (h.sched.same_a hp.time) (h.sched.same_v hp.time)).trans
    (h.inked.read (hp.mono h.sched.slack.le))

/-! ## Recovering the scale -/

lemma spin (hp : p ∈ tube) :
    needleCL (nominal (mount s g).a (mount s g).v p) = 0 := by
  have he : needle (mount s g).v = needle (tape g) ∘ fold s := rfl
  have hs := h.sched.folds hp
  rw [needle_nominal (h.sched.reg_v h.inked hp), he,
    h.sched.pd_fold (needle_diff (h.inked.tape_reg hs)), mount_a, Pi.add_apply,
    Pi.smul_apply', TAlg.mat_add, TAlg.mat_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
  simp only [Function.comp_apply, h.inked.brake_eq hs]
  rw [eq_neg_of_add_eq_zero_left (h.inked.spin hs), brakeGain, sub_smul, one_smul]
  abel

lemma spin_force (hp : p ∈ tube) :
    needleCL ((mount s g).force p) = 0 := by
  rw [mount_force, Pi.smul_apply', map_smul, h.spin hp, smul_zero]

lemma center (hp : p ∈ tube) :
    needle (mount s g).v p 0 = z p := by
  change (ink g (fold s p)).I.Ω = _
  rw [h.inked.scale (h.sched.folds hp)]
  simp only [z, Canvas.factor, sp_fold]

end Mounted

def rotor : TAlg →L[ℝ] V 6 →L[ℝ] V 6 :=
  -((Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap.comp
      TAlg.matCL)

lemma dneedle {a : V 4 → TAlg} {v : Stream} {t x}
    (hv : Smooth v (tx t x)) (he : needleCL (nominal a v (tx t x)) = 0) :
    HasDerivAt (fun s => needle v (tx s x))
      (rotor (a (tx t x)) (needle v (tx t x))) t := by
  rw [needle_nominal hv] at he
  exact (der_time (needle_diff hv)).congr_deriv (eq_neg_of_add_eq_zero_left he)

lemma needle_eq {k : Kit} {u : Stream} (hr : Ready shade k) (hu : Run shade k 4 u)
    (hv : ∀ q ∈ tube, needleCL (nominal k.a k.v q) = 0)
    (hf : ∀ q ∈ tube, needleCL (k.force q) = 0) (hp : InBox 4 p) :
    needle u p = needle k.v p := by
  obtain ⟨C, hc⟩ := (box_compact 4).exists_bound_of_continuousOn (f := rotor ∘ k.a)
    (fun q hq => (rotor.continuous.continuousAt.comp
      (hr.gauge q hq.2).cd.continuousAt).continuousWithinAt)
  let x := sp p
  have hb {t : ℝ} (ht : t ∈ Ioo (-4) 4) : InBox 4 (tx t x) :=
    ⟨by rw [tx_zero]; exact abs_lt.mpr ht, Drum.tx_mem_tube.mpr hp.mem⟩
  rw [← tx_sp p]
  refine ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
    (f := fun t => needle u (tx t x)) (g := fun t => needle k.v (tx t x))
    (v := fun t => rotor (k.a (tx t x))) (K := C.toNNReal) ?_
    (show (0:ℝ) ∈ Ioo (-4) 4 by constructor <;> norm_num)
    ?_ ?_ (congrArg needleCL (hu.bottom _ hp.mem)) (abs_lt.mp hp.time)
  · exact fun t ht => ((rotor _).lipschitzWith.weaken (NNReal.coe_le_coe.mp
      ((hc _ ⟨(hb ht).time.le, (hb ht).mem⟩).trans (Real.le_coe_toNNReal _)))).lipschitzOnWith
  · intro t ht
    refine ⟨dneedle (hu.smooth _ (hb ht)) ?_, mem_univ _⟩
    have e := (hu.sol _ (hb ht)).eqn
    rw [resid_eq, Pi.sub_apply, sub_eq_zero] at e
    rw [e, hf _ (hb ht).mem]
  · exact fun t ht => ⟨dneedle (hr.trial _ (hb ht).mem) (hv _ (hb ht).mem), mem_univ _⟩

/-! ## From CEFE back to the metric -/

lemma tangential {v : V 4} (hv : sp p ⬝ᵥ sp v = 0) :
    drum.conormal p ⬝ᵥ v = 0 := by
  rw [Drum.conormal_dot]
  change (-(π/2)⁻¹ • sp p) ⬝ᵥ sp v = 0
  rw [smul_dotProduct, hv, smul_zero]

lemma induces_tracks (hp : p ∈ drum.wall) {u : Raw}
    (h : Gauge.Tracks drum (tintPlate emptyMetric).H p u) :
    Induces p u.metric 1 := by
  intro v w hv hw
  have ht := inBox_some (drum.wall_subset_tube hp)
  have he := inked_empty.tracks_ink ht hp
  have hvd := (tint_empty_valid ht.mem).of_le (show (1 : ℕ∞ω) ≤ ∞ from by decide)
  calc
    _ = _ := tracks_metric hvd hp h (tangential hv) (tangential hw)
    _ = _ := (tracks_metric hvd hp he (tangential hv) (tangential hw)).symm
    _ = _ := by rw [inked_empty.metric_ink ht]; exact clear_empty.normal ht hp v w hv hw

variable {k : Kit} {δ : ℝ}

def film (k : Kit) := (k.problem shade).raw (solve shade k)

lemma film_out (hp : p ∈ tube) :
    output shade k p = (film k p).metric := output_eq hp

lemma frame_Ω : (film k p).I.Ω = needle (solve shade k) p 0 := rfl

lemma Played.normal (h : Played shade k δ) (hp : InBox 4 p) :
    Normalized (output shade k) p := by
  intro hw
  rw [film_out hp.mem]
  have hs := h.run.sol _ hp
  obtain ⟨hI, hA, _⟩ := (traceGap_iff (hs.valid.wallLaw hw).time).mp (hs.bc hw)
  exact induces_tracks hw ⟨hI, hA⟩

lemma no_wall (hp : χ p < π / 2) : 𝓝[tube] p = 𝓝 p :=
  nhdsWithin_eq_nhds.mpr ((continuous_rad.comp continuous_sp).continuousAt.eventually
    (gt_mem_nhds hp) |>.mono fun _ h => h.le)

lemma film_phys (hp : p ∈ tube) (hz : (film k p).I.Ω = z p) :
    phys 1 (output shade k) p = (cap (film k)).physical p := by
  rw [Canvas.phys, Cap.physical, film_out hp, inv_pow]
  exact congrArg (fun t => (t ^ 2)⁻¹ • (film k p).metric) hz.symm

variable [Seeley.Theory] [BridgeAPI] [Propagation]

lemma Played.valid (h : Played shade k δ)
    (hz : ∀ q, InBox 4 q → (film k q).I.Ω = z q)
    (hp : InBox 4 p) (hw : whole shade k p) :
    Valid 1 ∞ (output shade k) p := by
  refine ⟨⟨h.basic hp, fun ht => ?_⟩, fun he =>
    ⟨_, one_pos, h.normal hp (by rwa [one_mul] at he)⟩⟩
  rw [one_mul] at ht
  have hc : ContDiffAt ℝ ∞ (film k) p :=
    Problem.cd_raw (h.run.smooth _ hp).cd (h.ready.gauge _ hp.mem).cd
  have he : ∀ᶠ q in 𝓝 p, Exact (film k) 1 q 0 := by
    rw [← no_wall ht]
    exact hw.mono fun _ h => h.1
  have ho : (film k p).I.Ω ≠ 0 := (hz p hp).trans_ne (z_pos ht).ne'
  have e : phys 1 (output shade k) =ᶠ[𝓝 p] (cap (film k)).physical := by
    rw [← no_wall ht]
    exact hp.hood.mono fun q hq => film_phys hq.mem (hz q hq)
  rw [Coord.ricci_congr e, one_pow, e.eq_of_nhds]
  exact (recover_vac (hc.of_le (by decide)) he ho).2

/-! ## Region criteria -/

def target (s : Schedule) (g : Tensor) : Tensor := output shade (mount s g)

structure Delivered (T : ℝ) (s : Schedule) (g : Tensor) (δ : ℝ) : Prop
    extends Mounted T s g where
  played : Played shade (mount s g) δ

namespace Delivered

variable (h : Delivered T s g δ)
include h

lemma basic (hp : InBox 3 p) : Basic 1 ∞ (target s g) p :=
  h.played.basic (hp.mono (by norm_num))

lemma normal (hp : InBox 3 p) : Normalized (target s g) p :=
  h.played.normal (hp.mono (by norm_num))

lemma center_exact (hp : InBox 4 p) :
    (film (mount s g) p).I.Ω = z p := by
  rw [frame_Ω, needle_eq h.played.ready h.played.run
    (fun _ => h.spin) (fun _ => h.spin_force) hp, h.center hp.mem]

lemma quiet (hp : InBox (0.78 * T) p) (he : Q g =ᶠ[𝓝[tube] p] 0) :
    nominal (mount s g).a (mount s g).v =ᶠ[𝓝[tube] p] 0 := by
  filter_upwards [hp.hood, eventually_eventually_nhdsWithin.mpr he] with q hq he
  rw [h.sched.same_nominal hq.time]
  exact h.inked.quiet (hq.mono h.sched.slack.le) he

lemma initial {x} (hx : x ∈ drum.base) (hs : OnShell g (tx 0 x)) :
    ((mount s g).problem shade).Initial (slice (mount s g).v) 1 x := by
  have e : slice (mount s g).v = tape g ∘ tx 0 :=
    funext fun y => h.sched.same_v (h.sched.bottom y)
  rw [e]
  exact h.inked.initial _ rfl (in_bottom hx h.sched.pos) hs

/-- Vacuum when the dependence wedge lies in regions which either
have been cut or are trial vacuum (in short times), with the bottom
constraints imposed. -/
lemma valid (hp : InBox 3 p) (hx : 0 < χ p - (1 + δ) * |p 0|)
    (he : ∀ q ∈ wedge (1 + δ) p, s.mix =ᶠ[𝓝[tube] q] 0 ∨
      (|q 0| < 0.78 * T ∧ Q g =ᶠ[𝓝[tube] q] 0))
    (hb : ∀ x, tx 0 x ∈ wedge (1 + δ) p → ∀ᶠ y in 𝓝[drum.base] x, OnShell g (tx 0 y)) :
    Valid 1 ∞ (target s g) p := by
  refine h.played.valid (fun _ => h.center_exact) (hp.mono (by norm_num))
    (h.played.recover hp hx ?_ ?_)
  · intro q hq
    rw [mount_force]
    rcases he q hq with e | ⟨ht, e⟩
    · filter_upwards [e] with r hr; rw [Pi.smul_apply', hr, Pi.zero_apply, zero_smul]; rfl
    · filter_upwards [h.quiet ⟨ht, hq.1⟩ e] with r hr
      rw [Pi.smul_apply', hr, Pi.zero_apply, smul_zero]
  · exact fun x hx => (eventually_mem_nhdsWithin.and (hb x hx)).mono fun _ he => h.initial he.1 he.2

/-- Agreement in short times inside a region of trial vacuum. -/
lemma agree_vac (hp : InBox 3 p) (ht : |p 0| < 0.78 * T)
    (hx : 0 < χ p - (1 + δ) * |p 0|)
    (he : ∀ q ∈ wedge (1 + δ) p, Q g =ᶠ[𝓝[tube] q] 0) :
    target s g p = g p := by
  have hi : InBox _ p := ⟨ht, hp.mem⟩
  refine (h.played.agree_wedge hp hx ?_).trans (h.read hi)
  intro q hq
  rw [resid_mount]
  filter_upwards [h.quiet (wedge_in hq hi h.played.speed_pos) (he q hq)] with r hr
  rw [Pi.smul_apply', hr, Pi.zero_apply, smul_zero]

/-- Agreement through the initial time interval if uncut. -/
lemma agree_short {t : ℝ} (ht : t ≤ 0.78 * T) (ht' : t ≤ 3)
    (he : ∀ q, InBox t q → s.mix q = 1) (hp : InBox t p) :
    target s g p = g p := by
  have hl : |p 0| < 4 := (hp.mono ht').time.trans (by norm_num)
  refine (h.played.agree_box hl ⟨le_rfl, hp.mem⟩ ?_).trans (h.read (hp.mono ht))
  intro q hq
  rw [resid_mount]
  filter_upwards [(box_sub hq hp.time).hood] with r hr
  rw [Pi.smul_apply', Pi.sub_apply, Pi.one_apply, he r hr, sub_self, zero_smul, Pi.zero_apply]

lemma valid_short {t : ℝ} (ht : t ≤ 0.78 * T) (ht' : t ≤ 3)
    (he : ∀ q, InBox t q → s.mix q = 1) (hp : InBox t p)
    (hv : Valid 1 ∞ g p) :
    Valid 1 ∞ (target s g) p := by
  refine ⟨⟨h.basic (hp.mono ht'), fun hw => ?_⟩, fun hw =>
    ⟨_, one_pos, h.normal (hp.mono ht') (by rwa [one_mul] at hw)⟩⟩
  have e : phys 1 (target s g) =ᶠ[𝓝 p] phys 1 g := by
    rw [one_mul] at hw
    rw [← no_wall hw]
    filter_upwards [hp.hood] with q hq
    simp only [Canvas.phys, h.agree_short ht ht' he hq]
  rw [Coord.ricci_congr e, e.eq_of_nhds]
  exact hv.ricci hw

end Delivered

end Standard

/-! ## Costs of clamping

The schedule may have derivatives that blow up; we account these in
the budget. First compare two trials through a common schedule.
-/

variable [Canvas.API] [EmptyAPI] [CoreAPI] [SheetAPI] [LiftAPI] [WallFrameAPI]
variable [TransformAPI] [StateAPI] [PlateAPI] [InkAPI] [InitialAPI]

variable {p : Hy (V 4)} {p₀ : V 4} {b c : Budget} {A B T : Hy ℝ} {T₀ : ℝ}
variable {g g' : Hy Tensor} {g₀ : Tensor} {s : Hy Schedule}

structure Tariff (b : Budget) (s : Hy Schedule) (p : Hy (V 4)) : Prop where
  pull : AllJetAt b 1 (fold s) p
  gain : AllJetAt b 1 (brakeGain s) p
  mix : AllJetAt b 1 s.mix p

lemma Tariff.mono (h : Tariff b s p) (hl : b ≤ c) : Tariff c s p :=
  ⟨h.pull.mono_budget hl, h.gain.mono_budget hl, h.mix.mono_budget hl⟩

lemma scaled {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Hy (V 4 → ℝ)} {f : Hy (V 4 → F)} (ha : AllJetAt b 1 a p) (hf : AllJetAt b A f p) :
    AllJetAt b A (a • f) p := by
  simpa only [one_mul] using! ha.smul hf

lemma Tariff.rest (h : Tariff b s p) : AllJetAt b 1 (1 - s.mix) p :=
  AllJetAt.sub (.const (c := 1) (.const _)) h.mix

lemma pull_cost {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Hy (V 4 → F)} (hs : Tariff b s p) (hf : AllJetAt b A (f - g) (fold s p)) :
    AllJetAt b A (f ∘ fold s - g ∘ fold s) p := hs.pull.comp_left hf

lemma cost_sum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Hy (V 4 → F)} (hf : AllJetAt b A f p) (hg : AllJetAt b A g p) :
    AllJetAt b A (f + g) p := hf.add hg

namespace Weave

variable (h : Weave b A T T₀ g g' g₀) (hs : Tariff b s p) {q₀}
    (hp : Over T T₀ (fold s p) q₀)

include h hs hp

lemma cost_a : AllJetAt b A ((mount s g).a - (mount s g').a) p := by
  simp only [mount_a, add_sub_add_comm, ← smul_sub]
  exact cost_sum (pull_cost hs (h.knob hp).cost)
    (scaled hs.gain (pull_cost hs (h.brake hp).cost))

lemma cost_v : AllJetAt b A ((mount s g).v - (mount s g').v) p := by
  simp only [mount_v]
  exact pull_cost hs (h.tape hp).cost

lemma side (ha : A ≺[b] 1) {k₀ : Kit}
    (hl : MatchJet (mount s g').a k₀.a p p₀)
    (hv : MatchJet (mount s g').v k₀.v p p₀)
    (hf : MatchJet (mount s g').force k₀.force p p₀)
    (ht : Thread (legsField k₀.a k₀.v p₀) 0) :
    Side b A (mount s g) (mount s g') k₀ p p₀ := by
  have hl := Couple.mk' hl ha (h.cost_a hs hp)
  have hv := Couple.mk' hv ha (h.cost_v hs hp)
  refine ⟨hl, .mk' hf ha ?_, hv⟩
  simp only [mount_force, ← smul_sub]
  exact scaled hs.mix (couple_nominal hl hv ht).cost

end Weave

/-! ## Fixed-schedule continuity -/

variable [Seeley.Theory] [BridgeAPI] [Propagation] [WP]

lemma Mounted.together_std {r : Schedule} (h : Mounted T₀ r g₀)
    (hg : Ev (Clear T₀ g)) (ht : ∀ q ∈ box T₀, TendsCAt ∞ uf @g g₀ q) :
    ∃ C : Hy ℝ, Together .base C (mount r g) (mount r g₀) (mount r g₀) := by
  obtain ⟨C, hc, ht, he⟩ := diagonal (box_compact _) ht
  have hw : Weave .base C T₀ T₀ g g₀ g₀ := weave_std ht hg (.of_forall h.inked.toClear)
    h.inked (fun hx => he _ (hx.box.mono fun h => ⟨h.time.le, h.mem⟩))
  refine ⟨C, hc, ht, ?_⟩
  intro p₀ p hp hn
  have hx := hn.of_within
  refine hw.side ⟨.of_near h.sched.cd_fold.contDiffAt hx,
      .of_near h.sched.cd_gain.contDiffAt hx, .of_near h.sched.mix.contDiffAt hx⟩
    ⟨hn.mem_of_within.mono (fun a => h.sched.folds a), h.sched.folds hp.mem,
      hx.map_nhds h.sched.cd_fold.continuous.continuousAt⟩ ht
    (.standard hx (h.ready.gauge _ hp.mem).cd)
    (.standard hx (h.ready.trial _ hp.mem).cd)
    (.standard hx (h.smooth_force hp.mem).cd) (h.strong _ hp.mem)

lemma Delivered.tends {I : Type} {l : Filter I} [l.IsCountablyGenerated]
    {r : Schedule} {δ} {f : I → Tensor}
    (h : Delivered T₀ r g₀ δ) (hf : ∀ᶠ i in l, Delivered T₀ r (f i) δ)
    (ht : ∀ q ∈ box T₀, TendsCAt ∞ l f g₀ q) (hp : InBox 3 p₀) :
    TendsCAt ∞ l (fun i => target r (f i)) (target r g₀) p₀ :=
  tends_output h.played.ready h.played.run
    (hf.mono fun _ h => ⟨h.played.ready, h.played.run⟩)
    (fun _ hi => h.together_std ((hi.ev hf).mono fun h => h.inked.toClear)
      (fun q hq => (ht q hq).reindex hi.tendsto)) hp

/-! ## Quantitative estimates

Now duration T is short (bounded by 1/2); we use the empty
trial as standard comparison, say on duration 1. The tariff can
accommodate any fixed budget, as assigned by the caller to cover
derivative growth in clamping and cutoffs. We measure everything
against `stock`, a **standard** PEC trial built *without*
clamping or forcing.
-/

def stock : Kit := ⟨knob emptyMetric, tape emptyMetric, 0⟩

lemma stock_smooth (hm : p₀ ∈ tube) : Smooth stock.a p₀ ∧ Smooth stock.v p₀ :=
  ⟨inked_empty.knob_reg (inBox_some hm), inked_empty.tape_reg (inBox_some hm)⟩

lemma stock_thread (hm : p₀ ∈ tube) : Thread (legsField stock.a stock.v p₀) 0 :=
  inked_empty.tape_thread (inBox_some hm)

lemma stock_noise (hm : p₀ ∈ tube) : nominal stock.a stock.v p₀ = 0 :=
  noise_empty hm

/-- Basic hypotheses on schedule and trial.
Closeness to empty measured with respect to b and A. -/
structure Basis (b : Budget) (A T : Hy ℝ) (s : Hy Schedule) (g : Hy Tensor) : Prop where
  sched : Ev (Scheduled T s)
  short : Ev (T ≤ 1 / 2)
  tariff {q : Hy (V 4)} {q₀} : q₀ ∈ tube → Near (𝓝[tube] q₀) q → Tariff b s q
  reg : Ev (∀ q : V 4, InBox T q →
    Basic 1 ∞ g q ∧ Normalized g q ∧ Compatible g q)
  pos : Ev (0 < A)
  small : A ≺[b] 1
  close {q : Hy (V 4)} : Ev (InBox T q) → AllJetAt b A (g - emptyMetric) q

lemma box_halo {t : ℝ} (hp : Ev (p ∈ box t)) :
    ∃ q ∈ box t, Near (𝓝[tube] q) p :=
  let ⟨q, hm, hn⟩ := (box_compact _).exists_near hp
  ⟨q, hm, hn.within (hp.mono fun h => h.2)⟩

lemma time_neg (hm : p₀ ∈ tube) (hn : Near (𝓝 p₀) p)
    (ha : A ≺[b] 1) (hc : AllJetAt b A (g - emptyMetric) p) :
    Ev (g p 0 0 < 0) :=
  have h := Couple.of_sub hn (clear_empty.basic (inBox_some hm)).cd ha hc
  have ht : emptyMetric p₀ 0 0 < 0 := by rw [empty_tt]; norm_num
  h.left.near.ev (((continuous_apply _).comp (continuous_apply _)).continuousAt.eventually
    (gt_mem_nhds ht))

lemma cost_of_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (V 4 → F)} (hp : Ev (p ∈ tube))
    (hf : Ev (Smooth f p ∧ ∀ q ∈ tube, f q = 0)) :
    AllJetAt b A f p :=
  all_on drum.uniqueDiffOn_tube hp hf.left .zero
    (hf.mono fun h => eventually_mem_nhdsWithin.mono h.2)

lemma stock_noise_cost (hp : Ev (p ∈ tube)) : AllJetAt b A (nominal stock.a stock.v) p :=
  cost_of_zero hp (hp.mono fun hm =>
    ⟨smooth_nominal (stock_smooth hm).1 (stock_smooth hm).2 (stock_thread hm), fun _ => stock_noise⟩)

namespace Basis

variable (h : Basis b A T s g)
include h

lemma over (hp : Ev (InBox T p)) : ∃ q, Over T 1 p q := by
  have hq : Ev (p ∈ box (1 / 2)) :=
    (hp.and h.short).mono fun t => ⟨t.1.time.le.trans t.2, t.1.mem⟩
  obtain ⟨q, hm, hn⟩ := (box_compact _).exists_near hq
  exact ⟨q, hp, box_sub hm (by norm_num), hn⟩

lemma over_fold (hp : Ev (p ∈ tube)) : ∃ q, Over T 1 (fold s p) q :=
  h.over ((h.sched.and hp).mono fun t => t.1.folds t.2)

lemma clear : Ev (Clear T g) := by
  have ht : Ev (∀ q : V 4, InBox T q → g q 0 0 < 0) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    obtain ⟨q₀, ho⟩ := h.over hq
    exact time_neg ho.std.mem ho.near h.small (h.close hq)
  filter_upwards [h.reg, ht] with i hr ht
  exact ⟨fun _ hp => (hr _ hp).1, fun _ hp => (hr _ hp).2.1,
    fun _ hp => (hr _ hp).2.2, ht⟩

lemma weave : Weave b A T 1 g emptyMetric emptyMetric :=
  weave_std h.small h.clear (.of_forall clear_empty) inked_empty (fun hx => h.close hx.box)

lemma inked : Ev (Inked T g) := h.weave.inked (fun _ => h.over)

section
variable (hm : p₀ ∈ tube) (hn : Near (𝓝[tube] p₀) p)
include hm hn

lemma gauge : Couple b A (mount s g).a stock.a stock.a p p₀ := by
  have hp := hn.mem_of_within
  obtain ⟨q, ho⟩ := h.over_fold hp
  refine Couple.of_sub hn.of_within (stock_smooth hm).1.cd h.small
    (all_trans (h.weave.cost_a (h.tariff hm hn) ho) (cost_of_zero hp ?_))
  filter_upwards [hp, h.sched] with i hp hs
  exact ⟨(hs.reg_a inked_empty hp).sub (stock_smooth hp).1, fun _ h => sub_eq_zero.mpr (hs.empty_a h)⟩

lemma trial : Couple b A (mount s g).v stock.v stock.v p p₀ := by
  have hp := hn.mem_of_within
  obtain ⟨q, ho⟩ := h.over_fold hp
  refine Couple.of_sub hn.of_within (stock_smooth hm).2.cd h.small
    (all_trans (h.weave.cost_v (h.tariff hm hn) ho) (cost_of_zero hp ?_))
  filter_upwards [hp, h.sched] with i hp hs
  exact ⟨(hs.reg_v inked_empty hp).sub (stock_smooth hp).2, fun _ h => sub_eq_zero.mpr (hs.empty_v h)⟩

lemma thread : Ev (Thread (legsField (mount s g).a (mount s g).v p) 0) :=
  (robust_of (h.gauge hm hn).left (h.trial hm hn).left (stock_thread hm)).thread

lemma noise_cost : AllJetAt b A (nominal (mount s g).a (mount s g).v) p :=
  all_cancel (couple_nominal (h.gauge hm hn) (h.trial hm hn) (stock_thread hm)).cost
    (stock_noise_cost hn.mem_of_within)

lemma force : Couple b A (mount s g).force stock.force stock.force p p₀ := by
  refine Couple.of_sub hn.of_within (show ContDiffAt ℝ ∞ stock.force p₀ from contDiffAt_const)
    h.small ?_
  simp only [show stock.force = 0 from rfl, sub_zero, mount_force]
  exact scaled (h.tariff hm hn).mix (h.noise_cost hm hn)

end

lemma mounted : Ev (Mounted T s g) := by
  have hl : Ev (∀ p ∈ box 1, Thread (legsField (mount s g).a (mount s g).v p) 0) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    obtain ⟨q, hm, hn⟩ := box_halo hp
    exact h.thread hm.2 hn
  filter_upwards [h.sched, h.inked, h.short, hl] with i hs hi ht hl
  refine ⟨hs, hi, fun p hp => ?_⟩
  rcases le_or_gt |p 0| 1 with h|h
  · exact hl p ⟨h, hp⟩
  have hs' := ht.trans_lt (show (1:ℝ)/2 < 1 by norm_num)
  rw [hs.out_legs (hs'.trans h) (q := tx 1 (sp p)) (by rwa [tx_zero, abs_one]) (sp_tx ..).symm]
  exact hl _ ⟨by rw [tx_zero, abs_one], Drum.tx_mem_tube.mpr hp⟩

lemma play_of (hp : Ev (0 < B)) (hs : B ≺[c] 1)
    (hr : ∀ {p : Hy (V 4)} {p₀}, p₀ ∈ tube → Near (𝓝[tube] p₀) p →
      AllJetAt c B (((mount s g).problem shade).resid (mount s g).v) p) :
    Play shade (mount s g) stock c B where
  pos := hp
  small := hs
  ready := h.mounted.mono fun h => h.ready
  preview hm hn := ⟨⟨(h.trial hm hn).left, stock_thread hm⟩,
    (h.gauge hm hn).left, (h.force hm hn).left, hr hm hn⟩

lemma play : Play shade (mount s g) stock b A := by
  refine h.play_of h.pos h.small ?_
  intro p p₀ hm hn
  simp only [resid_mount]
  exact scaled (h.tariff hm hn).rest (h.noise_cost hm hn)

/-- Result close to empty for order-one times, by the coarse cost. -/
lemma cost_empty (hp : Ev (p ∈ box 3)) :
    AllJetAt b A (target s g - emptyMetric) p := by
  obtain ⟨q, hq, hn⟩ := box_halo hp
  have hi : InBox 4 q := box_sub hq (by norm_num)
  refine all_trans (h.play.output_cost hi hn) (all_trans
    (couple_read (h.gauge hq.2 hn) (h.trial hq.2 hn)).cost (cost_of_zero hn.mem_of_within ?_))
  refine hn.mem_of_within.mono fun hm => ⟨(smooth_read (stock_smooth hm).1
      (stock_smooth hm).2).sub (clear_empty.basic (inBox_some hm)).near_cd,
    fun _ ht => sub_eq_zero.mpr ?_⟩
  exact inked_empty.read (inBox_some ht)

lemma delivered {δ : Hy ℝ} (hd : Ev (δ ∈ Icc (0:ℝ) 1)) (hs : A ≺[b] δ) :
    Ev (Delivered T s g δ) := by
  have hl : Ev (∀ p, InBox 3 p → ‖target s g p - emptyMetric p‖ ≤ δ/128) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    have ht : ‖target s g p - emptyMetric p‖ ≺[b] δ :=
      fun hg => hs (hg.trans (h.cost_empty (hp.mono fun h => ⟨h.time.le, h.mem⟩)).val)
    filter_upwards [ht.strict.lt_mul (show (0:ℝ) < 1/128 by norm_num), hd] with i hx hd
    rw [abs_norm, abs_of_nonneg hd.1, one_div, ← div_eq_inv_mul] at hx
    exact hx.le
  filter_upwards [h.mounted, h.play.run, hd, hl] with i hm hr hd hl
    using ⟨hm, hm.ready, hr, hm.strong, hd.1, hd.2, hl⟩

/-! ## Twin estimate -/

/-- Stability in any budget larger than or equal to b. -/
lemma twin (h' : Basis b A T s g') (hb : b ≤ c)
    (hp : Ev (0 < B)) (hs : B ≺[c] 1)
    (he : ∀ q : Hy (V 4), Ev (InBox T q) → AllJetAt c B (g - g') q)
    (hq : Ev (p ∈ box 2)) :
    AllJetAt c B (target s g - target s g') p := by
  have hw := h.weave.pair h'.weave (fun hx => he _ hx.box)
  have ht : Together c B (mount s g) (mount s g') stock := by
    refine ⟨hp, hs, ?_⟩
    intro x₀ x hm hn
    obtain ⟨y, ho⟩ := h.over_fold hn.mem_of_within
    exact hw.side ((h.tariff hm.mem hn).mono hb) ho hs
      (h'.gauge hm.mem hn).left (h'.trial hm.mem hn).left (h'.force hm.mem hn).left
      (stock_thread hm.mem)
  obtain ⟨x, hm, hn⟩ := (box_compact _).exists_near hq
  exact (ht.outputs h.play.ready h.play.run h'.play.run h'.play.sees
    (box_sub hm (by norm_num)) hn).cost

/-! ## Finer estimate in the short problem -/

/-- Wherever part of the force has been cut, we are still in the
short region and Q meets the given cost. Also require the cost
at large radii through the short slab (for division near wall). -/
structure Saving (b : Budget) (B T : Hy ℝ) (s : Hy Schedule) (g : Hy Tensor) : Prop where
  pos : Ev (0 < B)
  small : B ≺[b] 1
  cut (q : Hy (V 4)) : Ev (q ∈ tube) →
    Ev (s.mix =ᶠ[𝓝 q] 1) ∨ (Ev (|q 0| < 0.78 * T) ∧ AllJetAt b B (Q g) q)
  large (q : Hy (V 4)) : Ev (InBox T q) → Ev (1/2 < χ q) → AllJetAt b B (Q g) q

variable (e : Saving b B T s g)
include e

lemma save_noise (hp : Ev (InBox T p)) (he : AllJetAt b B (Q g) p) :
    AllJetAt b B (noise g) p := by
  obtain ⟨x, hx⟩ := h.over hp
  refine all_noise e.small h.inked hp (h.weave.ink hx).left
    (inked_empty.thread hx.std).toTimeFrame ?_
  rcases (show χ x ≤ _ from hx.std.mem).lt_or_eq with hm|hm
  · exact all_peel_away hx.near (z_pos hm).ne' he
  · refine all_peel_collar hx.near hm hx.mem fun q hn hq => ?_
    have ho := hx.replace hn hq
    have hl : 1/2 < χ x := hm.symm ▸ (by linarith [Real.two_le_pi] : 1/2 < π / 2)
    exact ⟨(h.clear.and ho.box).mono (fun t => t.1.thick t.2 _), e.large q ho.box
      (hn.ev ((continuous_rad.comp continuous_sp).continuousAt.eventually (lt_mem_nhds hl)))⟩

lemma fine : Play shade (mount s g) stock b B := by
  refine h.play_of e.pos e.small ?_
  intro p p₀ hm hn
  have hp := hn.mem_of_within
  simp only [resid_mount]
  rcases e.cut p hp with hu|⟨ht, hq⟩
  · refine AllJetAt.zero.congr (hu.mono fun hh => ?_)
    filter_upwards [hh] with q hq
    rw [Pi.smul_apply', Pi.sub_apply, hq, sub_self, zero_smul]
  · have hi : Ev (InBox T p) := by
      filter_upwards [hp, ht, h.sched] with i hp ht hs using ⟨ht.trans hs.slack, hp⟩
    refine scaled (h.tariff hm hn).rest ((h.save_noise e hi hq).congr ?_)
    filter_upwards [ht, h.sched] with i ht hs using
      ((hood_time ht).mono fun _ => hs.same_nominal)

/-- Where the fields were not clamped, obtain this finer estimate
directly for metric error from trial to output. -/
lemma save_metric (hp : Ev (InBox (0.78 * T) p)) :
    AllJetAt b B (target s g - g) p := by
  obtain ⟨x, hx⟩ := h.over (p := p) ((hp.and h.sched).mono fun t => t.1.mono t.2.slack.le)
  refine all_trans ((h.fine e).output_cost (hx.std.mono (by norm_num)) (hx.near.within hx.mem)) ?_
  refine all_on drum.uniqueDiffOn_tube hx.mem ?_ .zero ?_
  · filter_upwards [hx.box, h.mounted] with i hi hm
    exact (smooth_read (hm.ready.gauge _ hi.mem) (hm.ready.trial _ hi.mem)).sub
      (hm.inked.basic hi).near_cd
  · filter_upwards [hp, h.mounted] with i hp hm
    exact hp.hood.mono fun _ hq => sub_eq_zero.mpr (hm.read hq)

end Basis

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Spool
