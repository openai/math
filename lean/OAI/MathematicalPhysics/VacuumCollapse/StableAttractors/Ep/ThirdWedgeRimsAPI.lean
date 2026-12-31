module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsGeom

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeStoveDraft -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorking -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthConeRemote -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWindEpoch -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ChartFocus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorPeriod -- internal
import Mathlib.Analysis.Real.Pi.Bounds

-- internal

/-!
# Epoch drum geometry

Here we complete the geometric construction; see `Ep.rims`,
`rims_extra` and `play_guard`.

Application of Stove geometry at epoch parameters. With `Hearth`
collecting background station estimates in an epoch, we

* smooth the radial certificate (`Smoke`),
* obtain flames (apply the construction in `Stove`) even with nearby charts (`flame`, `well`),
* quantify the outward margins, including through the annulus
  between levels (`speed`),
* set up the working cylinders (`work_ok`), and
* prove nesting with margins between plays (`Step.pair`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Accelerate

noncomputable section

open scoped Dominance Tactic.Generic

open Set Wedge
open Cyl hiding radial

-- begin internal

open Station Station.Stove Source Gauge Filter Topology
section
open StableAttractors.Extensions
open scoped Price

/-- Stove built using epoch station certificate, with an extra derivative. -/
structure Hearth [Epoch] extends Stove station flatStation where
  per : Ev (station.L = Δ)
  field : @f = (fun [Cur] => Ep.cert .inner)
  two {x : ℋ (X 4)} : Ev (x ∈ tube 1) → ordinary.Sym 2 f x 1 1
  periodic : Ev (Periodic f Δ)

theorem cert_weaken {G : GField} {H : Horizon} {f : X 4 → ℝ} {q q' : ℝ} {k : ℕ∞}
    (h : Cert k .inner G univ H f q) (a : 1 ≤ k) (p : 0 < q') (l : q' ≤ q) :
    Cert 1 .inner G univ H f q' :=
  { h.mono a Subset.rfl with
    pos := p
    slope := fun _ x y z => l.trans (h.slope _ x y z)
    speed := fun _ x y z _ tv v =>
      (mul_le_mul_of_nonneg_right l (sub_nonneg.mpr ((h.ge x y).mpr z))).trans
        (h.speed _ x y z _ tv v) }

theorem hearth : Usually (Nonempty Hearth) := by
  generic e =>
    have u := demand% uniform
    have k : 2 ≤ ((preM-10:ℕ):ℕ∞) := by
      norm_cast
      have m : 100 ≤ preM := u.winds.many
      omega
    obtain ⟨c, r, _⟩ := (demand% refCert_spec) .inner
    obtain ⟨d, p, s⟩ := (demand% cert_spec) .inner
    have t : TubeCv 2 (cert .inner) (refCert .inner) := by
      intro x y cx hx
      have m : Cv (x 0-0) (y 0) := by simpa using tendsto_pi_nhds.mp cx 0
      simpa using ((demand% certCv) .inner m cx.xtail hx).lower k
    have a := (show (1:ℕ∞) ≤ 2 by decide).trans k
    have q := lt_min r.pos p
    have b := s.mono fun m => m.2
    have w := demand% flatStation_period
    have bp : Ev (Periodic (cert .inner) flatStation.L) := by rw [w]; exact b
    exact ⟨{
      uniform := u
      mild := ⟨u.winds, u.ev, demand% soft⟩
      per := by rw [← w]; exact u.period
      f := cert .inner
      f₀ := refCert .inner
      field := rfl
      q := min c d
      two {x} hx := by
        obtain ⟨_, _, c⟩ := Wrap.block u.winds.opt.pos hx
        exact (Wrap.cv t bp hx c).2.sym
      periodic := b
      cert := s.mono fun m => cert_weaken m.1 a q (min_le_right ..)
      cert₀ := cert_weaken r a q (min_le_left ..)
      cv _ {_} {_} hx cx := (Wrap.cv t bp hx cx).2.lower (by decide)
    }⟩

variable [Epoch]

theorem pos : Ev (0 < rimDelta) := rimDeltaJump.pos
theorem tiny : ¬ordinary.Dom (1:ℋ ℝ) rimDelta := by
  dominance only [cv_zero_iff.mp rimDeltaJump.cv]

/-! ### Smoothing

Subtract off `base`, a smooth profile with the right exterior behavior;
thus the remainder `bump` is supported in radius ≤ 0.49. Smooth only this,
using a blur adapted to the inverse-`rimDelta` scale, so `error` even in
ordinary gauge. Add back the base profile, subtract the threshold,
periodize spatially (constant around the edge). -/

namespace Smoke

open Real

section
omit [Epoch]

def base (x : X 4) :=
  1 + (rad x-1)*smoothTransition (4*rad x-0.5)*smoothTransition (4-2*rad x)

variable {x : X 4}

open smoothTransition in
theorem base_exact (a : 0.49 ≤ rad x) (b : rad x ≤ 1.01) : base x = rad x := by
  rw [base, one_of_one_le (by price), one_of_one_le (by price)]
  ring

theorem base_far (h : 2 ≤ rad x) : base x = 1 := by
  rw [base, smoothTransition.zero_of_nonpos (show 4-2*rad x ≤ 0 by price),
    mul_zero, add_zero]

theorem base_high (h : 1 ≤ rad x) : 1 ≤ base x :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_nonneg.mpr h)
    (smoothTransition.nonneg _)) (smoothTransition.nonneg _))

theorem base_reg (x : X 4) : CAt ⊤ base x := by
  rcases lt_or_ge 0 (rad x) with p|p
  · have h := rad_cAt (k := ⊤) p
    refine contDiffAt_const.add (((h.sub contDiffAt_const).mul ?_).mul ?_)
    · exact smoothTransition.contDiff.contDiffAt.comp x
        ((contDiffAt_const.mul h).sub contDiffAt_const)
    · exact smoothTransition.contDiff.contDiffAt.comp x
        (contDiffAt_const.sub (contDiffAt_const.mul h))
  · refine (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_rad.continuousAt.eventually
      (gt_mem_nhds (show rad x < 0.1 by price))] with y hy
    rw [base, smoothTransition.zero_of_nonpos (by price), mul_zero, zero_mul, add_zero]

theorem base_period (L : ℝ) : Periodic base L :=
  fun _ => by simp [base, rad]

theorem base_sym (x : ℋ (X 4)) : ordinary.Sym ⊤ base x 1 1 := by
  by_cases h : Ev (rad x ≤ 2)
  · exact Fixed.fixed_sym (l := 0) (r := 2) (h.mono fun a => ⟨len_nonneg _, a⟩)
      (fun _ _ => base_reg _) base_period
  · refine (Sym.fixed 1).congr ?_
    evt [Ev.not_iff.mpr h] with h
    exact (continuous_rad.continuousAt.eventually (lt_mem_nhds (not_le.mp h))).mono
      fun _ a => base_far a.le

end

variable (A : Hearth)

def bump [Cur] (y : X 4) :=
  if rad y ≤ 1 then A.f y-base y else 0

theorem supp : Ev (∀ y, 0.49 ≤ rad y → bump A y = 0) := by
  evt [A.cert] with c
  intro y a
  unfold bump
  split
  · next h => rw [base_exact a (h.trans (by norm_num)), c.rim _ trivial h a, sub_self]
  · rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem period : Ev (Periodic (bump A) Δ) := by
  evt [A.periodic] with p
  intro y
  simp [bump, p y, base_period Δ y, rad]

theorem bump_sym (x : ℋ (X 4)) :
    ordinary.Sym 2 (bump A) x 1 1 := by
  by_cases h : Ev (rad x < 1)
  · refine ((A.two (h.mono fun z => z.le)).sub ((base_sym x).lower le_top)).congr ?_
    evt [h]
    exact (continuous_rad.continuousAt.eventually (gt_mem_nhds h)).mono
      fun _ a => ite_eq_left a.le
  refine Sym.zero.congr ?_
  evt [Ev.not_iff.mpr h, supp A] with h s
  exact (continuous_rad.continuousAt.eventually (le_mem_nhds (show 0.49 < rad x by price))).mono
    fun _ => s _

theorem bump_cont : Ev (Continuous (bump A)) := by
  simp only [continuous_iff_continuousAt, Ev.forall_iff]
  intro x
  exact ((bump_sym A x).uc 2 (by decide)).mono fun z => z.continuousAt

def blur [Cur] := rimDeltaJump.scale.blur .omni (rimDelta^4) (bump A)

theorem thick : Ev (0 < rimDelta^4) := pos.mono fun z => pow_pos z _

theorem high (x : ℋ (X 4)) : K.g.Sym ⊤ (blur A) x 1 1 := by
  have h := rimDeltaJump.scale.blurry_omni.blur_sym (x := x) thick
    ((bump_cont A).mono fun z => z.continuousOn) (s := 1)
    (fun y _ => ((bump_sym A y).of_ordinary).val)
  refine Sym.of_one_cost h.uc fun w _ _ => ?_
  have m := h.bound_iso w le_top
  have n : ordinary.Dom (pds w (blur A) x) (rimDelta⁻¹ * (rimDelta^4)⁻¹ ^ w.length) := by
    unfold blur; dominance! only [m, Ev.all rimDeltaJump.scale_eq, pos]
  dominance only [rimDeltaJump.mag, n]

theorem error (x : ℋ (X 4)) :
    ordinary.Sym 1 (blur A - bump A) x 1 (rimDelta^2) := by
  have h := rimDeltaJump.scale.blurry_omni.blur_error (n := 2) (x := x) thick
    (fun y _ => (bump_sym A y).of_ordinary)
  refine Sym.of_one_cost (h.lower (by decide)).uc fun w p _ => ?_
  have m := h.bound_iso w (p.trans (by decide))
  unfold blur
  have k : w.length ≤ 1 := by exact_mod_cast p
  dominance! only [m, Ev.all rimDeltaJump.scale_eq, pos, k]

theorem low (x : ℋ (X 4)) : ordinary.Sym 1 (blur A) x 1 1 := by
  simpa using ((bump_sym A x).lower (l := 1) (by decide)).add
    ((error A x).mono (by dominance only [tiny]))

theorem blur_supp : Ev (∀ x, 0.499 ≤ rad x → blur A x = 0) := by
  have n : Ev (rimDelta^4 ≤ 1/1000) := by dominance only [tiny]
  evt [n, supp A, thick] with n s p
  intro x a
  have h : EqOn (bump A) 0 (BlurWindow.omni.reads (rimDelta^4) x) := by
    rw [BlurWindow.omni_reads p.le]
    intro y hy
    have d : ‖x-y‖ ≤ 1/1000 := by rw [← dist_eq_norm, dist_comm]; exact le_trans hy n
    apply s
    price only [d, a, (abs_le.mp (Fixed.rad_lip x y)).2]
  rw [blur, rimDeltaJump.scale.blur_congr BlurWindow.omni_valid h, Scale.blur_zero]; rfl

def pre [Cur] (x : X 4) := blur A x + base x - 0.25

def final [Cur] := pre A ∘ foldX

theorem per : Ev (PerX Δ (final A)) := by
  evt [period A] with p
  have q : Periodic (blur A) Δ := rimDeltaJump.scale.blur_periodic _ _ p
  exact perX_fold (fun x => by rw [pre, pre, base_period Δ x, q x])

theorem edge : Ev (∀ y, ‖X.tail y‖ ∈ Icc (π-0.1) (π+0.1) → pre A y = 1-0.25) := by
  evt [blur_supp A] with s
  intro y hy
  have h : 2 ≤ rad y :=
    le_trans (le_trans (by price [pi_gt_three]) hy.1) (norm_le_len _)
  rw [pre, s y (by price), base_far h, zero_add]

theorem here : Ev (∀ x, ‖X.tail x‖ ≤ π → final A x = pre A x) :=
  (edge A).mono fun h _ p => comp_foldX_eq h (p.trans (by price))

theorem reg : Ev (COn ⊤ (final A) univ) := by
  evt [edge A, thick, bump_cont A] with h p c
  have j := rimDeltaJump.scale.blur_smooth BlurWindow.omni_valid p c
  exact fun _ _ => cat_comp_foldX h
    ((j.contDiffAt.add (base_reg _)).sub contDiffAt_const)

theorem final_sym (x : ℋ (X 4)) {G : Gauge} {k : ℕ∞}
    (h : G.Sym k (blur A) (foldX x) 1 1) :
    G.Sym k (final A) x 1 1 := by
  have t : G.Sym k (pre A) (x+(foldX x-x)) 1 1 := by
    simp only [add_sub_cancel]
    exact (h.add ((base_sym _).lower le_top).of_ordinary).sub (Sym.fixed _)
  exact t.translate.congr ((edge A).mono fun e => comp_foldX_near e x)

theorem spec : Approx A.f (final A) where
  regular := reg A
  time := (per A).mono fun z => z.time
  space := (per A).mono fun z => z.space
  low x := final_sym A _ (low A _)
  high x := final_sym A _ (high A _)
  close {x} hx := by
    have f := final_sym A x (low A _)
    have g := (A.two hx).lower (l := 1) (by decide)
    refine (error A x).via_thick (f.sub (g.sub (Sym.fixed _))).uc
      (hx.mono fun i => tube_thick zero_lt_one i) ?_
    evt [here A] with e
    refine Eventually.of_forall fun y hy => ?_
    have p : ‖X.tail y‖ ≤ 1 := (norm_le_len _).trans hy
    rw [Pi.sub_apply, e y (by price only [p, pi_gt_three]), pre, bump,
      ite_eq_left (show rad y ≤ 1 from hy)]
    abel
  overlap := by
    evt [here A, blur_supp A] with e s
    rintro x ⟨a, b⟩
    have p : ‖X.tail x‖ ≤ π :=
      ((norm_le_len _).trans b).trans (by price [pi_gt_three])
    rw [e x p, pre, s x a, base_exact (by price) b, zero_add]
  outer := by
    evt [here A, blur_supp A] with e s
    intro x p h
    rw [e x p, pre, s x (by price)]
    price [base_high h]

end Smoke

theorem Hearth.approx (A : Hearth) : Approx A.f radial := by
  unfold radial
  rw [← A.field]
  exact Classical.epsilon_spec (p := Approx A.f) ⟨_, Smoke.spec A⟩

/-! ### Nearby charts

A nearby pose has the right limit for all the chart calculations and
is still close at rate `rimDelta^3` after taking charts, in ordinary
order-one symbols (charts themselves are of course unbounded).
Here too are some helpers for extracting Lipschitz estimates. -/

section
omit [Epoch]

variable {E : Type} [NormedAddCommGroup E] {C : ℋ ℝ}

theorem cost (p : Blow C) {a b : ℋ E} {r : ℋ ℝ} (pr : Ev (0 ≤ r))
    (h : ordinary.Dom (a-b) r) : Ev (dist a b ≤ C*r) := by
  obtain ⟨c, h⟩ := h
  evt [p c, pr, h] with i pr h
  rw [abs_of_nonneg pr] at h
  rw [dist_eq_norm]
  exact h.trans (mul_le_mul_of_nonneg_right i pr)

variable [NormedSpace ℝ E] {f : ℋ (X 4 → E)}

theorem lip (hf : ∀ x : ℋ (X 4), ordinary.Drift 1 f x 1 1) (x y : ℋ (X 4)) :
    ordinary.Dom (f x - f y) ‖x-y‖ := by
  have h := dom_segment (s := 1) (x := y) (y := x) fun z _ =>
    ⟨(hf z).uc.diff le_rfl, fun i => by simpa using (hf z).p1 le_rfl i⟩
  simpa only [one_mul] using h

theorem big_lip (p : Blow C) (hf : ∀ x : ℋ (X 4), ordinary.Drift 1 f x 1 1)
    (x y : ℋ (X 4)) :
    Ev (dist (f x) (f y) ≤ C * dist x y) :=
  cost p (Ev.all dist_nonneg) (by simpa only [dist_eq_norm] using lip hf x y)

end

namespace Hearth
variable (A : Hearth) {z : ℋ (ℝ → Pose cfg)} (hz : Ev (Nearby z))
include A

theorem near : Ev (Nearby station.orbit.pose) := by
  evt [A.uniform.ev, pos] with h p
  exact ⟨fun _ _ => ((h.frame _ trivial).lower (by norm_cast; have := h.rates.many; omega)).fst,
    fun _ => by rw [dist_self]; positivity⟩

include hz

theorem pose {n : ℋ ℤ} {t : ℋ ℝ} {s} (c : Cv (t-n*flatStation.L) s) :
    CvJet 1 z t flatStation.orbit.pose s := by
  refine Mild.approx (k := 1) ((A.mild.frame c).fst.lower (by decide))
    (hz.mono fun h => h.reg _ trivial) fun ε p => ?_
  have i : Ev (rimDelta^3 ≤ ε) := by dominance only [tiny, p]
  evt [hz, i]
  rw [dist_comm]
  exact (hz.close t).trans i

theorem pose_est (t : ℋ ℝ) :
    ordinary.Sym 1 z t 1 1 ∧ ordinary.Safe {a | Pose.Valid a} (z t) := by
  obtain ⟨_, _, c⟩ := exists_cv_mod t A.winds.opt.pos
  have p := A.pose hz c
  exact ⟨p.sym, p.val.safe (A.winds.valid _).eventually⟩

theorem valid : Ev (∀ t, (z t).Valid) :=
  Ev.forall_iff.mpr fun t => (A.pose_est hz t).2.mem

theorem drift (x : ℋ (X 4)) :
    ordinary.Drift 1 (chart z) x 1 1 ∧ ordinary.Drift 1 (unchart z) x 1 1 :=
  chart_drift (A.pose_est hz (x 0)).1 (A.pose_est hz _).2

theorem asPrint : Print flatStation (chart z) (unchart z) where
  left := (A.valid hz).mono fun h _ => unchart_chart (h _)
  right := (A.valid hz).mono fun h _ => chart_unchart (h _)
  reg := Ev.forall_iff.mpr fun x => (A.drift hz x).2.uc.diff le_rfl
  charts := fun c => Wrap.charts c (A.pose hz c.shift_time) (A.winds.valid _)

theorem diff (x : ℋ (X 4)) :
    ordinary.Sym 1 (chart z - station.orbit.phi) x 1 (rimDelta^3) := by
  obtain ⟨p, a⟩ := A.pose_est hz (x 0)
  obtain ⟨q, b⟩ := A.pose_est A.near (x 0)
  refine ChartWay.fwd.unit_diff p a q b (Sym.of_tape_dom (n := 1)
    ((p.sub q).uc 1 le_rfl) ⟨1, ?_⟩)
  evt [hz, A.near] with hz n
  have e := hz.close (x 0)
  rw [dist_eq_norm, ← tape_sub (hz.reg _ trivial) (n.reg _ trivial)] at e
  rw [one_mul]
  exact e.trans (le_abs_self _)

theorem fits {C : ℋ ℝ} (p : Blow C) : Ev (FitsRim C z) := by
  have mk := Ev.all (fun [Cur] => @FitsRim.mk _ _ C z)
  have mk := Ev.mp (A.valid hz) mk
  simp only [Ev.imp_iff, Ev.forall_iff] at mk
  refine mk (big_lip p (fun x => (A.drift hz x).1))
    (big_lip p (fun x => (A.drift hz x).2)) fun x => ?_
  exact cost p (pos.mono fun r => (pow_pos r _).le)
    ((A.diff hz x).tape_difference ((A.drift A.near x).1.uc 1 le_rfl))

omit A hz [Epoch] in
theorem tube_iff {c : Config} {p : ℝ → Pose c} (v : ∀ t, (p t).Valid) {x : X 4} :
    chart p x ∈ tube 1 ↔ x ∈ tube 1 :=
  chart_mem_tube (v _) (by norm_num)

end Hearth

/-! ### Applying the drum construction

Use a slightly larger range of levels (`Stage`), since `Rims` is
supplemented with geometry at level 101. And we keep working with
a blowing-up loss constant C; this way a single ordinary constant
will work across all the assertions of `RimAt`. -/

abbrev Stage (a : ℋ ℝ) := Ev (a ∈ Icc 0.1 101)
abbrev roll [Cur] (z : ℝ → Pose cfg) := play (chart z)

variable {a : ℋ ℝ}

omit [Epoch] in
theorem Stage.lo (h : Stage a) : Ev (0.1 ≤ a) := h.mono fun i => i.1

omit [Epoch] in
theorem Stage.hi (h : Stage a) : Ev (a ≤ 101) := h.mono fun i => i.2

omit [Epoch] in
theorem tenth : (0:ℝ) < 0.1 := by norm_num

theorem Stage.scale (h : Stage a) (z : ℋ (ℝ → Pose cfg)) :
    Scales (roll z a) (a*rimDelta) := by
  have w : Blow rimWidth := rimWidth_large
  unfold roll play
  have p : (0:ℝ) < 0.01 := by norm_num
  exact {
    upper := fun b => by dsimp; dominance only [w.pos, w.big, h.lo, tenth, p]
    lower := by
      evt [w 100] with v
      dsimp; price only [v]
    patch := rimPatchJump.pos
    gauge := by
      dsimp
      refine ⟨rimPatchJump.scale.g, ?_, ?_⟩
      · dominance only [rimPatchJump.prev, w.pos, h.lo, h.hi, tenth]
      · dominance only [Ev.all rimPatchJump.scale_eq]
    level := (h.lo.and pos).mono fun i => mul_pos (tenth.trans_le i.1) i.2
    thin := by
      dsimp
      refine ⟨rimDeltaJump.scale.g, ?_, ?_⟩
      · dominance only [rimDeltaJump.prev]
      · dominance only [Ev.all rimDeltaJump.scale_eq, h.lo, h.hi, tenth]
    tail := rimTailJump.pos
    square := by
      dsimp
      dominance only [rimTailJump.small 2, rimTailJump.pos, h.lo, tenth]
  }

omit [Epoch] in
theorem stage (l : Ev (a ∈ levels)) : Stage a := l.mono fun i => ⟨i.1, i.2.trans (by norm_num)⟩

namespace Hearth
variable (A : Hearth) {x : ℋ (X 4)}
include A

variable {z : ℋ (ℝ → Pose cfg)}

theorem mapped (hz : Ev (Nearby z)) (hx : Ev (x ∈ tube 1)) :
    Ev (chart z x ∈ tube 1) := by
  evt [A.valid hz, hx] with v hx
  exact (tube_iff v).mpr hx

/-- The cost of changing charts is smaller than the allowed smoothing error. -/
theorem flame (hz : Ev (Nearby z)) (ha : Stage a) :
    A.Flame (roll z a) (a*rimDelta) where
  toScales := ha.scale z
  center := Ev.all rfl
  rate := Ev.all rfl
  error {x} hx := by
    have p := A.mapped hz hx
    have q := A.mapped A.near hx
    have da := (A.drift hz x).1
    have e := (A.approx.close p).comp da.fits_one
    have g : ordinary.Sym 1 (fun y => A.f (chart z y) - A.base y) x 1 (rimDelta^3) := by
      refine (A.diff hz x).comp_sub_one da (A.drift A.near x).1
        (fun y hy => (A.two ?_).drift)
      evt [p, q, hy]
      exact (tube_convex 1).segment_subset q p hy
    simp only [roll, play, sub_sub_sub_cancel_right]
    refine ((e.add (g.mono ?_)).mono ?_).congr (Ev.all (Eventually.of_forall fun _ => ?_))
    · dominance only [tiny]
    · dominance only [ha.lo, tenth]
    · simp only [Function.comp_apply]; abel

theorem full_pre (hz : Ev (Nearby z)) (a : ℋ ℝ) :
    Ev ((roll z a).full = chart z ⁻¹' work a) := by
  evt [A.valid hz] with v
  ext x
  simp [Drum.full, work, roll, play, tube_iff v]

theorem full (hz : Ev (Nearby z)) (a : ℋ ℝ) :
    Ev (chart z '' (roll z a).full = work a) := by
  evt [A.full_pre hz a, (A.asPrint hz).right] with e r
  rw [e, image_preimage_eq _ r.surjective]

variable {C : ℋ ℝ} (hu : Blow C)
include hu

theorem well (hz : Ev (Nearby z)) (ha : Stage a) :
    Ev (WellPlayed C z a (roll z a)) := by
  let D : ℋ Drum := roll z a
  have s : A.Flame D (a*rimDelta) := A.flame hz ha
  have m := Ev.all (fun [Cur] => @WellPlayed.mk _ _ C z a D)
  simp only [Ev.imp_iff, Ev.forall_iff] at m
  refine m (s.sturdy hu) (A.full hz a) (fun _ i => s.inward hu (A.asPrint i))
    (fun x p => ?_) (fun x p l => ?_) (fun x p l g => ?_)
  · have g := s.guard (p.mono fun y => y.1)
    have i : Ev (rimDelta/C ≤ A.q*(a*rimDelta)/4) := by
      dominance only [ha.lo, A.cert₀.pos, hu.big, tenth, pos]
    evt [g, s.sound, i] with g w i
    exact g.weaken w i
  · obtain ⟨b, q, i⟩ := s.slack p l
    evt [i, hu (b*101), ha.hi, s.rho (x := x), pos] with i u j n r
    price only [i, q, u, j, n, r]
  · obtain ⟨v, w⟩ := s.cavity p l g
    have u := (s.squeeze v w).1
    apply Ev.and
    · dominance only [v, w, ha.lo, ha.hi, tenth, pos, hu.pos, hu.big]
    · dominance only [u, ha.lo, ha.hi, tenth, pos, cfg.α_pos, tiny]

/-! ### Outward radial derivatives and speeds -/

omit hu

theorem edge (hx : Ev (x ∈ tube 1)) :
    Ev (|radial x - (A.f x - 0.25)| < 0.01*rimDelta) := by
  dominance only [(A.approx.close hx).val, tiny, pos, show 0 < (0.01:ℝ) by norm_num]

theorem inner : Ev (∀ x, rad x ≤ 0.5 → radial x ≤ 0.3) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  have b : Ev (rimDelta ≤ 1) := by dominance only [tiny]
  evt [A.edge (hx.mono fun i => i.trans (by norm_num)), b, A.uniform.ev, A.cert, hx]
    with e b w c hx
  price only [e, b, c.le_rim le_rfl (w.opt.horizon .inner) trivial ⟨by norm_num, by norm_num⟩ hx]

theorem derr (hx : Ev (x ∈ tube 1)) :
    ordinary.Dom (fderiv ℝ radial x - fderiv ℝ A.f x) (rimDelta^2) := by
  simpa only [fderiv_sub_const] using
    (deriv_error (A.approx.close hx) (((A.two hx).uc 1 (by decide)).mono
      fun i => i.sub contDiffAt_const)).2

section
variable (hx : Ev (x ∈ tube 1)) (r : Ev (0.1*rimDelta ≤ radial x))
include hx r

theorem half : Ev (radial x / 2 ≤ A.f x - 0.25) := by
  evt [A.edge hx, r, pos] with e r p
  price only [e, r, p]

theorem slope : Ev (A.q / 4 ≤ fderiv ℝ radial x (Cyl.radial x)) := by
  rw [← mul_one A.q]
  refine erosion (M := fderiv ℝ A.f x) (a := 1) A.cert₀.pos (Ev.all one_pos)
    (Ev.const_iff.mpr (by norm_num)) ?_ ⟨1, ?_⟩ (fun _ => ?_)
  · dominance! only [A.derr hx, tiny]
  · evt []
    simpa [Cyl.radial, X.norm_cons] using norm_ang_le (X.tail x)
  · evt [A.cert, A.half hx r, r, pos, hx] with c b r p hx
    rw [mul_one]
    exact c.slope _ trivial hx ((c.ge trivial hx).mp (by price only [b, r, p]))

include hu

theorem speed
    {g : ℋ (Mat 4)} (e : Ev (dist g (station.G .inner x) ≤ rimDelta/C))
    (t : Ev (Temporal g)) :
    Ev (∀ v, v 0 = 1 → Future g dtCov v → radial x/C ≤ fderiv ℝ radial x v) := by
  have q := A.cert₀.pos
  simp only [dist_eq_norm] at e
  have p : Ev (0 < radial x) := (r.and pos).mono fun i => (mul_pos tenth i.2).trans_le i.1

  obtain ⟨_, y, c⟩ := Wrap.block A.winds.opt.pos hx
  have b := (A.winds.opt.good.good .inner y (le_of_tendsto (Flame.rad_wrap c) hx)).temporal
  have m := (A.mild.metric c hx).val
  have mg := m.congr_dist (f₂ := @g) (by
    simp only [dist_eq_norm_sub']
    apply cv_zero_iff.mpr; dominance only [e, hu.pos, hu.big, tiny])

  -- Certificate speed with a factor to spare survives the smoothing error.
  have s : Ev (∀ v, v 0 = 1 → Future (station.G .inner x) dtCov v →
      A.q * radial x / 4 ≤ fderiv ℝ radial x v) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro v ht hv
    refine erosion (M := fderiv ℝ A.f x) q p (A.half hx r) ?_ (future_dom m b ht hv) (fun i => ?_)
    · dominance! only [A.derr hx, tiny, r, tenth, pos]
    · evt [hx, A.cert, i, ht, hv] with hx c i ht hv
      have w := (c.ge trivial hx).mp (sub_nonneg.mp i)
      simpa [Side.sign] using c.speed _ trivial hx w _ ht hv

  -- Then perturb the metric.
  have P : Ev (0 < A.q * radial x / 4) := p.mono fun i => by positivity
  have l := (A.approx.low x).drift.d1_one le_rfl
  have move := Drum.radial_move mg m b l P (by dominance only [e, r, pos, tenth, hu.pos, hu.big, q])
  have i : Ev (radial x / C ≤ A.q * radial x / 4 / 2) := by
    dominance only [p, hu.big, q]
  evt [move, i, s, t, hx, A.uniform.ev] with move i s t hx w
  exact fun _ u v => i.trans (move t (w.opt.good.good _ _ hx).temporal s _ u v)

end

/-! ### Geometry of the working cylinders -/

variable (ha : Stage a)
include ha

theorem gap_side (hx : Ev (gap (station.H .inner) x ≤ 0)) :
    Ev (x ∈ tube 1 ∧ 0.05*rimDelta ≤ a*rimDelta - radial x) := by
  have b : Ev (x ∈ tube 1) := by
    evt [A.uniform.ev, hx] with w i
    exact (inside_small w i).le.trans (by norm_num)
  evt [hx, b, A.edge b, A.cert, ha.lo, pos] with i b e c l p
  refine ⟨b, ?_⟩
  have m := le_of_not_gt ((c.gt trivial b).not.mpr (not_lt.mpr i))
  price only [e, m, p, l]

theorem work_small (hx : Ev (x ∈ work a)) :
    Ev (A.q * gap (station.H .inner) x ≤ 102*rimDelta ∧ rad x < 0.27) := by
  have q := A.cert₀.pos
  have t : Ev (102*rimDelta < A.q*0.01) := by
    dominance only [q, tiny, show (0:ℝ)<0.01 by norm_num]
  evt [A.uniform.ev, hx, t, A.edge (hx.mono fun z => z.1), A.cert, ha.hi, pos]
    with w hx t e c i p
  rcases le_total (gap (station.H .inner) x) 0 with l|l
  · exact ⟨(mul_nonpos_of_nonneg_of_nonpos q.le l).trans (by positivity),
      (inside_small w l).trans (by norm_num)⟩
  have v := w.opt.horizon .inner
  have e : A.q * gap (station.H .inner) x ≤ 102 * rimDelta := by
    price only [e, c.bound le_rfl v trivial hx.1 l, hx.2, i, p]
  refine ⟨e, ?_⟩
  have m : gap (station.H .inner) x < 0.01 := lt_of_mul_lt_mul_left (e.trans_lt t) q.le
  unfold gap at m
  price only [m, (v.range x trivial).2]

/-- Distance much smaller than a strict radial margin is safe. -/
theorem thick {m : ℋ ℝ} (mp : Ev (0 < m))
    (margin : Ev (x ∈ tube 1 ∧ m ≤ a*rimDelta - radial x))
    {y : ℋ (X 4)} (close : ¬ordinary.Dom m ‖y-x‖) :
    Ev (y ∈ interior (work a)) := by
  have hx : Ev (x ∈ work a) := by
    evt [margin, mp]
    exact ⟨margin.1, sub_nonneg.mp (mp.le.trans margin.2)⟩
  have b : ordinary.Dom m 1 := by
    dominance only [(A.approx.low x).val, ha.lo, ha.hi, tenth, tiny, mp, margin.mono fun i => i.2]
  have d : Ev (‖y-x‖ < 1/4) := by dominance only [close, b]
  have e : Ev (radial y - radial x < m) := by
    dominance only [lip (fun z => (A.approx.low z).drift) y x, close, mp]
  evt [margin, A.work_small ha hx, d, e, A.approx.regular] with g h d e f
  have i : rad y < 1 := by price only [d, h.2, Fixed.rad_lip y x]
  exact mem_interior_iff_mem_nhds.mpr (inter_mem
    (continuous_rad.continuousAt (ge_mem_nhds i))
    ((f y trivial).continuousAt (ge_mem_nhds (by price only [e, g.2]))))

theorem work_move {b : ℋ ℝ} (h : Ev (b < a)) (hx : Ev (x ∈ work b))
    {y : ℋ (X 4)} (close : ¬ordinary.Dom ((a-b)*rimDelta) ‖y-x‖) :
    Ev (y ∈ interior (work a)) := by
  refine A.thick ha ?_ ?_ close
  · evt [h, pos] with h p; exact mul_pos (sub_pos.mpr h) p
  · evt [hx]; exact ⟨hx.1, by price only [hx.2]⟩

theorem graph : Ev (∃ f, WorkGraph a f) := by
  have mk := Ev.all (fun [Cur] => @exists_workGraph _ _ a)
  simp only [Ev.imp_iff, Ev.forall_iff] at mk
  refine mk A.approx.regular A.approx.time (fun x r => ?_) (fun x r => ?_) (fun x t i => ?_)
  · have m : Ev (gap (station.H .inner) x ≤ 0) := by
      evt [r, A.uniform.ev] with r w
      exact sub_nonpos.mpr (by price only [r, ((w.opt.horizon .inner).range x trivial).1])
    evt [A.gap_side ha m, pos] with i p
    price only [p, i.2]
  · by_contra u
    have b : Ev (x ∈ work a) := by
      evt [r, Ev.not_iff.mpr u] with r v
      exact ⟨r.le.trans (by norm_num), not_lt.mp v⟩
    obtain ⟨_, e, _, f⟩ := (r.and (A.work_small ha b)).exists
    exact f.ne e
  · have r : Ev (0.1*rimDelta ≤ radial x) := by
      evt [ha.lo, pos, i] with l p i
      exact (mul_le_mul_of_nonneg_right l p.le).trans i.ge
    exact (A.slope t r).mono fun s => (div_pos A.cert₀.pos (by norm_num)).trans_le s

include hu in
theorem work_ok : Ev (WorkProps C a) := by
  have m := Ev.all (fun [Cur] => @WorkProps.mk _ _ C a)
  simp only [Ev.imp_iff, Ev.forall_iff] at m
  refine m ?_ (fun x hx => ?_) ?_ ?_ ?_ (A.graph ha)
    (fun b l i x t => ?_) (fun x hx => ?_)
  · evt [A.approx.regular] with r
    exact (tube_closed 1).inter (isClosed_le (continuous_iff_continuousAt.mpr
      fun _ => (r _ trivial).continuousAt) continuous_const)
  · evt [A.work_small ha hx, pos, hu (102/A.q)] with m p c
    refine le_of_mul_le_mul_left (m.1.trans ?_) A.cert₀.pos
    rw [← mul_assoc, mul_comm A.q]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ A.cert₀.pos).mp c) p.le
  · exact Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun g =>
      (A.work_small ha g).mono fun i => i.2.le.trans (by norm_num)
  · evt [A.approx.time] with t
    intro x
    simp [work, t x, tube_mem, rad]
  · evt [A.near, A.well hu A.near ha] with n w
    rw [← w.full]
    exact (w.inward _ n).hCones .full
  · refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun d => A.work_move (stage l) i t ?_
    have k := i.mono fun z => sub_pos.mpr z
    simp only [Metric.mem_closedBall, dist_eq_norm] at d
    dominance only [d, hu.big, k, pos]
  · refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun d => A.thick ha ?_ (A.gap_side ha hx) ?_
    · exact pos.mono fun p => mul_pos (by norm_num) p
    · simp only [Metric.mem_closedBall, dist_eq_norm] at d
      dominance only [d, hu.big, pos, show (0:ℝ)<0.05 by norm_num]

end Hearth

/-! ### Margins between two plays

The margin in full comes from the working cylinders (`move`).
For wedge we lose a factor of the (spatial) axis distance to a
large power. -/

structure Step (z w : ℋ (ℝ → Pose cfg)) (a b : ℋ ℝ) : Prop where
  near : Ev (Nearby z)
  far : Ev (Nearby w)
  low : Stage a
  high : Stage b
  rise : Ev (a < b)
  sep : Ev (z=w ∨ a+rimDelta ≤ b)

namespace Step
variable {b : ℋ ℝ} {z w : ℋ (ℝ → Pose cfg)} (s : Step z w a b)
include s

theorem p : Ev (0 < b-a) := s.rise.mono fun i => sub_pos.mpr i
theorem bd : ordinary.Dom (b-a) 1 := by
  dominance only [s.low.lo, s.low.hi, s.high.lo, s.high.hi, tenth]

variable (A : Hearth) {x y : ℋ (X 4)}
include A

theorem shift (close : ¬ordinary.Dom ((b-a)*rimDelta) ‖y-x‖) :
    ¬ordinary.Dom ((b-a)*rimDelta) ‖chart w y - chart z x‖ := by
  have i := lip (fun t => (A.drift s.far t).1) y x
  rcases Ev.or_iff.mp s.sep with e|g
  · have q : Ev (chart w y - chart z x = chart w y - chart w x) := by evt [e]; rw [e]
    dominance only [q, close, i]
  have u : Ev (rimDelta ≤ b-a) := g.mono fun i => by price only [i]
  have g : ordinary.Dom (chart w x - chart z x) (rimDelta^3) := by
    simpa using ((A.diff s.far x).sub (A.diff s.near x)).val
  have e : Ev (chart w y - chart z x = (chart w y-chart w x)+(chart w x-chart z x)) :=
    Ev.all (sub_add_sub_cancel _ _ _).symm
  dominance only [i, close, u, pos, tiny, e, g]

theorem move (hx : Ev (x ∈ (roll z a).full))
    (close : ¬ordinary.Dom ((b-a)*rimDelta) ‖y-x‖) :
    Ev (y ∈ interior (roll w b).full) := by
  have h : Ev (chart z x ∈ work a) := by
    evt [hx, A.full_pre s.near a] with hx e
    rw [e] at hx
    exact hx
  have j := A.work_move s.high s.rise h (s.shift A close)
  evt [j, A.full_pre s.far b, (A.drift s.far y).1.uc.continuous] with j e c
  rw [e, mem_interior_iff_mem_nhds]
  exact c (mem_interior_iff_mem_nhds.mp j)

omit s A [Epoch] in
theorem rel_lip (D : Drum) (x y : X 4) : ‖D.rel y - D.rel x‖ ≤ ‖y-x‖ := by
  rw [Drum.rel, Drum.rel, sub_sub_sub_cancel_right, ← X.tail_sub]
  exact X.norm_tail_le _

omit s A [Epoch] in
/-- Suppose graph separation at x is at least β when on patch,
but at y we're at or above the graph. Then we're dominated by the angles,
and β by distance. -/
theorem cross {D : Drum} (t : D.Sound)
    (l : LipschitzOnWith 1 D.hi (Metric.closedBall 0 D.patch))
    {x y : X 4} {β : ℝ} (β0 : 0 ≤ β)
    (hx : ‖D.rel x‖ < D.patch → D.v x + β ≤ D.hi (D.θ x))
    (hy : y ∈ D.full) (p : ‖D.rel y‖ ≤ D.patch)
    (g : 0 ≤ D.hi (D.θ y)) (n : D.hi (D.θ y) ≤ D.v y)
    (i : ‖y-x‖ < D.patch/2) (j : ‖y-x‖ < ‖D.rel x‖) :
    ‖D.rel x‖ ≤ D.patch ∧ ‖D.rel x‖ ≤ ‖D.θ x‖ ∧ β ≤ 2*‖y-x‖ := by
  have k := rel_lip D x y
  have d : ‖D.rel y‖ < D.patch/2 :=
    lt_of_not_ge fun e => (t.edge y hy ⟨e, p⟩).not_ge n
  have a : ‖D.rel x‖ < D.patch := by
    price! only [abs_norm_sub_norm_le (D.rel y) (D.rel x), d, k, i]
  refine ⟨a.le, ?_⟩

  have v : |D.v y - D.v x| ≤ ‖y-x‖ := (norm_le_pi_norm (D.rel y-D.rel x) 0).trans k
  have b : dist (D.θ y) (D.θ x) ≤ ‖y-x‖ := by
    rw [dist_eq_norm, Drum.θ, Drum.θ, ← X.tail_sub]
    exact (X.norm_tail_le _).trans k
  have h {z : X 4} (hz : ‖D.rel z‖ ≤ D.patch) : D.θ z ∈ Metric.closedBall 0 D.patch := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (X.norm_tail_le _).trans hz
  constructor
  · have e := l.dist_le_mul _ (h a.le) _ (Metric.mem_closedBall_self t.patch_pos.le)
    rw [Drum.hi_zero, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul,
      Real.norm_eq_abs] at e
    price only [hx a, β0, g, n, v, j, e, D.norm_rel x]
  · have e := l.dist_le_mul _ (h p) _ (h a.le)
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at e
    price only [hx a, n, b, v, e]

theorem separation (hx : Ev (x ∈ (roll z a).wedge)) :
    Ev (let D := roll w b; ‖D.rel x‖ < D.patch → D.v x + (b-a)*D.ρ x ≤ D.hi (D.θ x)) := by
  evt [hx, s.p, rimWidth_large 100, (A.flame s.far s.high).rho (x := x)] with hx p u r
  intro D h
  let t := D.ρ x ^ barrierExp D.b
  have v : D.v x ≤ D.ρ x * ((roll z a).upper - t) := hx.2 h
  change 0 ≤ D.ρ x at r
  have k : b-a ≤ D.upper - (roll z a).upper := by
    simp only [D, roll, play]; price only [u, p]
  change _ ≤ D.ρ x * (D.upper - t)
  price only [v, mul_le_mul_of_nonneg_right k r]

omit s A in
theorem graph {B : Hearth} {D : ℋ Drum} {d e : ℋ ℝ}
    (f : B.Flame D d)
    (hx : Ev (‖D.rel x‖ < D.patch → D.v x + e * D.ρ x ≤ D.hi (D.θ x)))
    (hy : Ev (y ∈ D.full)) (p : Ev (0 < e))
    (i : Ev (‖y-x‖ < D.patch/2)) (j : Ev (‖y-x‖ < ‖D.rel x‖))
    (close : ¬ ordinary.Dom (e * ‖D.rel x‖ ^ (2*cfg.N)) ‖y-x‖) :
    Ev (‖D.rel y‖ < D.patch → D.v y < D.hi (D.θ y)) := by
  apply Ev.imp_iff.mpr
  intro h
  by_contra n
  have k : Ev (‖D.rel x‖ ≤ D.patch ∧ ‖D.rel x‖ ≤ ‖D.θ x‖ ∧ e*D.ρ x ≤ 2*‖y-x‖) := by
    have u := f.high (h.mono fun z => z.le) 0
    evt [f.sound, f.hi_lip, hx, hy, p, i, j, h, u, Ev.not_iff.mpr n]
      with t l hx hy p i j h u n
    exact cross t l (mul_nonneg p.le (t.ρ_nonneg _)) hx hy h.le (by simpa using u)
      (not_lt.mp n) i j
  have o := f.base_bar (Flame.theta (k.mono fun z => z.1))
  refine close ⟨2, ?_⟩
  evt [k, p, o, f.coord (x := x) o, f.rho (x := x)] with k p o q r
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_norm]
  refine (mul_le_mul_of_nonneg_left ?_ p.le).trans k.2.2
  refine (pow_le_pow_left₀ (norm_nonneg _) (k.2.1.trans q) _).trans ?_
  rw [← Real.rpow_mul_natCast r]
  refine (Real.rpow_le_rpow_of_exponent_ge' r o zero_le_one ?_).trans (Real.rpow_one _).le
  price only [cfg.Nα, B.winds.rates.α_small]

/-- Inflate full, keeping a graph margin thanks to `separation`. -/
theorem strict (hx : Ev (x ∈ (roll z a).wedge))
    (close : ¬ordinary.Dom ((b-a)*rimDelta * ‖(roll w b).rel x‖ ^ (2*cfg.N)) ‖y-x‖) :
    Ev (y ∈ interior (roll w b).wedge ∩ (roll w b).punct) := by
  have r : ordinary.Dom ((roll w b).rel x) 1 := by
    refine ⟨1+‖focus‖, ?_⟩
    evt [hx]
    rw [abs_one, mul_one]
    exact (norm_sub_le (X.tail x) focus).trans
      (add_le_add ((norm_le_len _).trans hx.1.1) le_rfl)
  have many : 1 ≤ ((2*cfg.N:ℕ):ℝ) := by norm_cast; have := A.winds.rates.many; omega
  have j : Ev (‖y-x‖ < ‖(roll w b).rel x‖) := by dominance only [close, s.bd, tiny, r, many]
  have u : ¬ordinary.Dom ((b-a)*rimDelta) ‖y-x‖ := by dominance only [close, r]
  have i : Ev (‖y-x‖ < rimPatch/2) := by
    dominance only [u, s.bd, pos, rimDeltaJump.small 1, rimPatchJump.pos]
  have m := s.move A (hx.mono fun i => i.1) u
  have f := A.flame s.far s.high
  have g := graph f (s.separation A hx) (m.mono fun z => interior_subset z) s.p i j
    (by dominance only [close, tiny])
  evt [m, j, g, f.sound] with m j g t
  refine ⟨t.mem_interior_wedge m g, sub_ne_zero.mp ?_⟩
  intro e
  have v := rel_lip (roll w b) x y
  rw [show (roll w b).rel y = 0 from e, zero_sub, norm_neg] at v
  exact j.not_ge v

theorem pair {C : ℋ ℝ} (p : Blow C) : Ev (RimPair C a b (roll z a) (roll w b)) := by
  let D : ℋ Drum := roll z a
  let E : ℋ Drum := roll w b
  have mp := s.p.and pos |>.mono fun i => mul_pos i.1 i.2
  have f : Ev (D.full ⊆ interior E.full) := Ev.forall_iff.mpr fun x =>
    Ev.imp_iff.mpr fun i => s.move A i (by simp only [sub_self]; dominance only [mp])
  have c : Ev (∀ x ∈ D.wedge ∩ D.punct, Metric.closedBall x
      ((b-a)*rimDelta/C * ‖E.rel x‖ ^ (2*cfg.N)) ⊆ interior E.wedge ∩ E.punct) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
      Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun t => s.strict A (hx.mono fun i => i.1) ?_
    have q : Ev (E.rel x ≠ 0) := hx.mono fun z => sub_ne_zero.mpr z.2
    simp only [Metric.mem_closedBall, dist_eq_norm] at t
    dominance +zeta only [mp, p.big, t, q]
  evt [f, c, mp, p.pos, (A.flame s.far s.high).sound] with f c mp o t
  have k : D.wedge ∩ D.punct ⊆ interior E.wedge := fun _ i =>
    (c _ i (Metric.mem_closedBall_self (by positivity))).1
  refine ⟨f, fun x i => ?_, k,
    fun _ i _ j => ⟨interior_subset (c _ i j).1, (c _ i j).2⟩⟩
  by_cases e : X.tail x = (roll w b).o
  · simpa [Drum.axis, ← e] using t.axis_mem_wedge (x 0)
  · exact interior_subset (k ⟨i, e⟩)

end Step

/-! ### Collecting the estimates -/

namespace Hearth
variable (A : Hearth) {C : ℋ ℝ} (w : Blow C)
include A

theorem echo (a : ℋ ℝ) : Ev (Periodic (drum a).r Δ) := by
  evt [A.approx.time, A.per, A.uniform.ev] with q e s
  intro x
  simp only [drum, play]
  have i : station.orbit.phi (x + X.cons Δ 0) = station.orbit.phi x + X.cons Δ 0 :=
    by rw [← e]; exact s.echo.chart _
  rw [i, q _]

include w

theorem rim : Ev (RimAt C) := by
  have lip : Ev (∀ x y, dist (radial x) (radial y) ≤ C * dist x y) := by
    simp only [Ev.forall_iff]
    exact big_lip w (fun x => (A.approx.low x).drift)
  have r := Ev.all (fun [Cur] => @RimAt.mk _ _ C)
  -- avoid splitting existing hypotheses
  have r := Ev.mp (w 1) r
  have r := Ev.mp pos r
  have r := Ev.mp A.approx.regular r
  have r := Ev.mp A.approx.space r
  have r := Ev.mp A.approx.time r
  have r := Ev.mp lip r
  have r := Ev.mp A.approx.outer r
  have r := Ev.mp A.inner r
  have r := Ev.mp A.approx.overlap r
  simp only [Ev.forall_iff, Ev.imp_iff] at r
  refine r ?_ ?_ (fun _ a => A.work_ok w (stage a)) A.near (fun _ z => A.fits z w)
    (fun _ z _ a => A.well w z (stage a)) ?_ A.echo ?_
  · intro x p m
    have b : Ev (C⁻¹ ≤ A.q / 4) := by dominance only [w.big, A.cert₀.pos]
    exact (b.and (A.slope p m)).mono fun i => i.1.trans i.2
  · intro x p m g e t
    have i := A.speed w p m e t
    simpa only [Ev.forall_iff, Ev.imp_iff] using i
  · intro _ _ z y _ a _ b i j
    exact Step.pair ⟨z, y, stage a, stage b, i, j⟩ A w
  intro _ a x i
  evt [(A.flame A.near (stage a)).inside, i] with g i
  exact (g _ i).1

end Hearth
end

-- end internal

/-! ### Main results -/

public section

/-- One extra level for interior smoothness transfers. -/
theorem rims_extra : Usually (∃ C : ℝ, Ev (
    RimAt C ∧ WellPlayed C station.orbit.pose 101 (drum 101) ∧
      RimPair C 100 101 (drum 100) (drum 101))) := /-impl-/ by
  generic epoch =>
    obtain ⟨A⟩ := demand% hearth
    refine Exists.imp (fun _ => And.right) (Wrap.cost ?_)
    intro c p
    have k : Stage 101 := Ev.all ⟨by norm_num, le_rfl⟩
    have s : Step station.orbit.pose station.orbit.pose 100 101 :=
      ⟨A.near, A.near, Ev.all ⟨by norm_num, by norm_num⟩, k,
        Ev.const_iff.mpr (by norm_num), Ev.all (.inl rfl)⟩
    exact (A.rim p).and ((A.well p A.near k).and (s.pair A p))

/-- Choice of scales and working domains. -/
theorem rims : Usually Rims := /-impl-/ by
  generic epoch =>
    obtain ⟨A⟩ := demand% hearth
    obtain ⟨c, m⟩ := demand% rims_extra
    refine rims_of_point ⟨c, m.mono fun i => i.1⟩ (fun w x => ?_)
    dominance! only [(A.approx.high x).bound_one w le_top]

/-- Transfer guards to new matrix with power-size difference.
Near axis, above lower graph, supply a Taylor polynomial as in
`Wedge.Stock`. -/
theorem play_guard : Usually (∀ (z : ℋ (ℝ → Source.Pose cfg)), Ev (Nearby z) →
    ∀ a : ℋ ℝ, Ev (a ∈ levels) →
    let D : ℋ Drum := play (Source.chart z) a
    ∀ (p : ℋ (X 4)) (m : ℋ (Mat 4)), Ev (p ∈ D.full) → Ev m.Symm →
      ¬ K.g.Dom (1 : ℋ ℝ) (dist m (station.orbit.aligned p)) →
      Drum.Supply K.g cfg D m p →
      Ev (D.GuardsAt (rimDelta^2) m p)) := /-impl-/ by
  generic epoch =>
    intro z hz a ha D p m hp hm he hg
    have h := demand% rims
    refine h.guard (demand% rates_good) (by dominance only [h.widthMag]) hz ha hp hm
      (by dominance only [he, h.deltaMag]) ?_ hg
    obtain ⟨C, t⟩ := demand% station_aligned
    exact .of_temporalSize_le (C := C) (by evt [hp, t]; exact (t p hp.1).1)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
