module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Gas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Flow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Short-flight transport: crossing geometry

First part of the finite-flight gas engine: CLK S4 (including
the core turn) and third patch of S6. Width is standard; the
profile path is infinitely slow.

We trace to a section. In the third patch this is the anchor. In the
core we use the velocity section from S4, with infinitesimal positive
tilt. Both cases admit an increasing section function, strongly
transverse throughout a broad energy band. To find a hit, argue by
continuation in a closed chamber (including a wedge constraint if
starting in that wedge). Any segment in the chamber has limited
duration; the limiting energy is constant on such a segment by
`Patch.Trial.link`. At no pre-hit endpoint can the chamber constraints
prevent continuing.

All "limited" statements here can be pointwise: we need a few estimates
uniform in trials in the end but can recover these later.

Roadmap:

* `Book` keeps together the rolling parameter, data, late threshold and
  tilt — enough for the gas operation to be defined (`Book.run`, second
  part). `Ready` and `Setup` are our full ultrafilter-scale hypotheses
  before/after choosing a trial potential.
* `Wide` and `Mask` include membership in the patch plus energy conditions
  with margins 0.2 and 0.1. The energy here uses **frozen** geometry.
  The section function `F` in the core is
  (frozen velocity − tilt)/(square root of phase momentum variable).
* `Setup.strong`: transversality. `reach_hit`: continuation principle.
  `Book.Prepared.find_hit`: hit under geometric hypotheses;
  `Setup.prepared` verifies them, including that patch walls cannot block
  (`Setup.walls`); e.g. at the right edge of core we are away from turns.
  `late` defines the diagonal wedge barrier with the same tilt as in
  the section; `Book.later` uses exactly this coincidence.
* `Book.Tested.visit`: local formula by section hits;
  `Book.Tested.receives`: agreement on section;
  `Setup.signal`: transfer frozen limiting gas behavior.
* `Ready.cost`: a uniform cost bound by saturation. With the flow
  estimates this suffices for uniform bounds, including gas derivatives.
  `Setup.meets` and `Controlled.Sufficient.compare` then give comparison
  (choosing a sufficiently high exponential weight).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Finite

set_option autoImplicit false

noncomputable section
open scoped FilterAll

open Set Filter
open scoped Topology ContDiff FastInstances

section
open Ultra.Extensions
open Ultra

/-! ## Phase geometry -/

variable {P : Patch}

def cap (P : Patch) : ℝ :=
  if P.region = .core then 2 else 3000

/-- Signed cutoff slack for an absolute energy band with margin `r`. -/
def gap (P : Patch) (r q z : ℝ) : ℝ :=
  min (|z^2/2-q| - (1-r)*z) ((cap P+r)*z - |z^2/2-q|)

def vel (P : Patch) (x y z : ℝ) : ℝ :=
  (P.model x).q y + z^2/2

def sectionFn (P : Patch) (w : ℝ × Phase) : ℝ :=
  if P.region = .core then
    ((P.model w.2.1.1).q w.2.1.2 + w.2.2/2 - w.1) / √w.2.2
  else w.2.1.2 - P.box.a w.2.1.1

structure Book (P : Patch) where
  p : ℝ → ℝ
  d : Data
  H : ℝ
  θ : ℝ

namespace Book
variable (b : Book P)

abbrev D := P.box.along b.p

def seg (X : Phase) : Prop := X.1.2 ∈ b.D.seg X.1.1

def inside (X : Phase) : Prop := X.1.2 ∈ b.D.inside X.1.1

def shift (X : Phase) : Phase := ((b.p X.1.1,X.1.2),X.2)

def q (X : Phase) : ℝ := (P.model (b.p X.1.1)).q X.1.2

def band (r : ℝ) (X : Phase) : ℝ := gap P r (b.q X) (√X.2)

def F (X : Phase) : ℝ := sectionFn P (b.θ,b.shift X)

def late (t : ℝ × ℝ) := b.θ*(t.1-b.H) - |t.2-b.D.a t.1|

def W : Set (ℝ × ℝ) := {t | t.2 ∈ b.D.seg t.1 ∧ 0 ≤ b.late t}

structure Wide (X : Phase) : Prop where
  seg : b.seg X
  cut : 0 ≤ b.band 0.2 X

end Book

structure Brief (P : Patch) : Prop where
  safe : P.Safe
  kind : P.region = .core ∨ P.region = .third

structure Ready (b : Hy (Book P)) : Prop
    extends Brief P where
  slowData : P.Input b.p b.d b.H
  pos : Ev (0 < b.θ)
  tiny : Near (𝓝 0) b.θ

structure Setup (b : Hy (Book P)) (B : ℝ) (v : Hy Pot) : Prop
    extends Ready b where
  trial : P.Trial b.p b.W B v

variable {r r' q x y z : ℝ}

lemma gap_energy (hz : 0 < z) :
    0 ≤ gap P r q z ↔
      |Radial.energy q z| ∈ Icc (1-r) (cap P+r) := by
  rw [gap, le_min_iff, sub_nonneg, sub_nonneg, Radial.energy, abs_div,
    abs_of_pos hz, mem_Icc, le_div_iff₀ hz, div_le_iff₀ hz]

lemma gap_strict (hg : 0 ≤ gap P r q z) (hz : 0 < z) (hr : r < r') :
    0 < gap P r' q z := by
  rw [gap, le_min_iff] at hg
  rw [gap, lt_min_iff]
  constructor <;> linarith only [hg, mul_lt_mul_of_pos_right hr hz]

lemma gap_upper (hg : 0 ≤ gap P 0.2 q z) (hq : q ≤ 20) : z ≤ 10000 := by
  by_contra! hz
  have h : cap P ≤ 3000 := by unfold cap; split <;> norm_num
  rw [gap, le_min_iff] at hg
  have hz0 : 0 ≤ z := by linarith only [hz]
  linarith only [hg.2, le_abs_self (z^2/2-q), mul_le_mul_of_nonneg_right h hz0,
    mul_le_mul_of_nonneg_right hz.le hz0, hq, hz]

lemma gap_pos (hg : 0 ≤ gap P r q z) (hz : 0 ≤ z) (hq : q ≠ 0) : 0 < z := by
  refine hz.lt_of_ne ?_
  rintro rfl
  rw [gap, le_min_iff] at hg
  simp [hq] at hg

lemma gap_core (hg : 0 ≤ gap P 0.2 q z) (hc : P.region = .core) : -3 < q := by
  rw [gap, cap, ite_eq_left hc, le_min_iff] at hg
  linarith only [hg.2, le_abs_self (z^2/2-q), sq_nonneg (z-2.2)]

namespace Brief

lemma short (h : Brief P) : ¬ P.region.IsStrip := by
  rcases h.kind with hr|hr <;> simp [hr, Region.IsStrip]

lemma side (h : Brief P) : P.region.side = .I := by
  rcases h.kind with hr|hr <;> rw [hr] <;> rfl

lemma off (h : Brief P) (hy : y ∈ P.box.seg x) : y ≠ P.center x :=
  h.safe.off h.short hy

lemma q_ne (h : Brief P) (hy : y ∈ P.box.seg x) : (P.model x).q y ≠ 0 :=
  h.safe.q_ne hy (h.off hy)

lemma cd_q (h : Brief P) (hy : y ∈ P.box.seg x) :
    ContDiffAt ℝ P.route.m (fun t : ℝ × ℝ => (P.model t.1).q t.2) (x,y) :=
  ((h.safe.zone hy).regular (h.off hy)).q.of_le (by exact_mod_cast P.route.m_le_n)

lemma core_low (h : Brief P) (hy : y ≤ -4) :
    (P.model x).q y ≤ -4 := by
  simp only [Patch.model, h.side, Route.profile, ((P.route.roll.frozen x).core y hy).q]
  linarith only [hy, sq_nonneg (y+4)]

lemma right (h : Brief P) (hr : P.region = .core) (hy : y = P.box.right x)
    (hz : 0 < z) (hg : 0 ≤ gap P 0.2 ((P.model x).q y) z) : vel P x y z ≠ 0 := by
  have hc : |y-P.center x| ≤ 2*P.ε := by
    simp only [hy, Patch.box, hr, abs_le]
    constructor <;> linarith only [h.safe.pos]
  have hq : -(1/4) < (P.model x).q y := (abs_lt.mp (h.safe.collar _ _ _ hc).2).1
  intro he
  rw [vel, add_eq_zero_iff_eq_neg] at he
  rw [he, gap, le_min_iff, sub_neg_eq_add, abs_of_nonneg (by positivity)] at hg
  have hz' : 0.8 ≤ z := (mul_le_mul_iff_of_pos_right hz).mp (by linarith only [hg.1])
  linarith only [pow_le_pow_left₀ (by norm_num) hz' 2, hq, he]

lemma widen {b : Book P} {X} (h : Brief P) (hs : b.seg X)
    (hg : 0 ≤ b.band 0.1 X) : b.Wide X :=
  ⟨hs, (gap_strict hg (gap_pos hg (Real.sqrt_nonneg _) (h.q_ne hs)) (by norm_num)).le⟩

end Brief

variable {b : Hy (Book P)} {B : ℝ} {v : Hy Pot} {X : Hy Phase}

structure Spot (b : Hy (Book P)) (X : Hy Phase) (x y z : ℝ) : Prop where
  fr : P.Frame b.p X.1.1 X.1.2 x y
  pos : 0 < z
  u : Near (𝓝 (z^2)) X.2

lemma band_near (h : Brief P) (fr : P.Frame b.p X.1.1 X.1.2 x y)
    (hz : Near (𝓝 z) √X.2) (r) :
    Near (𝓝 (gap P r ((P.model x).q y) z)) (b.band r X) := by
  have ha := (((hz.pow 2).div (.const _) (by norm_num : (2:ℝ) ≠ 0)).sub (fr.q h.safe)).absR
  exact (ha.sub ((Near.const _).mul hz)).min (((Near.const _).mul hz).sub ha)

lemma Ready.spot (h : Ready b) (hX : Ev (b.Wide X)) :
    ∃ x y z, Spot b X x y z := by
  have hs : Ev (b.seg X) := filter_all _ => (¡hX).seg
  obtain ⟨x,y,fr⟩ := P.frame h.slowData.slow hs
  have hg : Ev (0 ≤ b.band 0.2 X) := filter_all _ => (¡hX).cut
  have hm : Ev (√X.2 ∈ Icc 0 10000) := filter_all _ =>
    ⟨Real.sqrt_nonneg _, gap_upper ¡hg (h.safe.zone ¡hs).q_le⟩
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_near hm
  have hp := gap_pos ((Near.const _).le (band_near h.toBrief fr hz' _) hg) hz.1 (h.q_ne fr.seg)
  exact ⟨_,_,_, fr, hp, (hz'.pow 2).congr
    (filter_all _ => Real.sq_sqrt (Real.sqrt_pos.mp ¡(hz'.ev_pos hp)).le)⟩

namespace Spot

lemma seg (s : Spot b X x y z) : Ev (b.seg X) := s.fr.mem

lemma z_near (s : Spot b X x y z) : Near (𝓝 z) √X.2 := by
  simpa only [Real.sqrt_sq s.pos.le] using s.u.sqrtR

lemma shift (s : Spot b X x y z) :
    Near (𝓝 ((x,y),z^2)) (b.shift X) :=
  s.fr.pair.prodMk s.u

lemma band (s : Spot b X x y z) (h : Brief P) (r) :
    Near (𝓝 (gap P r ((P.model x).q y) z)) (b.band r X) :=
  band_near h s.fr s.z_near _

lemma limit (s : Spot b X x y z) (h : Brief P) (hg : Ev (0 ≤ b.band r X)) :
    0 ≤ gap P r ((P.model x).q y) z :=
  (Near.const _).le (s.band h r) hg

lemma near_vel (s : Spot b X x y z) (h : Setup b B v) :
    Near (𝓝 (vel P x y z)) (v.q X.1 + X.2/2) :=
  (h.trial.near_q s.fr).add (s.u.div (.const _) (by norm_num))

end Spot

/-! ## The section function is strongly increasing

We only need positivity on the broad band inside the box,
where roots of u are positive with positive standard part.
Use a moving-parameter calculus to reduce its speed
on trial rays to the frozen speed.
-/

open ContinuousLinearMap

def shiftD (d : ℝ) : Phase →L[ℝ] (ℝ × Phase) :=
  let t := fst ℝ (ℝ × ℝ) ℝ
  let a := (fst ℝ ℝ ℝ).comp t
  let y := (snd ℝ ℝ ℝ).comp t
  let u := snd ℝ (ℝ × ℝ) ℝ
  prodL ℝ (0, prodL ℝ (prodL ℝ (d • a,y),u))

lemma shiftD_cont : Continuous shiftD := by unfold shiftD; fun_prop

lemma shift_has {b : Book P} (hp : ContDiff ℝ P.route.m b.p) (X) :
    HasFDerivAt (fun X => (b.θ,b.shift X)) (shiftD (deriv b.p X.1.1)) X := by
  have hd := (hp.differentiable P.route.m_ne X.1.1).hasDerivAt
  have ha := hasFDerivAt_id (𝕜 := ℝ) (x := X)
  exact (hasFDerivAt_const ..).prodMk
    (((hd.comp_hasFDerivAt (f := fun x : Phase => x.1.1) _ ha.fst.fst).prodMk ha.fst.snd).prodMk ha.snd)

lemma shift_cd {b : Book P} (hp : ContDiff ℝ P.route.m b.p) :
    ContDiff ℝ P.route.m (fun X => (b.θ,b.shift X)) := by
  unfold Book.shift; fun_prop

lemma Spot.pull (s : Spot b X x y z) (h : Ready b)
    {f : (ℝ × Phase) → ℝ} (hf : ContDiffAt ℝ P.route.m f (0,(x,y),z^2)) :
    Ev (ContDiffAt ℝ P.route.m (fun X => f (b.θ,b.shift X)) X) ∧
    Near (𝓝 ((fderiv ℝ f (0,(x,y),z^2)).comp (shiftD 0)))
      (fderiv ℝ (fun X => f (b.θ,b.shift X)) X) := by
  have hp := h.slowData.slow
  have hn := h.tiny.prodMk s.shift
  have hd := hn.ev (hf.eventually (by simp))
  refine ⟨filter_all _ => (¡hd).comp X (shift_cd ¡hp.cd).contDiffAt, ?_⟩
  have h₁ := hn.map_nhds (hf.continuousAt_fderiv P.route.m_ne)
  have h₂ := (hp.deriv_near X.1.1).map_nhds shiftD_cont.continuousAt
  refine ((h₁.prodMk h₂).map_nhds
    (continuous_fst.clm_comp continuous_snd).continuousAt).congr ?_
  exact filter_all _ => (((¡hd).differentiableAt P.route.m_ne).hasFDerivAt.comp X
    (shift_has ¡hp.cd X)).fderiv.symm

def tangent (P : Patch) (x y z : ℝ) : Phase :=
  ((1, vel P x y z), -2*(P.model x).k y*z^2)

lemma section_cd (h : Brief P) (hy : y ∈ P.box.seg x) (hz : 0 < z) :
    ContDiffAt ℝ P.route.m (sectionFn P) (0,(x,y),z^2) := by
  unfold sectionFn
  split
  · exact ((((h.cd_q hy).comp (f := fun v : ℝ × Phase => v.2.1) (0,(x,y),z^2) contDiffAt_snd.fst).add
      (contDiffAt_snd.snd.div_const _)).sub contDiffAt_fst).div
      (contDiffAt_snd.snd.sqrt (by dsimp; positivity)) (by dsimp; positivity)
  · exact contDiffAt_snd.fst.snd.sub ((P.cd_a.comp (by fun_prop)).contDiffAt)

lemma section_fast (h : Brief P) (hy : y ∈ P.box.seg x) (hz : 0 < z) :
    0 < fderiv ℝ (sectionFn P) (0,(x,y),z^2) (shiftD 0 (tangent P x y z)) := by
  let k := (P.model x).k y
  let w := vel P x y z
  let u := -2*k*z^2
  let path (t : ℝ) : ℝ × Phase := (0,(x,y+t*w),z^2+t*u)
  have d (c s : ℝ) : HasDerivAt (fun t => c+t*s) s 0 :=
    (((hasDerivAt_id' 0).mul_const s).const_add c).congr_deriv (one_mul s)
  have dp : HasDerivAt path (shiftD 0 (tangent P x y z)) 0 := by
    change HasDerivAt path (0,(0*(1:ℝ),w),u) 0
    rw [zero_mul]
    exact (hasDerivAt_const _ _).prodMk (((hasDerivAt_const _ _).prodMk (d _ _)).prodMk (d _ _))
  have dc := section_cd h hy hz
  have ep : path 0 = (0,(x,y),z^2) := by simp [path]
  rw [← ep] at dc ⊢
  have ds := (dc.differentiableAt P.route.m_ne).hasFDerivAt.comp_hasDerivAt _ dp
  by_cases hr : P.region = .core
  · have dq : HasDerivAt (P.model x).q (-k) (y+0*w) := by
      rw [zero_mul,add_zero]; exact (h.safe.frozen hy).dq
    have dru := d (z^2) u
    have hu : 0 < z^2+0*u := by rw [zero_mul,add_zero]; positivity
    have num := ((dq.comp (h := fun t => y+t*w) _ (d _ _)).add (dru.div_const 2)).sub_const 0
    have val := num.div (dru.sqrt hu.ne') (Real.sqrt_pos.mpr hu).ne'
    rw [ds.unique (by simp only [Function.comp_def, sectionFn, ite_eq_left hr]; exact val)]
    simp only [Pi.add_apply, Function.comp_apply, zero_mul, add_zero, Real.sqrt_sq hz.le]
    have hk : 0 < -k := neg_pos.mpr (h.safe.core_k hr hy)
    apply lt_of_lt_of_eq (mul_pos hk hz)
    unfold w vel u; field_simp; ring
  · have hq := h.safe.third_q (h.kind.resolve_left hr) hy
    have dw : HasDerivAt (sectionFn P ∘ path) w 0 := by
      simp only [Function.comp_def, sectionFn, ite_eq_right hr]
      exact (d y w).sub_const (P.box.a x)
    rw [ds.unique dw]
    unfold w vel
    positivity

def Cross (b : Book P) (v : Pot) (X : Phase) : Prop :=
  ContDiffAt ℝ P.route.m b.F X ∧ 0 < v.speed b.F X

structure Strong (b : Hy (Book P)) (v : Hy Pot) (X : Hy Phase) : Prop where
  cross : Ev (Cross b v X)
  height : b.F X ≲ 1
  slope : (v.speed b.F X)⁻¹ ≲ 1
  diff : ‖fderiv ℝ b.F X‖ ≲ 1

lemma Spot.F (s : Spot b X x y z) (h : Ready b) :
    Near (𝓝 (sectionFn P (0,(x,y),z^2))) (b.F X) :=
  (h.tiny.prodMk s.shift).map_nhds (section_cd h.toBrief s.fr.seg s.pos).continuousAt

lemma Setup.strong (h : Setup b B v) (hw : Ev (b.Wide X)) :
    Strong b v X := by
  obtain ⟨x,y,z,s⟩ := h.spot hw
  have ha : Near (𝓝 (tangent P x y z)) (v.field X) :=
    ((Near.const _).prodMk (s.near_vel h)).prodMk
      (((Near.const _).mul (h.trial.near_k s.fr)).mul s.u)
  have hh := section_fast h.toBrief s.fr.seg s.pos
  obtain ⟨hc, hd⟩ := s.pull h.toReady (section_cd h.toBrief s.fr.seg s.pos)
  have hs := hd.clm_apply ha
  exact ⟨ev_and.mpr ⟨hc, hs.ev_pos hh⟩, (s.F h.toReady).limitedR,
    (hs.inv hh.ne').limitedR, hd.norm.limitedR⟩

/-! ## A chamber crossing principle

Minimize the squared section value over reachable times, meaning
times joined to the start within a closed chamber. If the minimum
is positive, every active inequality allows a short step decreasing
that value, impossible.
-/

section Crossing

variable {K : ℝ → Prop} {s t f : ℝ}

def Reach (K : ℝ → Prop) (s t : ℝ) := ∀ r ∈ uIcc s t, K r

lemma Reach.self (hk : K s) : Reach K s s := by simpa [Reach]

lemma Reach.right (h : Reach K s t) : K t := h _ right_mem_uIcc

lemma Reach.sub (h : Reach K s t) {u} (hu : u ∈ uIcc s t) : Reach K s u :=
  fun _ hx => h _ (uIcc_subset_uIcc_left hu hx)

lemma Reach.trans (h : Reach K s t) {u} (h' : Reach K t u) : Reach K s u :=
  fun _ hx => (uIcc_subset_uIcc_union_uIcc hx).elim (h _) (h' _)

lemma reach_closed (hK : IsClosed {r | K r}) : IsClosed {t | Reach K s t} := by
  simp_rw [Reach, ← segment_eq_uIcc, segment_eq_image, forall_mem_image, ofPred_forall]
  refine isClosed_iInter fun θ => isClosed_iInter fun _ => ?_
  exact hK.preimage (show Continuous (fun t => (1-θ) • s + θ • t) by fun_prop)

def nudge (t f d : ℝ) := t - d*f

lemma nudge_near (t f : ℝ) :
    Tendsto (nudge t f) (𝓝[>] 0) (𝓝 t) := by
  have : Continuous (nudge t f) := by unfold nudge; fun_prop
  simpa [nudge] using this.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))

lemma nudge_rise {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' t)
    (h : f*g' < 0) : ∀ᶠ d in 𝓝[>] 0, g t < g (nudge t f d) := by
  have he : nudge t f 0 = t := by simp [nudge]
  have hd : HasDerivAt (nudge t f) (-f) 0 :=
    ((hasDerivAt_const 0 t).sub ((hasDerivAt_id' 0).mul_const f)).congr_deriv (by ring)
  have dn := (show HasDerivAt g g' (nudge t f 0) from he.symm ▸ hg).comp 0 hd
  filter_upwards [dn.tendsto_slope_zero_right.eventually
    (lt_mem_nhds (show 0 < g' * -f by linarith only [h])), self_mem_nhdsWithin] with d hp hd
  simp only [Function.comp_apply, zero_add, he, smul_eq_mul] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (inv_nonneg.mpr (le_of_lt hd)))

def Inward (t f : ℝ) (g : ℝ → ℝ) : Prop :=
  0 < g t ∨ ∃ g', HasDerivAt g g' t ∧ f*g' < 0

lemma Inward.nudge_ok {g : ℝ → ℝ} (h : Inward t f g)
    (hc : ContinuousAt g t) (hp : 0 ≤ g t) : ∀ᶠ d in 𝓝[>] 0, 0 ≤ g (nudge t f d) := by
  rcases h with h|⟨g',hd,h⟩
  · exact (nudge_near ..).eventually (hc (le_mem_nhds h))
  · exact (nudge_rise hd h).mono (fun _ => hp.trans ∘ le_of_lt)

lemma Inward.zero {g : ℝ → ℝ} (h : Inward t f g) (hf : f = 0) : 0 < g t := by
  simpa [Inward, hf] using h

lemma Inward.interior {g : ℝ → ℝ} (h : Inward t f g)
    (hp : ∀ᶠ r in 𝓝 t, 0 ≤ g r) : 0 < g t := by
  rcases h with h|⟨g',hd,h⟩
  · exact h
  refine hp.self_of_nhds.lt_of_ne fun he => ?_
  have hm : IsLocalMin g t := hp.mono fun _ h => he.ge.trans h
  rw [hm.hasDerivAt_eq_zero hd, mul_zero] at h
  exact lt_irrefl _ h

lemma reach_hit (F : ℝ → ℝ) (D : ℝ)
    (hK : IsClosed {r | K r}) (hs : K s)
    (hD : ∀ t, Reach K s t → |t-s| ≤ D)
    (hd : ∀ t, Reach K s t → ∃ r, HasDerivAt F r t ∧ 0 < r)
    (hn : ∀ t, Reach K s t → F t ≠ 0 → ∀ᶠ d in 𝓝[>] 0, K (nudge t (F t) d)) :
    ∃ t, Reach K s t ∧ F t = 0 := by
  have hc : IsCompact {t | Reach K s t} :=
    (isCompact_closedBall s D).of_isClosed_subset (reach_closed hK) (fun t => hD t)
  have cont : ContinuousOn F {t | Reach K s t} := fun t ht =>
    (hd t ht).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨t,ht,hm⟩ := hc.exists_isMaxOn ⟨s,Reach.self hs⟩ (cont.mul cont).neg
  change Reach K s t at ht
  refine ⟨t,ht,?_⟩
  by_contra he
  obtain ⟨r,hf,hp⟩ := hd t ht
  obtain ⟨d,dp,hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((nudge_rise (f := F t) (hf.mul hf).neg (by
      linarith only [mul_pos (sq_pos_of_ne_zero he) hp])).and (hn t ht he))
  refine (hδ ⟨dp,le_rfl⟩).1.not_ge (hm (ht.trans ?_))
  have h : Continuous (nudge t (F t)) := by unfold nudge; fun_prop
  intro u hu
  obtain ⟨a,ha,rfl⟩ := intermediate_value_uIcc (a := 0) (b := d) h.continuousOn
    (by simpa [nudge] using hu)
  rw [uIcc_of_le (le_of_lt dp)] at ha
  rcases ha.1.eq_or_lt with he|he
  · simpa [← he,nudge] using ht.right
  · exact (hδ ⟨he,ha.2⟩).2

end Crossing

/-! ## The chamber and flights -/

namespace Book
section Real
variable (b : Book P)

def lo (X : Phase) := X.1.2 - b.D.left X.1.1

def hi (X : Phase) := b.D.right X.1.1 - X.1.2

structure Mask (X : Phase) : Prop where
  seg : b.seg X
  cut : 0 ≤ b.band 0.1 X

def Stays (v : Pot) (X : Phase) (t : ℝ) : Prop :=
  ∀ r ∈ uIcc X.1.1 t, b.Wide (v.fly X r)

structure Hit (v : Pot) (X : Phase) (t : ℝ) : Prop where
  stays : b.Stays v X t
  sec : b.F (v.fly X t) = 0
  wedge : X.1 ∈ b.W → ∀ r ∈ uIcc X.1.1 t, (v.fly X r).1 ∈ b.W

structure Pointing (v : Pot) (X : Phase) (t : ℝ) : Prop where
  lower : Inward t (b.F (v.fly X t)) (fun r => b.lo (v.fly X r))
  upper : Inward t (b.F (v.fly X t)) (fun r => b.hi (v.fly X r))
  later : (v.fly X t).1 ∈ b.W → b.F (v.fly X t) ≠ 0 →
    Inward t (b.F (v.fly X t)) (fun r => b.late (v.fly X r).1)

structure Calm : Prop extends Brief P where
  cd : ContDiff ℝ P.route.m b.p
  pos : 0 < b.θ

structure Prepared (B : ℝ) (v : Pot) : Prop extends b.Calm where
  good : v.Good B
  cross : ∀ X, b.Wide X → Cross b v X
  walls : ∀ X t, b.Wide (v.fly X t) → b.Pointing v X t
  trim : ∀ X t, b.Mask X → b.Stays v X t →
    |t-X.1.1| ≤ b.θ⁻¹ ∧ 0 < b.band 0.2 (v.fly X t)

variable {b} {v : Pot} {X : Phase} {t : ℝ}

lemma Mask.wide (h : b.Mask X) (hP : Brief P) : b.Wide X := hP.widen h.seg h.cut

lemma seg_iff : b.seg X ↔ 0 ≤ b.lo X ∧ 0 ≤ b.hi X := by
  rw [lo, hi, sub_nonneg, sub_nonneg]; rfl

lemma inside_iff : b.inside X ↔ 0 < b.lo X ∧ 0 < b.hi X := by
  rw [lo, hi, sub_pos, sub_pos]; rfl

lemma Stays.ending (h : b.Stays v X t) : b.Wide (v.fly X t) :=
  h _ right_mem_uIcc

lemma Stays.sub (h : b.Stays v X t) {u} (hu : u ∈ uIcc X.1.1 t) : b.Stays v X u :=
  Reach.sub h hu

namespace Calm

lemma reg (h : b.Calm) : b.D.Regular :=
  h.safe.regular.along h.cd.continuous

lemma cont_q (h : b.Calm) (hs : b.seg X) : ContinuousAt b.q X :=
  (h.cd_q hs).continuousAt.comp_of_eq
    (f := fun X : Phase => (b.p X.1.1,X.1.2)) ((h.cd.continuous.continuousAt.comp
      continuousAt_fst.fst).prodMk continuousAt_fst.snd) rfl

lemma cont_band (h : b.Calm) (hs : b.seg X) (r) : ContinuousAt (b.band r) X := by
  have := h.cont_q hs
  unfold band gap; fun_prop

lemma closed_wide (h : b.Calm) : IsClosed {X | b.Wide X} := by
  have e : {X | b.Wide X} = {X | b.seg X} ∩ (b.band 0.2 ⁻¹' Ici 0) :=
    Set.ext fun _ => ⟨fun h => ⟨h.seg,h.cut⟩, fun h => ⟨h.1,h.2⟩⟩
  rw [e]
  exact ContinuousOn.preimage_isClosed_of_isClosed
    (fun _ hs => (h.cont_band hs _).continuousWithinAt)
    (h.reg.isClosed.preimage continuous_fst) isClosed_Ici

lemma cont_late (h : b.Calm) : Continuous b.late :=
  (continuous_const.mul (continuous_fst.sub continuous_const)).sub
    ((continuous_snd.sub (h.reg.cont.comp continuous_fst)).abs)

lemma after (h : b.Calm) {t} (ht : t ∈ b.W) : b.H ≤ t.1 :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((abs_nonneg _).trans (sub_nonneg.mp ht.2)) h.pos)

end Calm

namespace Prepared

lemma along (h : b.Prepared B v) (hw : b.Wide (v.fly X t)) :
    HasDerivAt (fun r => b.F (v.fly X r)) (v.speed b.F (v.fly X t)) t :=
  h.good.deriv_speed ((h.cross _ hw).1.differentiableAt P.route.m_ne)

lemma find_hit (h : b.Prepared B v) (hs : b.Mask X) : ∃ t, b.Hit v X t := by
  let K (r : ℝ) := b.Wide (v.fly X r) ∧ (X.1 ∈ b.W → 0 ≤ b.late (v.fly X r).1)
  have cf : Continuous (v.fly X) := continuous_iff_continuousAt.mpr
    fun _ => (h.good.deriv_fly ..).continuousAt
  have cl := h.cont_late.comp cf.fst
  have ck : IsClosed {r | K r} := by
    unfold K; rw [ofPred_and, ofPred_forall]
    exact (h.closed_wide.preimage cf).inter (isClosed_iInter fun _ =>
      isClosed_le continuous_const cl)
  have ks : K X.1.1 := by
    unfold K; rw [Pot.fly_self]; exact ⟨hs.wide h.toBrief, fun hw => hw.2⟩
  have stay t (ht : Reach K X.1.1 t) : b.Stays v X t := fun _ hr => (ht _ hr).1
  refine (reach_hit (fun t => b.F (v.fly X t)) b.θ⁻¹ ck ks
    (fun t ht => (h.trim X t hs (stay t ht)).1)
    (fun _ ht => ⟨_, h.along ht.right.1, (h.cross _ ht.right.1).2⟩) ?_).imp
      (fun t h => ⟨stay t h.1, h.2, fun h0 _ hl => ⟨(h.1 _ hl).1.seg,(h.1 _ hl).2 h0⟩⟩)
  intro t ht hf
  have hw := ht.right.1
  have hx := h.walls X t hw
  obtain ⟨a,c⟩ := seg_iff.mp hw.seg
  have hl : Continuous (fun t => b.lo (v.fly X t)) :=
    cf.fst.snd.sub (h.reg.left.comp cf.fst.fst)
  have hu : Continuous (fun t => b.hi (v.fly X t)) :=
    (h.reg.right.comp cf.fst.fst).sub cf.fst.snd
  refine eventually_and.mpr ⟨?_, ?_⟩
  · have hh := (h.cont_band hw.seg 0.2).comp cf.continuousAt
    filter_upwards [hx.lower.nudge_ok hl.continuousAt a,
      hx.upper.nudge_ok hu.continuousAt c, (nudge_near t (b.F (v.fly X t))).eventually
        (hh (le_mem_nhds (h.trim _ _ hs (stay t ht)).2))] with _ h1 h2 h3
    exact ⟨seg_iff.mpr ⟨h1,h2⟩, h3⟩
  · by_cases hx0 : X.1 ∈ b.W
    · have hy := ht.right.2 hx0
      exact ((hx.later ⟨hw.seg,hy⟩ hf).nudge_ok cl.continuousAt hy).mono (fun _ h _ => h)
    · exact .of_forall (fun _ h => (hx0 h).elim)

lemma lands (h : b.Prepared B v) (ht : b.Hit v X t) : b.inside (v.fly X t) := by
  have hp := h.walls X t ht.stays.ending
  exact inside_iff.mpr ⟨hp.lower.zero ht.sec, hp.upper.zero ht.sec⟩

lemma internal_path (h : b.Prepared B v) (ht : b.Hit v X t)
    (hs : b.inside X) {r} (hr : r ∈ uIcc X.1.1 t) : b.inside (v.fly X r) := by
  by_cases he : r = X.1.1
  · rw [he, Pot.fly_self]; exact hs
  by_cases hf : r = t
  · rw [hf]; exact h.lands ht
  have hm : r ∈ uIoo X.1.1 t := by
    refine ⟨hr.1.lt_of_ne' ?_,hr.2.lt_of_ne ?_⟩
    all_goals rcases le_total X.1.1 t with l|l
    · rwa [min_eq_left l]
    · rwa [min_eq_right l]
    · rwa [max_eq_right l]
    · rwa [max_eq_left l]
  have hp := h.walls X r (ht.stays _ hr)
  have hn := (eventually_mem_set.mpr (Icc_mem_nhds hm.1 hm.2)).mono
    (fun _ hr => seg_iff.mp (ht.stays _ hr).seg)
  exact inside_iff.mpr ⟨hp.lower.interior (eventually_and.mp hn).1,
    hp.upper.interior (eventually_and.mp hn).2⟩

end Prepared

end Real
end Book

lemma Ready.calm (h : Ready b) : Ev b.Calm :=
  filter_all _ => ⟨h.toBrief,¡h.slowData.slow.cd,¡h.pos⟩

/-! ## Verification -/

namespace Setup

lemma crosses (h : Setup b B v) :
    Ev (∀ X, b.Wide X → Cross b v X) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hw => (h.strong hw).cross

variable {t : Hy ℝ}

lemma duration (h : Setup b B v) (hs : Ev (b.Stays v X t)) : t-X.1.1 ≲ 1 := by
  have hs₁ := h.strong (filter_all _ => (¡hs) _ left_mem_uIcc)
  have hs₂ := h.strong (filter_all _ => (¡hs) _ right_mem_uIcc)
  obtain ⟨r,hr⟩ := ev_exists.mp (filter_all _ =>
    mvt (fun s => b.F (v.fly X s)) (fun s => v.speed b.F (v.fly X s)) X.1.1 t
      (fun _ hr => (¡h.trial.good).deriv_speed
        (((¡h.crosses) _ ((¡hs) _ hr)).1.differentiableAt P.route.m_ne)))
  have sr := h.strong (filter_all _ => (¡hs) _ (¡hr).1)
  exact (sr.slope.mul (hs₂.height.sub hs₁.height)).congr (filter_all _ => by
    rw [(¡hr).2,inv_mul_cancel_left₀ (¡sr.cross).2.ne']) (.of_forall (mul_one _))

lemma link (h : Setup b B v) (s : Spot b X x y z) (hs : Ev (b.Stays v X t)) :
    ∃ D Y Z, Spot b (v.fly X t) x Y Z ∧ Near (𝓝 D) (t-X.1.1) ∧
      Link (P.model x) D y z Y Z := by
  obtain ⟨D,hd⟩ := (h.duration hs).nearR
  obtain ⟨Y,Z,fr,hu,hl⟩ := h.trial.link h.safe h.slowData.slow s.fr s.pos s.u hd
    (filter_all _ => fun _ hr => ((¡hs) _ hr).seg)
  exact ⟨_,_,_,⟨fr,hl.finish,hu⟩,hd,hl⟩

lemma trim (h : Setup b B v) {t : Hy ℝ} (hx : Ev (b.Mask X))
    (hs : Ev (b.Stays v X t)) :
    Ev (|t-X.1.1| ≤ b.θ⁻¹ ∧ 0 < b.band 0.2 (v.fly X t)) := by
  obtain ⟨x,y,z,s⟩ := h.spot (filter_all _ => (¡hx).wide h.toBrief)
  obtain ⟨d,Y,Z,g,hd,hl⟩ := h.link s hs
  refine ev_and.mpr ⟨?_, (g.band h.toBrief _).ev_pos ?_⟩
  · have ha := hd.absR.limitedR.mul_nearR h.tiny
    filter_upwards [ha.ev_lt (.const 1) zero_lt_one, h.pos] with _ ha hp
    rw [← one_div,le_div_iff₀ hp]; exact ha.le
  · refine gap_strict ?_ g.pos (show (0.1:ℝ) < 0.2 by norm_num)
    rw [gap_energy g.pos,hl.energy, ← gap_energy s.pos]
    exact s.limit h.toBrief (filter_all _ => (¡hx).cut)

end Setup

namespace Book

variable {w : ℝ} {X : Phase} {b : Book P} {v : Pot}

lemma F_core (hr : P.region = .core) :
    b.F X = (b.q X + X.2/2 - b.θ)/√X.2 := by
  rw [F, sectionFn, ite_eq_left hr]; rfl

lemma F_third (hr : P.region = .third) : b.F X = X.1.2 - b.D.a X.1.1 := by
  rw [F, sectionFn, ite_eq_right (by rw [hr]; simp)]
  rfl

lemma core_anchor (hr : P.region = .core) : b.D.a w = -4 := by
  simp only [D, Box.along, Patch.box,hr]

lemma Wide.actual (hw : b.Wide X) (h : Brief P) : 0 < √X.2 :=
  gap_pos hw.cut (Real.sqrt_nonneg _) (h.q_ne hw.seg)

lemma Wide.ahead (hw : b.Wide X) (h : Brief P) (hr : P.region = .core) : -4 < X.1.2 :=
  lt_of_not_ge fun he => (gap_core hw.cut hr).not_ge
    ((h.core_low he).trans (by norm_num))

private lemma posAbs {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d w) (hp : 0 < g w) :
    HasDerivAt (fun t => |g t|) d w :=
  hg.congr_of_eventuallyEq ((hg.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ => abs_of_pos)

lemma later (h : b.Calm) (hv : v.Good B) (hs : b.Wide (v.fly X w))
    (hf : b.F (v.fly X w) ≠ 0)
    (hfix : v.q (v.fly X w).1 = b.q (v.fly X w))
    (hspeed : P.region = .third → b.θ < v.speed b.F (v.fly X w))
    (cd : Cross b v (v.fly X w)) :
    Inward w (b.F (v.fly X w)) (fun t => b.late (v.fly X t).1) := by
  let g t := (v.fly X t).1.2 - b.D.a t
  have base : HasDerivAt (fun t => b.θ*(t-b.H)) b.θ w :=
    (((hasDerivAt_id' w).sub_const b.H).const_mul _).congr_deriv (mul_one _)
  right
  change ∃ d, HasDerivAt (fun t => b.θ*(t-b.H) - |g t|) d w ∧ _
  rcases h.kind with hr|hr
  · let Z := v.fly X w
    let V := v.q Z.1 + Z.2/2
    have dg : HasDerivAt g V w := by
      simp only [g, core_anchor hr]
      exact (hv.deriv_Y X w).sub_const _
    refine ⟨_, base.sub (posAbs dg ?_), ?_⟩
    · unfold g; rw [core_anchor hr]
      exact sub_pos.mpr (hs.ahead h.toBrief hr)
    · have hp := hs.actual h.toBrief
      have e : b.F Z * √Z.2 = V - b.θ := by
        rw [F_core hr, div_mul_cancel₀ _ hp.ne']
        unfold V; rw [hfix]
      rw [← neg_sub, ← e, mul_neg, ← mul_assoc]
      exact neg_neg_of_pos (mul_pos (mul_self_pos.mpr hf) hp)
  · have ge (w) : b.F (v.fly X w) = g w := F_third hr
    have dg := hv.deriv_speed (cd.1.differentiableAt P.route.m_ne)
    simp only [ge] at dg hf ⊢
    rcases lt_or_gt_of_ne hf with hn|hp
    · have dabs := posAbs dg.neg (neg_pos.mpr hn)
      simp only [Pi.neg_apply, abs_neg] at dabs
      exact ⟨_, base.sub dabs, mul_neg_of_neg_of_pos hn (by linarith only [cd.2,h.pos])⟩
    · exact ⟨_, base.sub (posAbs dg hp), mul_neg_of_pos_of_neg hp (sub_neg.mpr (hspeed hr))⟩

end Book

lemma outward (h : Brief P) (hy : y ∈ P.box.seg x) (hz : 0 < z)
    (hg : 0 ≤ gap P 0.2 ((P.model x).q y) z) :
    let F := sectionFn P (0,(x,y),z^2)
    (P.box.left x < y ∨ F * vel P x y z < 0) ∧
    (y < P.box.right x ∨ 0 < F * vel P x y z) := by
  have ha := h.safe.a_inside x
  unfold sectionFn
  split
  next hr =>
    constructor
    · left
      have hl := ha.1
      have hh : -4 < y := lt_of_not_ge fun he =>
        (gap_core hg hr).not_ge ((h.core_low he).trans (by norm_num))
      exact hl.trans (by simpa [Patch.box,hr] using hh)
    · rcases hy.2.lt_or_eq with hlt|he
      · exact .inl hlt
      right
      dsimp; rw [Real.sqrt_sq hz.le, sub_zero, div_mul_eq_mul_div]
      exact div_pos (mul_self_pos.mpr (h.right hr he hz hg)) hz
  next hr =>
    have hp : 0 < vel P x y z :=
      add_pos (h.safe.third_q (h.kind.resolve_left hr) hy) (by positivity)
    dsimp
    constructor
    · rcases hy.1.lt_or_eq with hlt|he
      · exact .inl hlt
      exact .inr (mul_neg_of_neg_of_pos (sub_neg.mpr (he ▸ ha.1)) hp)
    · rcases hy.2.lt_or_eq with hlt|he
      · exact .inl hlt
      exact .inr (mul_pos (sub_pos.mpr (he ▸ ha.2)) hp)

namespace Setup

lemma inward_of_limit {g : Hy (ℝ → ℝ)} {d f t : Hy ℝ} {g₀ d₀ f₀ : ℝ}
    (hg : Near (𝓝 g₀) (g t)) (hd : Near (𝓝 d₀) d) (hf : Near (𝓝 f₀) f)
    (h : Ev (HasDerivAt g d t))
    (h₀ : 0 < g₀ ∨ f₀*d₀ < 0) :
    Ev (Inward t f g) := by
  rcases h₀ with hp|hp
  · exact filter_all _ => .inl ¡(hg.ev_pos hp)
  · exact filter_all _ => .inr ⟨_,¡h,¡((hf.mul hd).ev_lt (.const _) hp)⟩

variable {t : Hy ℝ}

lemma walls (h : Setup b B v) (hs : Ev (b.Wide (v.fly X t))) :
    Ev (b.Pointing v X t) := by
  obtain ⟨x,y,z,s⟩ := h.spot hs
  obtain ⟨hl,hu⟩ := outward h.toBrief s.fr.seg s.pos
    (s.limit h.toBrief (filter_all _ => (¡hs).cut))
  have hf := s.F h.toReady
  have hp := h.slowData.slow
  have I : Ev (Inward t (b.F (v.fly X t)) (fun r => b.lo (v.fly X r))) := by
    exact inward_of_limit
      (s.fr.near_y.sub (s.fr.near_p.map_nhds P.cd_left.continuous.continuousAt))
      ((s.near_vel h).sub (hp.deriv_comp P.route.m_ne P.cd_left P.route.one_le t))
      hf (filter_all _ => ((¡h.trial.good).deriv_Y X t).sub
        (((P.cd_left.comp ¡hp.cd).differentiable P.route.m_ne _).hasDerivAt))
      (by simpa only [sub_pos, sub_zero])
  have J : Ev (Inward t (b.F (v.fly X t)) (fun r => b.hi (v.fly X r))) :=
    inward_of_limit
      ((s.fr.near_p.map_nhds P.cd_right.continuous.continuousAt).sub s.fr.near_y)
      ((hp.deriv_comp P.route.m_ne P.cd_right P.route.one_le t).sub (s.near_vel h))
      hf (filter_all _ => (((P.cd_right.comp ¡hp.cd).differentiable P.route.m_ne _).hasDerivAt).sub
        ((¡h.trial.good).deriv_Y X t))
      (by simpa only [sub_pos, zero_sub, mul_neg, neg_neg_iff_pos])
  have c := h.strong hs
  have lt : Ev (b.θ < v.speed b.F (v.fly X t)) := by
    have sm := c.slope.mul_nearR h.tiny
    filter_upwards [c.cross, sm.ev_lt (.const 1) zero_lt_one] with _ hc hsm
    rwa [inv_mul_lt_iff₀ hc.2,mul_one] at hsm
  filter_upwards [I,J,c.cross,lt,h.trial.good,h.trial.exact_wedge,h.slowData.late,h.calm,hs]
    with _ i j cr l g he hd hc hs
  refine ⟨i,j,fun hw hf => Book.later hc g hs hf ?_ (fun _ => l) cr⟩
  rw [Book.q,(hd _ (hc.after hw)).1]
  exact (he _ _ hw).1

lemma prepared (h : Setup b B v) : Ev (b.Prepared B v) := by
  have hw : Ev (∀ X t, b.Wide (v.fly X t) → b.Pointing v X t) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr h.walls
  have ht : Ev (∀ X t, b.Mask X → b.Stays v X t →
      |t-X.1.1| ≤ b.θ⁻¹ ∧ 0 < b.band 0.2 (v.fly X t)) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      ev_imp.mpr (h.trim hx)
  exact filter_all _ => ⟨¡h.calm,¡h.trial.good,¡h.crosses,¡hw,¡ht⟩

end Setup

/-! ## No serious weight loss on the way to the section

For the limiting core geometry, decrease of |F| implies no
increase of q (fixed energy), hence no increase of radius
or distance to anchor. For the third patch |F| is itself
that distance.
-/

lemma Book.Prepared.descends {b : Book P} {v : Pot} {X t r}
    (h : b.Prepared B v) (ht : b.Hit v X t) (hr : r ∈ uIcc X.1.1 t) :
    |b.F (v.fly X r)| ≤ |b.F X| := by
  let g s := b.F (v.fly X s)
  have hm : StrictMonoOn g (uIcc X.1.1 t) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun _ hu => (h.along (ht.stays _ hu)).continuousAt.continuousWithinAt)
      fun _ hu => by
        have hw := ht.stays _ (interior_subset hu)
        rw [(h.along hw).deriv]; exact (h.cross _ hw).2
  have hs : g X.1.1 = b.F X := congrArg b.F (v.fly_self X)
  have he : g t = 0 := ht.sec
  rw [← hs]
  rcases mem_uIcc.mp hr with ⟨a,c⟩|⟨a,c⟩
  · have n := hm.monotoneOn hr right_mem_uIcc c
    rw [he] at n
    change |g r| ≤ _
    rw [abs_of_nonpos n]
    exact (neg_le_neg (hm.monotoneOn left_mem_uIcc hr a)).trans (neg_le_abs _)
  · change |g r| ≤ _
    rw [abs_of_nonneg (he ▸ hm.monotoneOn right_mem_uIcc hr a)]
    exact (hm.monotoneOn hr left_mem_uIcc c).trans (le_abs_self _)

lemma core_sq (hr : P.region = .core) (hz : 0 < z) :
    sectionFn P (0,(x,y),z^2)^2 =
      Radial.energy ((P.model x).q y) z ^ 2 + 2*(P.model x).q y := by
  simp only [sectionFn, ite_eq_left hr, Real.sqrt_sq hz.le, Radial.energy]
  field_simp; ring

lemma Brief.closer {Y Z d} (h : Brief P) (hy : y ∈ P.box.seg x) (hY : Y ∈ P.box.seg x)
    (hg : 0 ≤ gap P 0.2 ((P.model x).q Y) Z)
    (hl : Link (P.model x) d y z Y Z)
    (hs : |sectionFn P (0,(x,Y),Z^2)| ≤ |sectionFn P (0,(x,y),z^2)|) :
    |Y-P.box.a x| ≤ |y-P.box.a x| := by
  by_cases hr : P.region = .core
  · have he := sq_le_sq.mpr hs
    rw [core_sq hr hl.finish, core_sq hr hl.start, hl.energy] at he
    have hm : StrictMonoOn (P.model x).q (P.box.seg x) :=
      strictMonoOn_of_deriv_pos (convex_Icc ..)
        (fun _ hw => (h.safe.frozen hw).dq.continuousAt.continuousWithinAt)
        (fun _ hw => (h.safe.frozen (interior_subset hw)).dq.deriv.symm ▸
          neg_pos.mpr (h.safe.core_k hr (interior_subset hw)))
    have hy' : Y ≤ y := le_of_not_gt (fun hlt => by linarith only [hm hy hY hlt,he])
    have ha : P.box.a x = -4 := by simp only [Patch.box,hr]
    have l : -4 < Y := lt_of_not_ge fun hle =>
      (gap_core hg hr).not_ge ((h.core_low hle).trans (by norm_num))
    rw [ha,abs_of_pos (sub_pos.mpr l)]
    exact (sub_le_sub_right hy' _).trans (le_abs_self _)
  · simpa only [sectionFn,ite_eq_right hr] using hs

lemma Setup.weight (h : Setup b B v) {L : ℝ} (hL : 0 < L) {t : Hy ℝ}
    (ht : Ev (b.Hit v X t)) :
    Ev (∀ r ∈ uIcc X.1.1 t,
      b.D.weight L r (v.Y X r) ≤ 2*b.D.weight L X.1.1 X.1.2) := by
  have hs : Ev (b.Wide X) := filter_all _ => by
    simpa only [Pot.fly_self] using (¡ht).stays _ left_mem_uIcc
  obtain ⟨x,y,z,s⟩ := h.spot hs
  refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
  obtain ⟨d,Y,Z,g,_,hl⟩ := h.link s (filter_all _ => (¡ht).stays.sub ¡hr)
  have hg := g.limit h.toBrief (filter_all _ => ((¡ht).stays _ ¡hr).cut)
  have he := (g.F h.toReady).absR.le (s.F h.toReady).absR
    (filter_all _ => (¡h.prepared).descends ¡ht ¡hr)
  have hc := h.closer s.fr.seg g.fr.seg hg hl he
  have hw : P.box.weight L x Y ≤ P.box.weight L x y :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hL.le)
  exact ((g.fr.weight L).ev_lt ((Near.const 2).mul (s.fr.weight L))
    (by linarith only [hw,P.box.weight_pos L x y])).mono le_of_lt

end

/-!
# Short-flight transport: running the engine

Second part of the finite-flight gas engine. Section data is
the frozen gas in the core, transmitted edge data in the
third patch. From observations in a masked energy band we
transport this data via hits. The mask does not compromise
regularity because populated hits can only occur away from
its boundary.

The extension to observations off the patch need not satisfy
the equation. But we want regularity up to the boundary, so
we also transport from section hits there, selecting hits
where the section function is transverse along the flight.
-/

open Ultra

variable {P : Patch} {x y z B : ℝ}

/-! ## Definition -/

namespace Book
variable (b : Book P)

def ice (X : Phase) := (P.model (b.p X.1.1)).pulse.gas X

def source : Phase → ℝ :=
  if P.region = .core then b.ice else fun X => b.d (X.1.1,X.2)

def Qual (v : Pot) (X : Phase) (t : ℝ) : Prop :=
  b.F (v.fly X t) = 0 ∧ ∀ r ∈ uIcc X.1.1 t, Cross b v (v.fly X r)

open Classical in
def run (v : Pot) (X : Phase) : ℝ :=
  if h : 0 ≤ b.band 0.1 X ∧ ∃ t, b.Qual v X t then
    v.factor 1 X h.2.choose * b.source (v.fly X h.2.choose)
  else 0

variable {b} {v : Pot} {X : Phase} {t : ℝ}

lemma Qual.unique (h : b.Qual v X t) (g : v.Good B) {u} (h' : b.Qual v X u) : u = t := by
  have hc r (hr : r ∈ uIcc t u) : Cross b v (v.fly X r) := by
    rcases uIcc_subset_uIcc_union_uIcc (b := X.1.1) hr with hr|hr
    · exact h.2 r ((uIcc_comm t X.1.1) ▸ hr)
    · exact h'.2 r hr
  obtain ⟨r,hr,e⟩ := mvt (fun r => b.F (v.fly X r)) _ t u (fun r hr =>
    g.deriv_speed ((hc r hr).1.differentiableAt P.route.m_ne))
  rw [h'.1,h.1,sub_self] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (hc _ hr).2.ne')

lemma qual_persists (g : v.Good B) (h : b.Qual v X t) :
    ∀ᶠ w in 𝓝 (X,t), b.F (v.fly w.1 w.2) = 0 → b.Qual v w.1 w.2 := by
  have cf : Continuous v.field := by
    have := g.cont_q; have := g.cont_k
    unfold Pot.field; fun_prop
  refine eventually_iff_near.mpr fun w hw => ev_imp.mpr fun e => ev_and.mpr ⟨e,
    ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_⟩
  obtain ⟨u,hu,hn⟩ := hw.fst.fst.fst.exists_uIccR hw.snd hr
  have nf := (hw.fst.prodMk hn).map_nhds g.cd_fly.continuous.continuousAt
  have c := h.2 u hu
  exact ev_and.mpr ⟨nf.ev (c.1.eventually (by simp)),
    ((nf.map_nhds (c.1.continuousAt_fderiv P.route.m_ne)).clm_apply (nf.map_nhds cf.continuousAt)).ev_pos c.2⟩

lemma run_here (g : v.Good B) (hm : 0 ≤ b.band 0.1 X) (h : b.Qual v X t) :
    b.run v X = v.factor 1 X t * b.source (v.fly X t) := by
  unfold run; split
  next ha => rw [h.unique g ha.2.choose_spec]
  next ha => exact (ha ⟨hm,_,h⟩).elim

lemma run_out (hm : ¬ 0 ≤ b.band 0.1 X) : b.run v X = 0 := by
  unfold run; rw [dite_eq_right (fun h => hm h.1)]

lemma run_mask (hs : b.seg X) (h : b.run v X ≠ 0) : b.Mask X :=
  ⟨hs, not_not.mp (fun hm => h (run_out hm))⟩

lemma run_empty (g : b.Calm) (hs : b.seg X) (hm : ¬ b.Mask X) :
    b.run v =ᶠ[𝓝 X] fun _ => 0 := by
  have l : b.band 0.1 X < 0 := not_le.mp fun h => hm ⟨hs,h⟩
  exact ((g.cont_band hs _).eventually (gt_mem_nhds l)).mono fun _ h => run_out h.not_ge

lemma source_core (hr : P.region = .core) : b.source = b.ice := ite_eq_left hr

lemma source_third (hr : P.region = .third) :
    b.source = fun X => b.d (X.1.1,X.2) := ite_eq_right (by rw [hr]; simp)

end Book

/-! ## Section data and its guards -/

lemma gap_third (hc : P.region ≠ .core) :
    Band x z → 0 ≤ gap P 0 x z := by
  simpa only [gap,cap,ite_eq_right hc, add_zero, le_min_iff, sub_zero, sub_nonneg, one_mul, Band,
    mem_Icc] using id

lemma Brief.pop_gap (h : Brief P) (hy : y ∈ P.box.seg x)
    (hf : (P.model x).f y z ≠ 0) :
    0 ≤ gap P 0 ((P.model x).q y) z := by
  by_cases hr : P.region = .core
  · have g := h.safe.zone hy
    have hz := ((h.safe.frozen hy).support _ hf).1
    have hp := ((h.safe.frozen hy).f_nonneg _).lt_of_ne' hf
    have he : 0 < Radial.energy ((P.model x).q y) z :=
      div_pos (sub_pos.mpr ((h.safe.core_q hr hy).trans (by positivity))) hz
    rw [gap_energy hz, abs_of_pos he, cap, ite_eq_left hr]
    unfold Patch.Zone at g
    unfold Patch.model at hp he ⊢
    rw [h.side] at g hp he ⊢
    have f := P.route.roll.frozen x
    rcases (f.gasI _ g.topI _ hz).mp hp with p|s
    · exact ⟨le_trans (by norm_num) (f.primary p).1.le, (f.primary p).2.le.trans (by norm_num)⟩
    · exact False.elim (not_lt_of_ge (neg_nonpos.mpr he.le)
        (lt_trans (by norm_num) (f.secondary s).1))
  · exact gap_third hr ((h.safe.zone hy).band hf)

lemma Brief.gas_gap (h : Brief P) (hy : y ∈ P.box.seg x) {s u}
    (hp : (P.model x).pulse.gas ((s,y),u) ≠ 0) :
    0 ≤ gap P 0 ((P.model x).q y) √u :=
  h.pop_gap hy (fun h => hp (by simp only [Radial.pulse,h,zero_div]))

variable {b : Hy (Book P)} {v : Hy Pot} {X : Hy Phase} {t : Hy ℝ}

namespace Ready

lemma data_tracks (h : Ready b) (fr : P.Frame b.p X.1.1 X.1.2 x y) (he : Ev (b.F X = 0)) :
    Tracks (P.model x) y (fun u => b.source (X.1,u)) := by
  rcases h.kind with hr|hr
  · simp only [Book.source_core hr]
    exact (h.safe.zone fr.seg).tracks fr.near_p fr.near_y
  · have hy := P.near_a fr.near_p
    have ha : y = P.box.a x := fr.near_y.unique (hy.congr (filter_all _ =>
      (sub_eq_zero.mp ((Book.F_third hr).symm.trans ¡he)).symm))
    simp only [Book.source_third hr,ha]
    exact h.slowData.tracks fr.near_p

lemma data_guard (h : Ready b) (hs : Ev (b.seg X)) (he : Ev (b.F X = 0))
    (hp : Ev (b.source X ≠ 0)) :
    Ev (0 < b.band 0.05 X) := by
  by_cases hr : P.region = .core
  · filter_upwards [hs,hp] with _ hs hp
    rw [Book.source_core hr] at hp
    have g := h.gas_gap hs hp
    exact gap_strict g (gap_pos g (Real.sqrt_nonneg _) (h.q_ne hs)) (by norm_num)
  · obtain ⟨x,y,fr⟩ := P.frame h.slowData.slow hs
    obtain ⟨z,hz,hu⟩ := (h.data_tracks fr he).population hp
    have s : Spot b X x y z := ⟨fr,hz.pos (h.q_ne fr.seg),hu⟩
    exact (s.band h.toBrief _).ev_pos (gap_strict (gap_third hr hz) s.pos (by norm_num))

lemma data_diff (h : Ready b) (hw : Ev (b.Wide X)) :
    Ev (ContDiffAt ℝ P.route.m b.source X) ∧ ‖fderiv ℝ b.source X‖ ≲ 1 := by
  rcases h.kind with hr|hr
  · obtain ⟨x,y,z,s⟩ := h.spot hw
    have c := ((h.safe.zone s.fr.seg).cd_gas (h.off s.fr.seg) (z^2)).of_le
      (show (P.route.m : ℕ∞ω) ≤ _ by exact_mod_cast P.route.m_le_n)
    obtain ⟨cd,d⟩ := s.pull h (c.comp (f := Prod.snd) (0,(x,y),z^2) contDiffAt_snd)
    simp only [Book.source_core hr]
    exact ⟨cd,d.norm.limitedR⟩
  · simp only [Book.source_third hr]
    refine ⟨filter_all _ => ((¡h.slowData.cd).comp (by fun_prop)).contDiffAt,
      .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
        (h.slowData.limited h.side X.1.1 X.2)⟩
    filter_upwards [h.slowData.cd] with _ cd
    have g := ((Grad.id X).fst.fst.prod (Grad.id X).snd)
    simpa only [mul_one] using (Grad.comp ⟨cd.differentiable P.route.m_ne _,le_rfl⟩ g).le

end Ready

lemma Setup.tight (h : Setup b B v) (ht : Ev (b.Hit v X t))
    (he : Ev (0 ≤ b.band 0.05 (v.fly X t))) :
    Ev (0 < b.band 0.1 X) := by
  obtain ⟨x,y,z,s⟩ := h.spot (filter_all _ => by
    simpa only [Pot.fly_self] using (¡ht).stays _ left_mem_uIcc)
  obtain ⟨d,Y,Z,g,_,l⟩ := h.link s (filter_all _ => (¡ht).stays)
  refine (s.band h.toBrief _).ev_pos (gap_strict ?_ s.pos (by norm_num : (0.05:ℝ)<0.1))
  rw [gap_energy s.pos, ← l.energy, ← gap_energy g.pos]
  exact g.limit h.toBrief he

structure Book.Tested (b : Book P) (B : ℝ) (v : Pot) : Prop extends b.Prepared B v where
  guard_pos : ∀ X, b.seg X → b.F X = 0 →
    0 ≤ b.source X ∧ (b.source X ≠ 0 → 0 < b.band 0.05 X)
  diff : ∀ X, b.Wide X → ContDiffAt ℝ P.route.m b.source X
  tight : ∀ X t, b.Hit v X t → 0 ≤ b.band 0.05 (v.fly X t) → 0 < b.band 0.1 X

lemma Setup.tested (h : Setup b B v) : Ev (b.Tested B v) := by
  have g : Ev (∀ X, b.seg X → b.F X = 0 →
      0 ≤ b.source X ∧ (b.source X ≠ 0 → 0 < b.band 0.05 X)) := by
    refine ev_forall.mpr fun X => ev_imp.mpr fun hs => ev_imp.mpr fun he =>
      ev_and.mpr ⟨?_, ev_imp.mpr (h.data_guard hs he)⟩
    obtain ⟨_,_,fr⟩ := P.frame h.slowData.slow hs
    exact filter_all _ => (¡(h.data_tracks fr he).nonneg) _
  have d : Ev (∀ X, b.Wide X → ContDiffAt ℝ P.route.m b.source X) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hw => (h.data_diff hw).1
  have t : Ev (∀ X t, b.Hit v X t → 0 ≤ b.band 0.05 (v.fly X t) → 0 < b.band 0.1 X) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun ht => ev_imp.mpr (h.tight ht)
  exact filter_all _ => ⟨¡h.prepared,¡g,¡d,¡t⟩

/-! ## Visit and regularity -/

namespace Book.Tested
variable {b : Book P} {X : Phase} {t : ℝ} {v : Pot}

lemma visit (h : b.Tested B v) (hm : b.Mask X) (ht : b.Hit v X t) :
    v.Visit 1 (b.run v) P.route.m X t b.F b.source := by
  have hw := ht.stays.ending
  have c := h.cross _ hw
  have q : b.Qual v X t := ⟨ht.sec, fun _ hr => h.cross _ (ht.stays _ hr)⟩
  refine ⟨le_trans (by decide) P.route.two_le, ht.sec, c.2.ne', c.1, h.diff _ hw, ?_⟩
  by_cases he : 0 ≤ b.band 0.05 (v.fly X t)
  · have hc : ContinuousAt (fun w : Phase × ℝ => b.band 0.1 w.1) (X,t) :=
      (h.cont_band hm.seg _).comp_of_eq continuousAt_fst rfl
    filter_upwards [qual_persists h.good q, hc.eventually (le_mem_nhds (h.tight _ _ ht he))]
      with w qw bw ew
    exact run_here h.good bw (qw ew)
  · have cf := h.good.cd_fly.continuous.continuousAt (x := (X,t))
    filter_upwards [qual_persists h.good q,
      cf.fst.eventually (h.reg.eventually (h.lands ht)),
      cf.eventually ((h.cont_band hw.seg _).eventually (gt_mem_nhds (not_le.mp he)))]
      with w qw iw bw ew
    by_cases hc : 0 ≤ b.band 0.1 w.1
    · exact run_here h.good hc (qw ew)
    · have e : b.source (v.fly w.1 w.2) = 0 := not_not.mp fun hp =>
        bw.not_ge ((h.guard_pos _ (Ioo_subset_Icc_self iw) ew).2 hp).le
      rw [run_out hc,e,mul_zero]

lemma regular (h : b.Tested B v) (hs : b.seg X) :
    ContDiffAt ℝ 1 (b.run v) X ∧ v.Carries 1 (b.run v) X := by
  by_cases hm : b.Mask X
  · obtain ⟨_,ht⟩ := h.find_hit hm
    have f := h.visit hm ht
    exact ⟨f.cd h.good, f.carries h.good⟩
  · have f := Pot.Visit.vacuum v 1 (le_refl 1) (run_empty (v := v) h.toCalm hs hm)
    exact ⟨f.cd h.good, f.carries h.good⟩

lemma gain (h : b.Tested B v) (hs : b.inside X) {j : ℕ} (hj : j < P.route.m)
    (hv : ∀ s, ∀ y ∈ b.D.inside s, v.Smooth j (s,y)) :
    ContDiffAt ℝ (j+1:ℕ) (b.run v) X := by
  by_cases hm : b.Mask X
  · obtain ⟨_,ht⟩ := h.find_hit hm
    exact (h.visit hm ht).gain h.good hj (fun _ hr => hv _ _ (h.internal_path ht hs hr))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (run_empty h.toCalm (Ioo_subset_Icc_self hs) hm)

lemma nonneg (h : b.Tested B v) (hs : b.seg X) : 0 ≤ b.run v X := by
  by_cases hm : b.Mask X
  · obtain ⟨_,ht⟩ := h.find_hit hm
    rw [(h.visit hm ht).value]
    exact mul_nonneg (v.factor_pos ..).le (h.guard_pos _ ht.stays.ending.seg ht.sec).1
  · exact (run_empty h.toCalm hs hm).eq_of_nhds.ge

lemma receives (h : b.Tested B v) (hs : b.seg X) (hf : b.F X = 0) :
    b.run v X = b.source X := by
  by_cases hm : 0 ≤ b.band 0.1 X
  · have q : b.Qual v X X.1.1 := by
      simpa [Qual,Pot.fly_self,hf] using (h.cross _ (h.widen hs hm))
    rw [run_here h.good hm q, Pot.factor_self, Pot.fly_self, one_mul]
  · rw [run_out hm]
    symm; by_contra hp
    have g := ((h.guard_pos _ hs hf).2 hp).le
    exact hm (gap_strict g (gap_pos g (Real.sqrt_nonneg _) (h.q_ne hs)) (by norm_num)).le

lemma core (h : b.Tested B v) (hr : P.region = .core) (s : ℝ) :
    ∀ᶠ t in 𝓝 (s,-4), ∀ u, b.run v (t,u) = 0 := by
  have ha : (-4) ∈ b.D.inside s :=
    core_anchor hr ▸ (show b.D.a s ∈ b.D.inside s from h.safe.a_inside _)
  have hc : ContinuousAt (fun t => b.q (t,0)) (s,-4) :=
    (h.cont_q (X := ((s,-4),0)) (Ioo_subset_Icc_self ha)).comp_of_eq
      (continuousAt_id.prodMk continuousAt_const) rfl
  have l : b.q ((s,-4),0) < -3 := (h.core_low le_rfl).trans_lt (by norm_num)
  filter_upwards [h.reg.eventually ha,hc.eventually (ge_mem_nhds l)] with t hs hl u
  by_contra hp
  have hm : b.Mask (t,u) := run_mask (Ioo_subset_Icc_self hs) hp
  exact (gap_core (hm.wide h.toBrief).cut hr).not_ge hl

lemma anchor (h : b.Tested B v) (hc : P.region = .core → ∀ t, b.d t = 0) (s u : ℝ) :
    b.run v ((s,b.D.a s),u) = b.d (s,u) := by
  rcases h.kind with hr|hr
  · rw [hc hr,core_anchor hr]; exact (h.core hr s).self_of_nhds u
  · rw [h.receives (X := ((s,b.D.a s),u)) (h.reg.anchor _)
      (by rw [F_third hr]; exact sub_self _), source_third hr]

lemma early (h : b.Tested B v)
    (hp : ∀ᶠ s in atBot, b.p s = 0) (hd : ∀ᶠ s in atBot, ∀ u, b.d (s,u) = 0) :
    ∀ᶠ s in atBot, ∀ y ∈ b.D.seg s, ∀ u, b.run v ((s,y),u) = 0 := by
  obtain ⟨S,hS⟩ := eventually_atBot.mp (hp.and hd)
  filter_upwards [eventually_le_atBot (S-b.θ⁻¹)] with s hs y hy u
  by_contra hn
  have hm : b.Mask ((s,y),u) := run_mask hy hn
  obtain ⟨t,ht⟩ := h.find_hit hm
  have hl : t-s ≤ b.θ⁻¹ := (abs_le.mp (h.trim _ _ hm ht.stays).1).2
  obtain ⟨he,hd⟩ := hS t (by linarith only [hl,hs])
  let Z := v.fly ((s,y),u) t
  have hg : b.source Z = 0 := by
    rcases h.kind with hr|hr
    · have hy : Z.1.2 ∈ P.box.seg (b.p Z.1.1) := ht.stays.ending.seg
      rw [source_core hr,ice]
      rw [show b.p Z.1.1 = 0 from he] at hy ⊢
      exact (h.safe.zone hy).start_gas _ _
    · rw [source_third hr]; exact hd _
  exact hn ((h.visit hm ht).value.trans (mul_eq_zero.mpr (.inr hg)))

lemma exact_late (h : b.Tested B v)
    (hv : ∀ s y, (s,y) ∈ b.W →
      v.q (s,y) = (P.model 1).q y ∧ v.k (s,y) = (P.model 1).k y)
    (hd : ∀ s, b.H ≤ s → b.p s = 1 ∧ ∀ u,
      b.d (s,u) = (P.model 1).pulse.gas ((s,P.box.a 1),u))
    (hw : X.1 ∈ b.W) :
    b.run v X = (P.model 1).pulse.gas X := by
  have seg (Z : Phase) (hz : Z.1 ∈ b.W) : Z.1.2 ∈ P.box.seg 1 :=
    (hd _ (h.after hz)).1 ▸ hz.1
  by_cases hm : b.Mask X
  · obtain ⟨t,ht⟩ := h.find_hit hm
    have he := ht.wedge hw
    let Z := v.fly X t
    have g : b.source Z = (P.model 1).pulse.gas Z := by
      obtain ⟨hp,hg⟩ := hd Z.1.1 (h.after (he _ right_mem_uIcc))
      rcases h.kind with hr|hr
      · rw [source_core hr, ice,hp]
      · have hy : Z.1.2 = P.box.a (b.p Z.1.1) :=
          sub_eq_zero.mp ((F_third hr).symm.trans ht.sec)
        rw [hp] at hy
        rw [source_third hr]
        simpa only [← hy] using hg Z.2
    rw [(h.visit hm ht).value,g]
    exact (h.good.exact_gas (fun r hr =>
      ⟨h.safe.frozen (seg _ (he _ hr)),hv _ _ (he _ hr)⟩)).symm
  · rw [(run_empty h.toCalm hw.1 hm).eq_of_nhds]
    symm; by_contra hp
    have gy := seg X hw
    have g := h.gas_gap gy hp
    refine hm ⟨hw.1,?_⟩
    rw [band,q,(hd _ (h.after hw)).1]
    exact (gap_strict g (gap_pos g (Real.sqrt_nonneg _) (h.q_ne gy)) (by norm_num)).le

end Book.Tested

/-! ## Tracking -/

namespace Setup

lemma signal (h : Setup b B v) (s : Spot b X x y z) :
    Near (𝓝 ((P.model x).pulse.gas ((0,y),z^2))) (b.run v X) ∧
      (Ev (b.run v X ≠ 0) → Band ((P.model x).q y) z) := by
  by_cases hm : Ev (b.Mask X)
  · obtain ⟨t,ht⟩ := ev_exists.mp (filter_all _ => (¡h.prepared).find_hit ¡hm)
    obtain ⟨d,Y,Z,g,hd,l⟩ := h.link s (filter_all _ => (¡ht).stays)
    have tr := h.data_tracks g.fr (filter_all _ => (¡ht).sec)
    have e : Ev (b.run v X = v.factor 1 X t * b.source (v.fly X t)) :=
      filter_all _ => ((¡h.tested).visit ¡hm ¡ht).value
    refine ⟨(l.transfer h.trial.good s.u hd g.u
      (tr.gas_pos (sq_pos_of_pos g.pos) g.u)).congr (filter_all _ => (¡e).symm), fun hp => ?_⟩
    have px : Ev (b.source (v.fly X t) ≠ 0) :=
      filter_all _ => (mul_ne_zero_iff.mp (¡e ▸ ¡hp)).2
    obtain ⟨Z',b',u'⟩ := tr.population px
    have he : Z = Z' := by nlinarith only [g.u.unique u',g.pos,b'.nonneg]
    exact l.band.mpr (he ▸ b')
  · have vac : ¬Ev (b.run v X ≠ 0) :=
      fun hp => hm (filter_all _ => Book.run_mask ¡s.seg ¡hp)
    have g : (P.model x).pulse.gas ((0,y),z^2) = 0 := by
      by_contra hp
      have l := h.gas_gap s.fr.seg hp
      rw [Real.sqrt_sq s.pos.le] at l
      have cut := (s.band h.toBrief 0.1).ev_pos (gap_strict l s.pos (by norm_num))
      exact hm (filter_all _ => ⟨¡s.seg,(¡cut).le⟩)
    rw [g]
    exact ⟨(Near.const _).congr (filter_all _ =>
      (not_not.mp ¡(ev_not.mpr vac)).symm), fun hp => (vac hp).elim⟩

lemma tracks (h : Setup b B v) {s y' : Hy ℝ} (fr : P.Frame b.p s y' x y) :
    Tracks (P.model x) y (fun u => b.run v ((s,y'),u)) := by
  have band (w : Hy ℝ) (hw : Ev (0 < w)) (hp : Ev (b.run v ((s,y'),w^2) ≠ 0)) :
      ∃ z, Near (𝓝 z) w ∧ Band ((P.model x).q y) z := by
    have f : Ev (b.Wide ((s,y'),w^2)) :=
      filter_all _ => (Book.run_mask (X := ((s,y'),w^2)) (b := b) ¡fr.mem ¡hp).wide h.toBrief
    obtain ⟨_,_,z,t⟩ := h.spot f
    exact ⟨z,t.z_near.congr (filter_all _ => Real.sqrt_sq (¡hw).le),
      (h.signal ⟨fr,t.pos,t.u⟩).2 hp⟩
  refine ⟨filter_all _ => fun _ => (¡h.tested).nonneg ¡fr.mem, ?_, band, ?_, ?_⟩
  · filter_upwards [fr.mem] with _ hf u hu
    by_contra hp
    have m : b.Mask ((s,y'),u) := Book.run_mask hf hp
    exact hu.not_gt (Real.sqrt_pos.mp ((m.wide h.toBrief).actual h.toBrief))
  · intro z hz w hw
    have f : Spot b ((s,y'),w^2) x y z := ⟨fr,hz,hw.pow _⟩
    exact (P.model x).f_eq_pulse_gas (0,y) hz ▸ f.u.mul (h.signal f).1
  · intro w hw hl
    have vac : Ev (b.run v ((s,y'),w^2) = 0) := by
      by_contra hp
      obtain ⟨_,t,g⟩ := band w hw (ev_not.mpr hp)
      exact (g.pos (h.q_ne fr.seg)).ne (hl.unique t)
    exact (Near.const _).congr (filter_all _ => by simp [¡vac])

end Setup

/-! ## Uniform visit cost

Flights and their endpoint data satisfy estimates without any
flight-time cutoff. They hold for a single hit with a single
trial. To recover uniformity over trials, write the trial class
as a countable intersection of internal conditions.
-/

namespace Book

def err (b : Book P) (v : Pot) (s y : ℝ) : ℝ × ℝ :=
  (v.q (s,y)-(P.model (b.p s)).q y,v.k (s,y)-(P.model (b.p s)).k y)

def small (b : Book P) (B : ℝ) (n : ℕ) (v : Pot) : Prop :=
  v.Good B ∧
  (∀ s y, (s,y) ∈ b.W →
    v.q (s,y) = (P.model 1).q y ∧ v.k (s,y) = (P.model 1).k y) ∧
  ∀ s y, y ∈ b.D.seg s → b.err v s y ∈ Metric.ball (0,0) (1 / (n+1 : ℝ))

lemma smaller {b : Book P} {v : Pot} {n m : ℕ} (h : b.small B n v) (hl : m ≤ n) :
    b.small B m v :=
  ⟨h.1,h.2.1,fun _ _ hy => Metric.ball_subset_ball (by gcongr) (h.2.2 _ _ hy)⟩

end Book

lemma Setup.small (h : Setup b B v) (n) : Ev (b.small B n v) := by
  refine ev_and.mpr ⟨h.trial.good, ev_and.mpr ⟨h.trial.exact_wedge,
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun hy => ?_⟩⟩
  obtain ⟨_,_,fr⟩ := P.frame h.slowData.slow hy
  exact (((h.trial.near_q fr).sub0R (fr.q h.safe)).prodMk
    ((h.trial.near_k fr).sub0R (fr.k h.safe))).mem (Metric.ball_mem_nhds _ (by positivity))

lemma Ready.by_small (h : Ready b) (hs : ∀ n, Ev (b.small B n v)) : Setup b B v := by
  have e {s y : Hy ℝ} (hy : Ev (y ∈ b.D.seg s)) :
      Near (𝓝 (0,0)) (b.err v s y) :=
    Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.mpr
      fun n _ => filter_all _ => (¡(hs n)).2.2 _ _ ¡hy
  exact ⟨h, filter_all _ => (¡(hs 0)).1, filter_all _ => (¡(hs 0)).2.1,
    fun fr => (fr.q h.safe).transR (e fr.mem).fst,
    fun fr => (fr.k h.safe).transR (e fr.mem).snd⟩

private lemma tail {w : Hy ℝ} (hw : w ≲ 1) : ∀ᶠ n : ℕ in atTop, Ev (|w| ≤ (n:ℝ)) := by
  obtain ⟨C,_,hc⟩ := hw
  simp only [abs_one,mul_one] at hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)]
    with _ hn
  exact filter_all _ => (¡hc).trans hn

lemma Setup.visit_cost (h : Setup b B v) (ht : Ev (b.Hit v X t)) :
    ∀ᶠ n : ℕ in atTop, Ev (v.VisitCost X t b.F b.source n) := by
  have hs : Ev (b.Wide X) := filter_all _ => by
    simpa only [Pot.fly_self] using (¡ht).stays _ left_mem_uIcc
  have hw : Ev (b.Wide (v.fly X t)) := filter_all _ => (¡ht).stays.ending
  obtain ⟨_,_,_,s⟩ := h.spot hs
  obtain ⟨_,_,_,f⟩ := h.spot hw
  have d := h.duration (filter_all _ => (¡ht).stays)
  have a := h.strong hw
  have g := (h.data_tracks f.fr (filter_all _ => (¡ht).sec)).gas_pos (sq_pos_of_pos f.pos) f.u
  filter_upwards [tail d, tail s.u.limitedR, tail (h.trial.near_q s.fr).limitedR,
    tail (h.trial.near_q f.fr).limitedR, tail a.slope, tail g.limitedR, tail a.diff,
    tail (h.data_diff hw).2] with n d u q r k g m l
  exact filter_all _ => ⟨¡d,¡u,¡q,¡r,by rw [← abs_inv]; exact ¡k, ¡g,
    (le_abs_self _).trans ¡m, (le_abs_self _).trans ¡l⟩

lemma Ready.cost (h : Ready b) (B) :
    ∃ A : ℝ, ∀ v : Hy Pot, Setup b B v →
      Ev (∀ X t, b.Hit v X t → v.VisitCost X t b.F b.source A) := by
  let p : Hy (ℕ → Pot × Phase × ℝ → Prop) := fun n z =>
    b.small B n z.1 → b.Hit z.1 z.2.1 z.2.2 → z.1.VisitCost z.2.1 z.2.2 b.F b.source n
  have hex : ∃ n, Ev (∀ z, p n z) := by
    refine uniformize p (.of_forall fun z _ _ hl hp hs ht =>
      (hp (Book.smaller hs hl) ht).mono (by exact_mod_cast hl)) (fun z => ?_)
    by_cases hs : ∀ n, Ev (b.small B n z.1)
    · by_cases ht : Ev (b.Hit z.1 z.2.1 z.2.2)
      · obtain ⟨n,hn⟩ := ((h.by_small hs).visit_cost ht).exists
        exact ⟨n, filter_all _ => fun _ _ => ¡hn⟩
      · exact ⟨0, ev_imp.mpr fun _ => ev_imp.mpr fun e => (ht e).elim⟩
    · obtain ⟨n,hn⟩ := not_forall.mp hs
      exact ⟨n, ev_imp.mpr fun e => (hn e).elim⟩
  obtain ⟨n,hn⟩ := hex
  exact ⟨n, fun v hv => filter_all _ => fun X t => (¡hn) (v,X,t) ¡(hv.small n)⟩

/-! ## Control and assembly -/

structure Book.Bank (b : Book P) (B : ℝ) (v : Pot) (C : ℝ) : Prop extends b.Tested B v where
  control : Controlled b.D univ v 1 (b.run v) C
  time : ∀ X t, b.Hit v X t → |t-X.1.1| ≤ C

lemma Book.Tested.support {b : Book P} {v : Pot} {X : Phase} {C : ℝ}
    (h : b.Tested B v) (hs : b.seg X) (hp : b.run v X ≠ 0)
    (hc : 10000^2 < C) : X.2 ∈ Ioo 0 C := by
  have hw := (run_mask hs hp).wide h.toBrief
  have hu := Real.sqrt_pos.mp (hw.actual h.toBrief)
  have l := gap_upper hw.cut (h.safe.zone hs).q_le
  have s := pow_le_pow_left₀ (Real.sqrt_nonneg _) l 2
  rw [Real.sq_sqrt hu.le] at s
  exact ⟨hu,s.trans_lt hc⟩

lemma Ready.reserve (h : Ready b) (B) :
    ∃ C : ℝ, 1 ≤ C ∧ Ev (∀ s, b.D.width s ≤ C) ∧
      ∀ v : Hy Pot, Setup b B v → Ev (b.Bank B v C) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    (P.cd_right.continuous.sub P.cd_left.continuous).continuousOn
  obtain ⟨A,hA⟩ := h.cost B
  obtain ⟨M,hM,bd⟩ := Pot.Visit.bound 1 B A
  obtain ⟨C,hc,ck,ca,cm⟩ : ∃ C, 10000^2 < C ∧ K ≤ C ∧ A ≤ C ∧ M ≤ C :=
    ((eventually_gt_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)))).exists
  refine ⟨_,le_trans (by norm_num) hc.le,filter_all _ => fun s =>
    le_trans (hK ⟨_,(¡h.slowData.slow.range) s,rfl⟩) ck, fun v hv => ?_⟩
  filter_upwards [hv.tested,hA _ hv] with _ g cost
  have hb X (hs : b.seg X) :
      |b.run v X| ≤ C ∧ ‖fderiv ℝ (b.run v) X‖ ≤ C := by
    by_cases hm : b.Mask X
    · obtain ⟨_,ht⟩ := g.find_hit hm
      obtain ⟨h₁,h₂⟩ := bd (g.visit hm ht) g.good (cost _ _ ht)
      exact ⟨h₁.trans cm,h₂.trans cm⟩
    · have e := Book.run_empty (v := v) g.toCalm hs hm
      rw [e.eq_of_nhds,e.fderiv_eq]
      simpa using hM.trans cm
  exact ⟨g, ⟨fun {s y} _ hs u => (g.regular (X := ((s,y),u)) hs).2,
    fun {s y} _ hs u hp => g.support (X := ((s,y),u)) hs hp hc,
    fun _ hs _ => hb _ hs⟩, fun _ _ ht => (cost _ _ ht).time.trans ca⟩

variable {C L : ℝ}

lemma Setup.meets (h : Setup b B v) {w : Hy Pot}
    (hc : Ev (b.Bank B v C)) (hw : Ev (b.Bank B w C)) (hL : 0 < L) :
    Ev (Meets b.D univ L C v (b.run v) (b.run w)) := by
  refine ev_forall.mpr fun X => ev_imp.mpr fun _ => ev_imp.mpr fun hs =>
    ev_imp.mpr fun hp => ?_
  obtain ⟨t,ht⟩ := ev_exists.mp (filter_all _ =>
    (¡hc).find_hit (X := X) (Book.run_mask ¡hs ¡hp))
  filter_upwards [hc, hw, ht, h.weight hL ht] with _ c g t' weight
  have seg := t'.stays.ending.seg
  exact ⟨_,c.time _ _ t',(c.receives seg t'.sec).trans (g.receives seg t'.sec).symm,
    fun _ hr => ⟨mem_univ _,(t'.stays _ hr).seg,weight _ hr⟩⟩

lemma Setup.emission (h : Setup b B v) (hc : Ev (b.Bank B v C)) :
    P.Emission b.p b.W b.d v (b.run v) where
  cd := filter_all _ => fun s y hs u => ((¡hc).regular (X := ((s,y),u)) hs).1
  gain := filter_all _ => fun _ hj hv s y hs u => (¡hc).gain (X := ((s,y),u)) hs hj hv
  transport := filter_all _ => fun s y hs u =>
    ((¡hc).regular (X := ((s,y),u)) (Ioo_subset_Icc_self hs)).2.eqn
  anchor := by
    have hd : Ev (P.region = .core → ∀ t, b.d t = 0) :=
      ev_imp.mpr fun hr => h.slowData.core (ev_const.mp hr)
    exact filter_all _ => (¡hc).anchor ¡hd
  exact_wedge := filter_all _ => fun s y hw u =>
    (¡hc).exact_late (X := ((s,y),u)) ¡h.trial.exact_wedge ¡h.slowData.late hw
  core hr := filter_all _ => (¡hc).core hr
  early := filter_all _ => ((¡hc).early ¡h.slowData.slow.start ¡h.slowData.start).mono
    (fun _ hs _ hy _ hp => (hp (hs _ hy _)).elim)
  tracks := h.tracks
  thin hr := (h.short hr).elim
  limited _ := by
    refine Patch.limited_edge h.slowData.slow (filter_all _ => fun s u =>
      ((¡hc).control.carries (mem_univ s) (h.safe.edge_mem _) u).diff)
      (fun s u => .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.const C))
    exact filter_all _ => ((¡hc).control.bound (mem_univ s) (h.safe.edge_mem _) u).2

lemma Book.Calm.wedge {b : Book P} (h : b.Calm) (hw : ∀ s, b.D.width s ≤ C) :
    IsWedge b.D b.H b.W where
  subset _ _ h' := ⟨h.after h', h'.1⟩
  radial _ _ h' _ hr := ⟨h.reg.subset h'.1 hr,
    sub_nonneg.mpr ((abs_sub_left_of_mem_uIcc hr).trans (sub_nonneg.mp h'.2))⟩
  late := by
    filter_upwards [eventually_ge_atTop (b.H+C/b.θ)] with s hs y hy
    exact ⟨hy, sub_nonneg.mpr (((Box.width_ge hy (h.reg.anchor _)).trans (hw _)).trans
      ((div_le_iff₀' h.pos).mp (le_sub_iff_add_le'.mpr hs)))⟩

lemma Ready.engine (h : Ready b) (B : ℝ) {η : ℝ} (hp : 0 < η) :
    ∀ᶠ L in atTop, P.Engine b.p b.d b.H B L η b.W b.run := by
  obtain ⟨C,hc,hw,res⟩ := h.reserve B
  filter_upwards [eventually_gt_atTop 0,Controlled.sufficient B 1 hc hp] with L hL suff
  refine ⟨filter_all _ => (¡h.calm).wedge ¡hw, fun hv =>
    Setup.emission ⟨h,hv⟩ (res _ ⟨h,hv⟩), fun _ =>
      ⟨C,fun _ hv => filter_all _ => fun _ _ _ hy =>
        (¡(res _ ⟨h,hv⟩)).control.bound (mem_univ _) hy⟩,
    fun {v w} hv hz _ ha => ?_⟩
  have g : Setup b B v := ⟨h,hv⟩
  have f : Setup b B w := ⟨h,hz⟩
  have G := res v g
  have H := res w f
  exact filter_all _ => suff.compare (¡G).reg ¡hw (¡G).good (¡H).good
    (¡G).control (¡H).control ¡(g.meets G H hL) ¡(f.meets H G hL) ¡ha

public theorem complete : FiniteAPI where
  shortFlight R r hr := by
    filter_upwards [R.eventually_safe] with ε hε
    intro P p d H hd B η L₀ _ hp _
    obtain ⟨θ,ht⟩ := exists_near (𝓝[>] (0:ℝ))
    let b : Hy (Book P) := ⟨p,d,H,θ⟩
    have h : Ready b :=
      ⟨⟨hε,hr⟩,hd,ht.mem self_mem_nhdsWithin,ht.tendsto.mono_right nhdsWithin_le_nhds⟩
    obtain ⟨L,hL,he⟩ := ((eventually_ge_atTop L₀).and (h.engine B hp)).exists
    exact ⟨_,hL,b.W,b.run,he⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Adia.Finite.complete

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Finite
