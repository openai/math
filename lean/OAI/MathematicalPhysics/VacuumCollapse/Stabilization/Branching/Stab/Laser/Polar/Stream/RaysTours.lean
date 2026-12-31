module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Stream.RaysPrimitive
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Stream.RaysJourney
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Stream

open scoped Names

open_stabilization_methods

/-!
# The seam across a local aperture and the along-ray atlas

Here lane-time transport only inside a patch. Geometry includes
the full spoke and a fixed stamp in the overlap, reachable along
the overlap for every label there. The stamp radius is a smooth
implicit function. Hence propagation and uniqueness between seam
and overlap (as in GlobalK.Seam for global lanes).

The `Axis` class of a field on the punctured diamond is equivalent to
the smooth-log-polynomial class on its ray pullback (using origin
and radius). In particular radial integration returns actual fields in
the desired class. Here we do so for phases.
See [V] K7; Hl.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

section
open scoped Extensions.Matrix SmoothBranching.RealArith SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar SmoothBranching.Stab.Laser.Polar.Stream

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ GlobalK SmoothBranching.Stab.Laser.Ray SmoothBranching.Stab.Port Reef
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Room

variable (R : Room)

def elapsed (u : SkyPt) (r : ℝ) := R.side.sign * R.localPt (u, r) 0
def stamp (u : SkyPt) (r : ℝ) := R.position (u, r) 0

variable {R} {u : SkyPt} {r t : ℝ}

namespace Valid

variable (G : R.Valid) (hu : Dome R.d u)
include G hu

lemma speed (hr : |r| < 8 * R.f.L) :
    deriv (R.elapsed u) r ∈ Ioo 0.95 1.05 := by
  have hm := G.spoke_of hu hr
  have cd := (G.g.star.route_cd hm).fst.comp (f := fun x => (u.1, x, u.2)) (R.side.sign * r)
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have hd : HasDerivAt (fun t => R.side.sign * t) R.side.sign r := by
    simpa using (hasDerivAt_id' r).const_mul R.side.sign
  have h := (((cd.differentiableAt (by decide)).hasDerivAt.comp r hd).const_mul R.side.sign).deriv
  rw [mul_comm (deriv ..), R.side.sign_sign_mul] at h
  change deriv (R.elapsed u) r = _ at h
  rw [h]
  exact G.g.star.route_speed hm

lemma elapsed_df (hr : |r| < 8 * R.f.L) : DifferentiableAt ℝ (R.elapsed u) r :=
  differentiableAt_of_deriv_ne_zero
    (((by norm_num : (0 : ℝ) < 0.95).trans (G.speed hu hr).1).ne')

lemma elapsed_mono :
    StrictMonoOn (R.elapsed u) (Ioo (-(8 * R.f.L)) (8 * R.f.L)) :=
  strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun _ h => (G.elapsed_df hu (abs_lt.mpr h)).continuousAt.continuousWithinAt)
    (fun _ h => (by norm_num : (0 : ℝ) < 0.95).trans
      (G.speed hu (abs_lt.mpr (interior_subset (s := Ioo _ _) h))).1)

lemma elapsed_zero : R.elapsed u 0 = R.side.sign * u.1 := by
  rw [elapsed, G.localPt_zero hu]; rfl

lemma catchup (hr : r ∈ Ioo 0 (8 * R.f.L)) :
    R.side.sign * u.1 + 19 / 20 * r < R.elapsed u r := by
  have lt {t} (ht : t ∈ Icc 0 r) : |t| < 8 * R.f.L := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans_lt hr.2
  obtain ⟨t, ht, e⟩ := exists_deriv_eq_slope (R.elapsed u) hr.1
    (fun _ ht => (G.elapsed_df hu (lt ht)).continuousAt.continuousWithinAt)
    (fun _ ht => (G.elapsed_df hu (lt (Ioo_subset_Icc_self ht))).differentiableWithinAt)
  rw [G.elapsed_zero hu, sub_zero] at e
  have := (G.speed hu (lt (Ioo_subset_Icc_self ht))).1
  rw [e, lt_div_iff₀ hr.1] at this
  rw [show (0.95 : ℝ) = 19 / 20 by norm_num] at this
  rarith [this]

lemma stamp_zero : R.stamp u 0 = R.f.clock u.1 := by
  rw [stamp, position, chart, G.g.chart_time (G.trip_zero hu).dia_max, G.localPt_zero hu]; rfl

end Valid

namespace Trip

variable (h : R.Trip u r)
include h

lemma short : |r| < 8 * R.f.L := by
  rw [abs_of_nonneg h.nonneg]; exact h.bound.trans_le h.half

lemma stamp_cd : ContDiffAt ℝ ∞ (R.stamp u) r :=
  ((contDiff_apply ..).comp_contDiffAt _ h.position_cd).comp
    (f := fun t => (u, t)) r (contDiffAt_const.prodMk contDiffAt_id)

lemma clock : R.stamp u r = R.f.clock (R.localPt (u, r) 0) := h.g.chart_time h.dia_max

lemma stamp_lt (k : R.Trip u t) (ht : r < t) :
    R.side.sign * R.stamp u r < R.side.sign * R.stamp u t := by
  have hm := h.elapsed_mono h.dome (abs_lt.mp h.short) (abs_lt.mp k.short) ht
  rw [h.clock, k.clock]
  have h1 := abs_lt.mp (dia_time h.dia_max)
  have h2 := abs_lt.mp (dia_time k.dia_max)
  unfold elapsed at hm
  cases hs : R.side <;> simp [Half.sign, hs] at hm ⊢
  · exact h.g.clock_mono h1 h2 hm
  · exact h.g.clock_mono h2 h1 hm

lemma unique (k : R.Trip u t) (e : R.stamp u r = R.stamp u t) : r = t := by
  rcases lt_trichotomy r t with hr|hr|hr
  · exact ((h.stamp_lt k hr).ne (by rw [e])).elim
  · exact hr
  · exact ((k.stamp_lt h hr).ne (by rw [e])).elim

lemma between (k : R.Trip u t) {b : ℝ} (hb : b ∈ uIcc r t) : R.Trip u b := by
  rcases mem_uIcc.mp hb with H|H
  · exact k.down ⟨h.nonneg.trans H.1, H.2⟩
  · exact h.down ⟨k.nonneg.trans H.1, H.2⟩

lemma segment (k : R.Trip u t) {a : ℝ} (ha : a ∈ uIcc (R.stamp u r) (R.stamp u t)) :
    ∃ b ∈ uIcc r t, R.Trip u b ∧ R.stamp u b = a := by
  obtain ⟨b, hb, e⟩ := intermediate_value_uIcc
    (fun _ hb => (h.between k hb).stamp_cd.continuousAt.continuousWithinAt) ha
  exact ⟨_, hb, h.between k hb, e⟩

end Trip

namespace Step

variable (h : R.Step u r)
include h

lemma tc_pos : 0 < R.f.tc R.side (R.position (u, r)) := by
  have e : R.f.k R.side (R.position (u, r)) = _ := h.cov_eq
  rw [Cove.tc, LC.tc, h.g.vec_eq h.zone, e]
  exact mul_pos (mul_pos (by norm_num) (h.g.psScale_pos h.zone))
    (neg_pos.mpr (h.g.star.wav h.polar_max).neg)

lemma stamp_deriv :
    HasDerivAt (R.stamp u)
      (R.delay (u, r) * R.f.tc R.side (R.position (u, r))) r :=
  hasDerivAt_pi.mp h.position_deriv 0

lemma velocity {p : ℝ → V 4}
    (hp : ∀ᶠ t in 𝓝 r, p (R.stamp u t) = R.position (u, t)) :
    HasDerivAt p (R.f.velocity R.side (R.position (u, r))) (R.stamp u r) := by
  have hd := h.stamp_cd.hasStrictDerivAt (by decide)
  rw [h.stamp_deriv.deriv] at hd
  have hn := mul_ne_zero h.delay_ne h.tc_pos.ne'
  have he := hd.eventually_left_inverse hn
  have v := h.position_deriv.scomp_of_eq _ (hd.to_localInverse hn).hasDerivAt
    he.self_of_nhds.symm
  rw [mul_inv_rev, mul_smul, inv_smul_smul₀ h.delay_ne] at v
  apply v.congr_of_eventuallyEq
  rw [← hd.map_nhds_eq hn, EventuallyEq, eventually_map]
  filter_upwards [he, hp] with t e h
  rwa [Function.comp_apply, e]

end Step
end Room

/-! ## Spokes -/

namespace Jetty

def room (q : Inlet) (s : Half) (d : ℝ) : Room := ⟨q.c, s, d⟩

def gate (q : Inlet) (s) (l : Label) := rz (q.c.toChart (q.seam s l))

variable {q : Inlet} (G : q.Core) {s : Half} {l : Label} {d r t : ℝ} {x : V 4}
include G

lemma atStep (h : q.On s l x) (hd : d ≤ q.c.maxT) (hx : x ∈ q.c.diamond d) :
    ∃ r, (room q s d).Step (domePoint l) r ∧ x = (room q s d).position (domePoint l, r) := by
  have v : (room q s d).Valid := ⟨G.toCore, hd⟩
  rw [← h.eq]
  have p := G.punct h hd hx
  refine ⟨_, v.boarding_step p, ?_⟩
  change x = q.c.chart ((room q s d).localPt ((room q s d).boarding (q.c.toChart x)))
  rw [v.right_inv p, G.right_inv h.mem]

lemma onStep (hl : l ∈ q.labels) (h : (room q s d).Step (domePoint l) r) :
    q.On s l ((room q s d).position (domePoint l, r)) :=
  (G.on_iff h.top h.punct hl).mpr h.origin_eq

lemma side (h : q.On s l x) : 0 < s.sign * (x 0 - q.c.clock l.1) := by
  obtain ⟨r, hr, rfl⟩ := atStep G h le_rfl h.mem
  have e := (hr.trip_zero hr.dome).stamp_lt hr.toTrip hr.pos
  rw [hr.stamp_zero hr.dome] at e
  rw [mul_sub]
  exact sub_pos.mpr e

lemma only (h : q.On s l x) {s' y} (k : q.On s' l y) (e : x 0 = y 0) : x = y := by
  have hs : s = s' := by
    have a := side G h
    have b := side G k
    cases s <;> cases s' <;> try rfl
    all_goals simp [Half.sign] at a b
    · exact ((b.trans a).ne e.symm).elim
    · exact ((a.trans b).ne e).elim
  subst s'
  obtain ⟨r, hr, rfl⟩ := atStep G h le_rfl h.mem
  obtain ⟨t, ht, rfl⟩ := atStep G k le_rfl k.mem
  rw [hr.unique ht.toTrip e]

lemma point (h : q.On s l x) : q.point l (x 0) = x := by
  have ne : x 0 ≠ q.c.clock l.1 := fun e => (side G h).ne' (by rw [e, sub_self, mul_zero])
  rw [Inlet.point, ite_eq_right ne]
  obtain ⟨a, s', k⟩ := Classical.epsilon_spec
    (show ∃ y, y 0 = x 0 ∧ ∃ s, q.On s l y from ⟨x, rfl, s, h⟩)
  exact only G k h a

lemma point_deriv (h : q.On s l x) :
    HasDerivAt (q.point l) (q.c.velocity s x) (x 0) := by
  obtain ⟨r, hr, rfl⟩ := atStep G h le_rfl h.mem
  exact hr.velocity (hr.near_step.mono fun _ ht => point G (onStep G h.small ht))

lemma segment (h : q.On s l x)
    (hd : d ≤ q.c.maxT) (hx : x ∈ q.c.diamond d)
    (ht : t ∈ uIcc (q.c.clock l.1) (x 0)) (hne : t ≠ q.c.clock l.1) :
    q.On s l (q.point l t) ∧ q.point l t 0 = t ∧ q.point l t ∈ q.c.diamond d := by
  obtain ⟨r, hr, rfl⟩ := atStep G h hd hx
  obtain ⟨b, _, hb, e⟩ := (hr.trip_zero hr.dome).segment (a := t) hr.toTrip
    (by rw [hr.stamp_zero hr.dome]; exact ht)
  have bp : 0 < b := hb.nonneg.lt_of_ne (fun e' => hne (by
    rw [← e, ← e', hr.stamp_zero hr.dome]; rfl))
  have on := onStep G h.small (Room.Step.mk hb bp)
  have hp : q.point l t = (room q s d).position (domePoint l, b) := e ▸ point G on
  rw [hp]
  exact ⟨on, e, _, hb.dia, rfl⟩

/-! ## The gate

The unsigned-radius spoke hits the seam before leaving the diamond,
at the radius we call `gate`. It suffices to test the signed local time
`elapsed`: within the patch, `2*L` marks the gate; on the lane,
`L` separates overlap from hole. The local speed bound gives uniform
jet bounds for the implicit gate equation.
-/

private lemma short (s : Half) (hl : l ∈ q.labels) :
    |s.sign * l.1| < q.c.L / 100 := by
  rw [abs_mul, s.abs_sign, one_mul]; exact G.short hl

lemma overlap (hl : l ∈ q.labels) (h : (room q s d).Step (domePoint l) r) :
    (room q s d).position (domePoint l, r) ∈ q.overlap d ↔
      q.c.L < (room q s d).elapsed (domePoint l) r := by
  let R := room q s d
  have e : q.c.toChart _ = _ := h.back
  rw [G.overlap_iff (d := d) (x := R.position _) h.top ⟨_, h.dia, rfl⟩, e, h.rz_eq]
  have he : |R.localPt (domePoint l, r) 0| = |R.elapsed (domePoint l) r| := by
    rw [Room.elapsed, abs_mul, R.side.abs_sign, one_mul]
  rw [he, lt_abs]
  refine ⟨fun hx => ?_, fun hx => .inl (.inl hx)⟩
  have n : s.sign * l.1 + 19 / 20 * r < R.elapsed (domePoint l) r :=
    h.catchup h.dome ⟨h.pos, h.bound.trans_le h.half⟩
  rcases hx with (k|k)|k
  all_goals rarith [k, n, (abs_lt.mp (short G s hl)).1, G.L_pos, h.pos]

private lemma eight : q.c.Range (8 * q.c.L) :=
  ⟨le_rfl, mul_lt_mul_of_pos_right (by norm_num) G.L_pos⟩

lemma find_gate (s : Half) (hd : q.c.Range d) (hl : l ∈ q.labels) :
    let R := room q s d
    let u := domePoint l
    ∃ r, R.Step u r ∧ R.elapsed u r = 2 * q.c.L := by
  intro R u
  have L := G.L_pos
  have v : R.Valid := ⟨G.toCore, hd.top.le⟩
  have hu : Dome R.d u := G.dome hd.1 hl
  have lo : R.elapsed u 0 < 2 * q.c.L := by
    rw [v.elapsed_zero hu]
    exact (abs_lt.mp (short G s hl)).2.trans (by rarith [L])
  have hi : 2 * q.c.L < R.elapsed u (5 / 2 * q.c.L) :=
    lt_trans (by
      change _ < s.sign * l.1 + 19 / 20 * (5 / 2 * q.c.L)
      rarith [(abs_lt.mp (short G s hl)).1, L])
      (v.catchup hu ⟨by positivity, mul_lt_mul_of_pos_right (by norm_num) L⟩)
  have n {r} (hr : r ∈ Icc 0 (5 / 2 * q.c.L)) : |r| < 8 * R.f.L := by
    rw [abs_of_nonneg hr.1]
    exact hr.2.trans_lt (mul_lt_mul_of_pos_right (by norm_num) L)
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc (show 0 ≤ 5 / 2 * q.c.L by positivity)
    (fun _ hr => (v.elapsed_df hu (n hr)).continuousAt.continuousWithinAt) ⟨lo.le, hi.le⟩
  have rp := hr.1.lt_of_ne (fun h => lo.ne (h.symm ▸ e))
  refine ⟨r, v.mkStep ?_ hu ⟨rp, ?_⟩ ?_, e⟩
  · change d / 2 < 8 * q.c.L
    rarith [hd.2, L]
  · change r ≤ d / 2
    rarith [hr.2, hd.1, L]
  · have t := congrArg abs e
    rw [Room.elapsed, abs_mul, R.side.abs_sign, one_mul, abs_of_pos (show 0 < 2 * q.c.L by positivity)] at t
    have a : (R.trail (u, r)).r = R.side.sign * r :=
      v.g.star.route_r (v.spoke_of hu (n hr))
    change |R.localPt (u, r) 0| + 2 * |(R.trail (u, r)).r| < d
    rw [t, a, abs_mul, R.side.abs_sign, one_mul, abs_of_pos rp]
    rarith [hr.2, hd.1, L]

structure Gate (q : Inlet) (s) (d) (l) : Prop where
  step : (room q s d).Step (domePoint l) (gate q s l)
  elapsed : (room q s d).elapsed (domePoint l) (gate q s l) = 2 * q.c.L
  seam : q.seam s l = (room q s d).position (domePoint l, gate q s l)
  onSeam : q.On s l (q.seam s l)
  stamp : q.seam s l 0 = q.stamp s
  overlap : q.seam s l ∈ q.overlap d

lemma gate_ok (s : Half) (hd : q.c.Range d) (hl : l ∈ q.labels) : Gate q s d l := by
  obtain ⟨r, h, e⟩ := find_gate G s hd hl
  have on := onStep G hl h
  have a : _ = q.stamp s := h.clock.trans (congrArg q.c.clock (by
    rw [← e]
    exact (s.sign_sign_mul _).symm))
  have b : q.seam s l = (room q s d).position (domePoint l, r) := by
    rw [Inlet.seam, ←a]; exact point G on
  have d : gate q s l = r := by
    rw [gate, b, (show q.c.toChart _ = _ from h.back), h.rz_eq]
  subst r
  exact ⟨h, e, b, b.symm ▸ on, by rw [b]; exact a, b.symm ▸ (overlap G hl h).mpr
    (e.trans_gt (by rarith [G.L_pos]))⟩

lemma overlap_segment (h : q.On s l x)
    (hd : q.c.Range d) (hx : x ∈ q.overlap d) (ht : t ∈ uIcc (q.stamp s) (x 0)) :
    q.On s l (q.point l t) ∧ q.point l t 0 = t ∧ q.point l t ∈ q.overlap d := by
  have g := gate_ok G s hd h.small
  rw [← g.stamp, g.seam] at ht
  obtain ⟨r, hr, rfl⟩ := atStep G h hd.top.le hx.1
  obtain ⟨b, hb', hb, e⟩ := g.step.segment hr.toTrip ht
  have hs := Room.Step.mk hb (lt_of_lt_of_le (lt_min g.step.pos hr.pos) hb'.1)
  have on := onStep G h.small hs
  have hp : q.point l t = (room q s d).position (domePoint l, b) := e ▸ point G on
  rw [hp]
  refine ⟨on, e, (overlap G h.small hs).mpr ?_⟩
  have n := (hb.elapsed_mono hb.dome).monotoneOn
  rcases mem_uIcc.mp hb' with l|l
  · exact (g.elapsed.trans_gt (by rarith [G.L_pos])).trans_le
      (n (abs_lt.mp g.step.short) (abs_lt.mp hb.short) l.1)
  · exact ((overlap G h.small hr).mp hx).trans_le
      (n (abs_lt.mp hr.short) (abs_lt.mp hb.short) l.1)

/-! ## Seam regularity -/

lemma domePoint_cd (hl : l ∈ q.labels) : ContDiffAt ℝ ∞ domePoint l :=
  Chart.domePoint_cd ((G.narrow hl).trans (by norm_num))

variable (s)

private def err (q : Inlet) (s : Half) (p : Label × ℝ) :=
  (room q s (8 * q.c.L)).elapsed (domePoint p.1) p.2 - 2 * q.c.L

private lemma root (hl : l ∈ q.labels) : err q s (l, gate q s l) = 0 :=
  sub_eq_zero.mpr (gate_ok G s (eight G) hl).elapsed

private lemma cd (hl : l ∈ q.labels) :
    ContDiffAt ℝ ∞ (err q s) (l, gate q s l) :=
  let g := gate_ok G s (eight G) hl
  let c := ((contDiff_apply ℝ ℝ (0 : Fin 4)).comp_contDiffAt _ g.step.localPt_cd).comp
    (f := fun p : Label × ℝ => (domePoint p.1, p.2)) (l, gate q s l)
    (((domePoint_cd G hl).comp (f := Prod.fst) (l, gate q s l) contDiffAt_fst).prodMk contDiffAt_snd)
  (contDiffAt_const.mul c).sub contDiffAt_const

private def last (q : Inlet) (s : Half) (l : Label) : ℝ →L[ℝ] ℝ :=
  fderiv ℝ (err q s) (l, gate q s l) ∘L .inr ℝ Label ℝ

omit G in
private lemma invert {v : ℝ →L[ℝ] ℝ} (h : v 1 ≠ 0) : v.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (v 1) h), ?_⟩
  ext; simp [ContinuousLinearEquiv.unitsEquivAut_apply]

private lemma speed (hl : l ∈ q.labels) :
    last q s l 1 ∈ Ioo 0.95 1.05 := by
  have g := gate_ok G s (eight G) hl
  have hd := ((cd G s hl).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    (f := fun r => (l, r)) (gate q s l) ((hasDerivAt_const _ l).prodMk (hasDerivAt_id _))
  have hx := (g.step.elapsed_df g.step.dome g.step.short).hasDerivAt.sub_const (2 * q.c.L)
  rw [show last q s l 1 = _ from hd.unique hx]
  exact g.step.speed g.step.dome g.step.short

lemma gate_cd (hl : l ∈ q.labels) : ContDiffAt ℝ ∞ (gate q s) l := by
  have g := gate_ok G s (eight G) hl
  have c := cd G s hl
  have n : (∞ : ℕ∞ω) ≠ 0 := by decide
  have i := invert ((by norm_num : (0 : ℝ) < 0.95).trans (speed G s hl).1).ne'
  have hc := c.contDiffAt_implicitFunction n i
  apply hc.congr_of_eventuallyEq
  have ht := hc.continuousAt.tendsto
  erw [c.implicitFunction_apply_self] at ht
  filter_upwards [q.labels_open.mem_nhds hl, c.eventually_apply_implicitFunction n i,
    ht (Ioo_mem_nhds (abs_lt.mp g.step.short).1 (abs_lt.mp g.step.short).2)]
    with k hk e hx
  have j := gate_ok G s (eight G) hk
  apply (j.step.elapsed_mono j.step.dome).injOn (abs_lt.mp j.step.short) hx
  exact sub_left_inj.mp ((root G s hk).trans ((e.trans (root G s hl)).symm))

lemma seam_cd (hl : l ∈ q.labels) : ContDiffAt ℝ ∞ (q.seam s) l := by
  have g := gate_ok G s (eight G) hl
  have c := g.step.position_cd.comp (f := fun l => (domePoint l, gate q s l)) l
    ((domePoint_cd G hl).prodMk (gate_cd G s hl))
  apply c.congr_of_eventuallyEq
  filter_upwards [q.labels_open.mem_nhds hl] with k hk using (gate_ok G s (eight G) hk).seam

end Jetty

/-! ## Uniform estimates: the window of a family of rooms -/

/-- Package core hypotheses for a family of rooms. -/
structure Hotel where
  p : Pier
  side : Half
  d : ℝ
  g : p.Core
  hd : p.Range d

namespace Hotel

variable (H : Hotel)

def R : Hy Room := ⟨H.p.c, H.side, H.d⟩

lemma valid : Ev H.R.Valid :=
  H.g.core.and (H.g.top H.hd) |>.mono fun h => ⟨h.1, h.2.le⟩

def win : Window SkyPt where
  s := H.R.trips
  star := .of_forall {
    nonneg := Room.Trip.nonneg
    down := fun h h₁ h₂ => Room.Trip.down h ⟨h₁, h₂⟩
    right := Room.Trip.near }
  bounded {β} x hx := by
    have he : Ev (x ∈ Room.cap H.d ×ˢ Icc 0 (H.d / 2)) :=
      hx.mono fun h =>
        ⟨⟨(Room.Trip.dome h).1.le, (Room.Trip.dome h).2⟩,
         Room.Trip.nonneg h, (Room.Trip.bound h).le⟩
    exact (JAt.of_compact (s := True) (b := β) ((Room.isCompact_cap _).prod isCompact_Icc)
      (fun _ _ => contDiffAt_id) he).val

variable {x : Hy VisitPt}

lemma dia (hx : Ev (x ∈ H.win.s)) :
    Ev (H.R.localPt x ∈ Ray.dia (15 * H.p.L)) :=
  hx.mono fun h => dia_mono H.hd.2.le (Room.Trip.dia h)

lemma diamond (hx : Ev (x ∈ H.win.s)) :
    Ev (H.R.position x ∈ H.p.c.diamond (15 * H.p.L)) :=
  (H.dia hx).mono fun h => ⟨_, h, rfl⟩

lemma circle (hx : Ev (x ∈ H.win.s)) :
    Ev (H.R.trail x ∈ H.p.circle) :=
  hx.mono fun h => ⟨⟨(Room.Trip.polar h).1.trans H.hd.2, (Room.Trip.polar h).2⟩,
    (Room.Trip.look_dome h).2⟩

lemma trail : Tame .base H.win.s H.R.trail := by
  intro x hx
  have h : TameAt .base H.R.aim x :=
    tame_map (H.win.tame_id x hx) ((show ContDiff ℝ ∞
      (fun x : VisitPt => spoke H.side x.1 x.2) from
      contDiff_fst.fst.prodMk ((contDiff_const.mul contDiff_snd).prodMk contDiff_fst.snd)))
  refine h.comp_left (H.g.route ?_)
  filter_upwards [hx] with i h
  change H.R.Trip x.1 x.2 at h
  refine ⟨h.dome.1.trans H.hd.2, ?_, h.dome.2⟩
  change 2 * |H.R.side.sign * x.2| < _
  rw [abs_mul, H.R.side.abs_sign, one_mul, abs_of_nonneg h.nonneg]
  exact (lt_div_iff₀' (by norm_num)).mp h.bound |>.trans H.hd.2

lemma localPt : Tame .base H.win.s H.R.localPt := by
  intro x hx
  apply (H.trail x hx).comp_left (g := Pnt.point)
  apply JAt.of_compact (compact_pdisc (15 * H.p.L)) _ ((H.circle hx).mono (fun h => circle_subset _ h))
  exact fun _ hp => Pnt.cd_point (pdisc_inside (show 15 * H.p.L < _ from lt_add_one _) hp).2

lemma position : Tame .base H.win.s H.R.position :=
  fun _ hx => (H.localPt _ hx).comp_left (H.g.chart (H.dia hx))

end Hotel

/-- Likewise when also using labels and the seam. -/
structure Dock where
  h : Harbor
  side : Half
  d : ℝ
  g : h.Core
  hd : h.Range d

namespace Dock

open Jetty

variable (B : Dock) {l : Hy Label}

def H : Hotel := ⟨B.h.pier, B.side, B.d, B.g.pier, B.hd⟩

abbrev R : Hy Room := B.H.R
abbrev p : Pier := B.h.pier
abbrev q : Hy Inlet := B.h.q

abbrev stop : Hy (Label → ℝ) := gate B.q B.side

lemma gates (hl : Ev (l ∈ B.q.labels)) : Ev (Gate B.q B.side B.d l) :=
  ((B.g.core.and (B.g.range B.hd)).and hl).mono
    fun h => gate_ok h.1.1 _ h.1.2 h.2

lemma visit (hl : Ev (l ∈ B.q.labels)) :
    Ev ((domePoint l, B.stop l) ∈ B.H.win.s) :=
  (B.gates hl).mono fun h => h.step.toTrip

lemma tame_label {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Label → E} (hl : Ev (l ∈ B.q.labels)) (cd : ∀ l, rad l.2 < 1 → ContDiffAt ℝ ∞ f l) :
    TameAt .base f l := by
  refine JAt.of_compact (isCompact_Icc (a := -B.d) (b := B.d) |>.prod (isCompact_rad_le (1 / 8)))
    (fun l hl => cd l (lt_of_le_of_lt hl.2 (by norm_num))) ?_
  filter_upwards [hl, B.g.core, B.g.range B.hd] with i hl g hd
  exact ⟨abs_le.mp (g.dome hd.1 hl).1.le, (g.narrow hl).le⟩

lemma label (hl : Ev (l ∈ B.q.labels)) : TameAt .base id l :=
  B.tame_label hl (fun _ _ => contDiffAt_id)

lemma dome (hl : Ev (l ∈ B.q.labels)) : TameAt .base domePoint l :=
  B.tame_label hl (fun _ => Chart.domePoint_cd)

private lemma bound (hl : Ev (l ∈ B.q.labels)) : ‖B.stop l‖ ≲[.base] 1 :=
  (B.H.win.tame_radius _ (B.visit hl)).val

private lemma tame_err (hl : Ev (l ∈ B.q.labels)) :
    TameAt .base (err B.q B.side) (l, B.stop l) := by
  have p := tame_pair (B.label hl).val (B.bound hl)
  have h := ((p.fst.comp_left (B.dome hl)).prodMk p.snd).comp_left (B.H.localPt _ (B.visit hl))
  have he := tame_map (h.apply 0)
    ((contDiff_const (c := B.side.sign)).mul contDiff_id)
  refine he.sub (JAt.const (c := 2 * B.q.c.L) ?_)
  have e : Ev (B.q.c.L = B.h.L) := B.g.pier.eqL
  ugrow [e]

private lemma unit (hl : Ev (l ∈ B.q.labels)) :
    UnitOn .base (last B.q B.side l) := by
  obtain ⟨A, h⟩ := shadow (B.tame_err hl).fderiv
  have e : Near (𝓝 (A ∘L .inr ℝ Label ℝ)) (last B.q B.side l) :=
    h.map_nhds (continuousAt_id.clm_comp continuousAt_const)
  apply UnitOn.of_near _ e
  have a := (e.clm_apply (.const 1)).closed (isClosed_Ici (a := 0.95))
    ((B.g.core.and hl).mono fun h => (speed h.1 B.side h.2).1.le)
  exact invert ((by norm_num : (0 : ℝ) < 0.95).trans_le a).ne'

lemma gate_tame (hl : Ev (l ∈ B.q.labels)) : TameAt .base B.stop l := by
  have cd : Ev (ContDiffAt ℝ ∞ B.stop l) :=
    (B.g.core.and hl).mono fun h => gate_cd h.1 B.side h.2
  refine ⟨fun k => ?_, fun _ => cd⟩
  have j := ((B.tame_err hl).jet (k + 1)).implicit (g := B.stop)
    (by omega) (B.unit hl) (cd.mono fun c => c.continuousAt)
    ((B.g.core.and hl).mono fun h =>
      Eventually.mono (B.q.labels_open.mem_nhds h.2) fun _ => root h.1 B.side)
  simpa only [sub_add_cancel] using (j.add (.const (B.bound hl))).of_le (.of_forall (Nat.le_succ k))

lemma seam_tame (hl : Ev (l ∈ B.q.labels)) : TameAt .base (B.q.seam B.side) l :=
  (((B.dome hl).prodMk (B.gate_tame hl)).comp_left (B.H.position _ (B.visit hl))).congr
    (((B.g.core.and (B.g.range B.hd)).and hl).mono fun h =>
      Eventually.mono (B.q.labels_open.mem_nhds h.2) fun _ hx =>
        (gate_ok h.1.1 B.side h.1.2 hx).seam)

end Dock

/-! ## Lane uniqueness on an overlap -/

namespace Jetty

variable {q : Inlet} (G : q.Core) {s : Half} {l : Label} {t : ℝ} {x : V 4}

lemma tc_pos (G : q.Core) (h : q.On s l x) : 0 < q.c.tc s x := by
  obtain ⟨_, hr, rfl⟩ := atStep G h le_rfl h.mem
  exact hr.tc_pos

lemma φ_cd (G : q.Core) (h : q.On s l x) : ContDiffAt ℝ ∞ (q.c.φ s) x :=
  (G.launch_cd h).fst

lemma rate_cd (G : q.Core) (h : q.On s l x) : ContDiffAt ℝ ∞ (q.c.rate s) x :=
  (LC.phaseRate_cd (z := (q.c.lc x, jCov (q.c.φ s) x)) (tc_pos G h).ne').comp
    (f := fun x => (q.c.lc x, jCov (q.c.φ s) x)) x
    ((G.lc_cd h.mem).prodMk (((j1_cd (φ_cd G h) (by decide)).snd).prodMk
      (hess_cd (φ_cd G h) (by decide))))

lemma theta {w : WaveFn} {θ : ℝ} (h : ContDiffAt ℝ ∞ w (x, θ)) :
    HasDerivAt (fun t => w (x, t)) (dTheta w (x, θ)) θ :=
  (h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (f := fun t => (x, t)) θ
    ((hasDerivAt_const θ x).prodMk (hasDerivAt_id θ))

lemma wave_transport (c : Cove) (φ : PhaseFn) {w : WaveFn} {θ : ℝ}
    (h : DifferentiableAt ℝ (dTheta w) (x, θ)) :
    c.W φ w (x, θ) =
      (c.lc x).transport (jCov φ x) (j1 (fun y => dTheta w (y, θ)) x) := by
  have hf := h.hasFDerivAt.comp (f := fun y => (y, θ)) x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const _ _))
  unfold Cove.W
  apply congrArg
  refine Prod.ext rfl (funext fun i => ?_)
  change dSpace i (dTheta w) (x, θ) = fderiv ℝ (dTheta w ∘ fun y => (y, θ)) x _
  rw [hf.fderiv]
  rfl

include G

lemma deriv (hp : q.On s l (q.point l t)) (ht : q.point l t 0 = t) :
    HasDerivAt (q.point l) (q.c.velocity s (q.point l t)) t :=
  by simpa only [ht] using point_deriv G hp

lemma phase_deriv (hp : q.On s l (q.point l t)) (ht : q.point l t 0 = t)
    {f : PhaseFn} (hf : ContDiffAt ℝ ∞ f (q.point l t)) :
    HasDerivAt (fun a => f (q.point l a))
      (-(q.c.tc s (q.point l t))⁻¹ * q.c.D (q.c.φ s) f (q.point l t)) t := by
  have h := (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (deriv G hp ht)
  rw [Cove.velocity, LC.vel, map_smul, fderiv_apply_eq_sum_pd] at h
  rw [Cove.D, neg_mul_neg]
  exact h

lemma wave_deriv (hp : q.On s l (q.point l t)) (ht : q.point l t 0 = t)
    {w : WaveFn} {θ : ℝ} (hw : ContDiffAt ℝ ∞ w (q.point l t, θ)) :
    let y := q.point l t
    HasDerivAt (fun a => dTheta w (q.point l a, θ))
      (q.c.rate s y *ᵥ dTheta w (y, θ) + (q.c.tc s y)⁻¹ • q.c.W (q.c.φ s) w (y, θ)) t := by
  have h := (cd_dTheta hw (m := ∞) (by decide)).differentiableAt (by decide)
  have d := (h.comp (f := fun x => (x, θ)) _ (differentiableAt_id.prodMk
    (differentiableAt_const _))).hasFDerivAt.comp_hasDerivAt t (deriv G hp ht)
  rw [fderiv_apply_eq_sum_pd] at d
  dsimp only
  have n := (tc_pos G hp).ne'
  rw [wave_transport _ _ h, LC.transport_eq_rate]
  case h => exact n
  let y := q.point l t
  let a := q.c.rate s y *ᵥ dTheta w (y, θ)
  change HasDerivAt _ (a + (q.c.tc s y)⁻¹ • (q.c.tc s y • (_ - a))) t
  rw [inv_smul_smul₀ n, add_sub_cancel]
  exact d

private lemma uniq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ} (hd : q.c.Range d) (f g : V 4 → E) (A : V 4 → E →L[ℝ] E)
    (cd : ∀ z ∈ laneRegion q d s, ContinuousAt A z)
    (df : ∀ l t, q.On s l (q.point l t) → q.point l t 0 = t →
      q.point l t ∈ laneRegion q d s →
      let z := q.point l t
      ∃ b, HasDerivAt (f ∘ q.point l) (A z (f z) + b) t ∧
        HasDerivAt (g ∘ q.point l) (A z (g z) + b) t)
    (e : ∀ l, q.size l < 10 → q.seam s l ∈ laneRegion q d s →
      f (q.seam s l) = g (q.seam s l)) :
    EqOn f g (laneRegion q d s) := by
  rintro y ⟨hy, l, h, hl⟩
  let p := q.point l
  let i := uIcc (q.stamp s) (y 0)
  have j := gate_ok G s hd h.small
  rw [← point G h]
  have m : ∀ t ∈ i, q.On s l (p t) ∧ p t 0 = t ∧ p t ∈ laneRegion q d s := fun t ht =>
    let ⟨on, et, n⟩ := overlap_segment G h hd hy ht
    ⟨on, et, n, l, on, hl⟩
  choose! b f' g' using fun t (ht : t ∈ i) => df l t (m t ht).1 (m t ht).2.1 (m t ht).2.2
  have c : ContinuousOn (A ∘ p) i := fun t ht =>
    let ⟨on, et, n⟩ := m t ht
    ((cd _ n).comp (deriv G on et).continuousAt).continuousWithinAt
  exact unique_linear_ode (γ := f ∘ p) (δ := g ∘ p) (b := b) isPreconnected_uIcc c
    (fun t ht => (f' t ht).hasDerivWithinAt) (fun t ht => (g' t ht).hasDerivWithinAt)
    left_mem_uIcc (e l hl ⟨j.overlap, l, j.onSeam, hl⟩) right_mem_uIcc

omit G in
private lemma theta_unique {m n m' n'} {v w : ℝ → Ten ℝ}
    (hv : Musical m n v) (hw : Musical m' n' w)
    (h : ∀ t, HasDerivAt (v - w) 0 t) (t : ℝ) : v t = w t := by
  have k : (fun a => v a - w a) = fun _ => v t - w t :=
    funext fun a => is_const_of_deriv_eq_zero (fun a => (h a).differentiableAt)
      (fun a => (h a).deriv) a t
  apply sub_eq_zero.mp
  rw [← circleMean_const (v t - w t), ← k, circleMean_sub hv.trig.continuous hw.trig.continuous,
    hv.mean, hw.mean, sub_self]

end Jetty

open Jetty
theorem tramLite : TramLite where
  phase_unique G _ hd _ _ _ hf hg he hs := by
    refine uniq G hd _ _ (fun _ => 0) (fun _ _ => continuousAt_const) ?_
      (fun l hl _ => hs l hl)
    intro l t h e hx
    simp only [zero_apply, zero_add]
    refine ⟨_, phase_deriv G h e (hf _ hx), ?_⟩
    rw [he _ hx]; exact phase_deriv G h e (hg _ hx)
  wave_unique := by
    intro q G d hd s m n m' n' v w hv hw hv' hw' he hs
    rintro ⟨x, u⟩ hx
    refine theta_unique (hv' _ hx) (hw' _ hx) ?_ u
    intro t
    have h : dTheta v (x, t) = dTheta w (x, t) := by
      refine uniq G hd (fun x => dTheta v (x, t)) (fun x => dTheta w (x, t))
        (fun x => mulVecB (q.c.rate s x)) ?_ ?_ ?_ hx
      · rintro z ⟨_, l, h, _⟩
        exact mulVecB.continuous.continuousAt.comp (rate_cd G h).continuousAt
      · intro l a p e hz
        refine ⟨_, wave_deriv G p e (hv _ hz), ?_⟩
        rw [he _ hz]; exact wave_deriv G p e (hw _ hz)
      · intro l hl hz
        have d := theta (x := q.seam s l) (θ := t) (hv _ hz)
        rw [funext (hs l hl)] at d
        exact d.unique (theta (hw _ hz))
    simpa only [h, sub_self] using (theta (θ := t) (hv _ hx)).sub (theta (hw _ hx))

theorem tram [TramLite] : Tram where
  seam_on G s hl := (gate_ok G s (eight G) hl).onSeam
  seam_overlap G s _ hd hl := (gate_ok G s hd hl).overlap
  seam_time G s hl := (gate_ok G s (eight G) hl).stamp
  seam_cd G s hl := seam_cd G s hl
  seam_tame := by
    intro h G s β l hl
    let B : Dock := ⟨h, s, 8 * h.L, G,
      le_rfl, mul_lt_mul_of_pos_right (by norm_num) G.L_pos⟩
    exact (B.seam_tame hl).mono_budget (Budget.base_le _)
  point := point
  point_deriv := point_deriv
  side := side
  segment G _ _ _ h _ hd hx _ ht := segment G h hd hx ht
  overlap_segment G _ _ _ h _ hd hx _ ht := overlap_segment G h hd hx ht
  phase_unique := by
    intro h G d hd β γ s f g hf hg he hs
    filter_upwards [G.core, G.range hd, hf.smooth, hg.smooth, he, hs] with i G hd hf hg he hs
    exact TramLite.phase_unique G hd
      (fun x hx => hf x ⟨hx.1, h.q.lane_mono _ (by norm_num) hx.2⟩)
      (fun x hx => hg x ⟨hx.1, h.q.lane_mono _ (by norm_num) hx.2⟩) he hs
  wave_unique := by
    intro h G d hd β γ s n m v w hv hw he hs
    obtain ⟨_, mv⟩ := hv.musical
    obtain ⟨_, mw⟩ := hw.musical
    have n : (0 : ℝ) < 10 := by norm_num
    filter_upwards [G.core, G.range hd, hv.regular.smooth, hw.regular.smooth, mv, mw, hv.off n,
      hw.off n, he, hs]
      with i G hd hv hw mv mw ov ow he hs z hz
    by_cases k : z.1 ∈ h.q.lane s 10
    · exact TramLite.wave_unique G hd (fun z hz => hv z hz.1) (fun z hz => hw z hz.1)
        (fun x hx => mv x hx.1) (fun x hx => mw x hx.1) he hs ⟨hz, k⟩
    · rw [ov z hz k, ow z hz k]

open scoped SmoothBranching.FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : Budget}

/-! ## Geometry of the window -/

theorem Tame.budget {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Hy (Set X)} {f : Hy (X → E)} (h : Tame .base S f) : Tame β S f :=
  fun x hx => (h x hx).mono_budget β.base_le

namespace Hotel
open scoped SmoothBranching.Ultra.JGrow

variable (H : Hotel)

lemma look : Tame .base H.win.s H.R.look :=
  fun x hx => (H.trail x hx).fst.prodMk (H.trail x hx).snd.snd

lemma delay : Tame .base H.win.s H.R.delay := by
  intro x hx
  have b := (H.position x hx).comp_left (H.g.psScale (H.diamond hx))
  have p := H.g.psScale_lower (H.diamond hx)
  have a := (H.trail x hx).comp_left (H.g.factor (H.circle hx))
  change TameAt .base (fun y =>
    H.side.sign * H.p.c.cone.factor (H.R.trail y) /
    (2 * H.p.c.psScale (H.R.position y))) x
  jgrow [a, b, p]

lemma rate : Tame .base H.win.s H.R.rate := by
  intro x hx
  have b := (H.position x hx).comp_left (H.g.lc (H.diamond hx))
  have k := (H.trail x hx).comp_left (H.g.k (H.circle hx))
  have pot := tame_map (b.prodMk (k.prodMk (.const (c := 0) (.const _))))
    (LC.phasePot_cd)
  have sc := tame_map ((H.trail x hx).comp_left (H.g.boxRem (H.circle hx)))
    ((((contDiff_const (c := H.side.sign)).mul contDiff_id).div_const 2)
      |>.smul (contDiff_const (c := (1 : MatAmp))))
  refine sc.add ?_
  simpa only [mul_one] using! (H.delay x hx).smul pot

lemma lift : Tame β H.win.s H.R.liftM ∧ Tame β H.win.s (fun q => (H.R.liftM q)⁻¹) := by
  suffices k : ∀ x : Hy VisitPt, Ev (x ∈ H.win.s) →
      TameAt .base H.R.liftM x ∧ TameAt .base (fun q => (H.R.liftM q)⁻¹) x from
    ⟨Tame.budget (fun _ h => (k _ h).1), Tame.budget (fun _ h => (k _ h).2)⟩
  intro x hx
  simp only [funext (Room.lift_eq _)]
  apply Corridor.propagate (R := fun q t => H.R.rate (q.1, t))
    (H.win.tame_id _ hx) (.const (.const _)) (H.win.tame_radius _ hx)
  intro t ht
  have hm : Ev ((x.1, t) ∈ H.win.s) := by
    filter_upwards [hx, ht] with i hx ht
    rw [uIcc_of_le (Room.Trip.nonneg hx)] at ht
    exact Room.Trip.down hx ht
  have p := tame_pair (β := .base) (H.win.bounded _ hx)
    (H.win.tame_radius _ hm).val
  exact (p.fst.fst.prodMk p.snd).comp_left (H.rate _ hm)

end Hotel

/-! ## Switching windows

To switch between axis log class and spoke log class, we substitute in
the global log charts. Axis-chart coordinates are
`(s,z)` with `rz z` in an annulus, so that `r = s * rz z`. To
read on spokes from axis, take `rz z = 1` (`face`). To go
back, compose with `entered` giving spoke coordinates; this time
we also shift the log variable by `log (rz z)`. Substitutions
have limited jets up to radius zero (at unit directions); off
positive radius only the log-poly coefficients need jet bounds.
-/

namespace RingBox
open SmoothBranching.Stab.Laser.Polar.Stream.RingBox

def tube (d : ℝ) := Icc 0 d ×ˢ ring d (1 / 2) 2

theorem compact_tube (d : ℝ) : IsCompact (tube d) :=
  isCompact_Icc.prod (compact ..)

variable {d : ℝ}

theorem in_tube : axisDom d ⊆ tube d := by
  rintro ⟨s, z⟩ ⟨hs, ⟨hr, hr'⟩, h⟩
  have hz : 1 / 2 < rz z := (lt_max_iff.mp hr).resolve_right (by norm_num)
  have he : |sh s z 0| + 2 * rz (sh s z) < d := h
  refine ⟨⟨hs, ?_⟩, (dia_time h).le, hz.le, (max_lt_iff.mp hr').1.le⟩
  rw [rz_sh, abs_of_nonneg hs] at he
  linarith only [he, abs_nonneg (sh s z 0), mul_le_mul_of_nonneg_left hz.le hs]

theorem tube_pos {x} (hx : x ∈ tube d) : 0 < rz x.2 :=
  lt_of_lt_of_le (by norm_num) hx.2.2.1

end RingBox

open Branching.Stab.Laser.Polar.Stream.RingBox (tube tube_pos in_tube compact_tube)
open SmoothBranching.Stab.Laser.Polar.Stream.RingBox (rz_sh rz_cd)

def blown (s : Half) (x : ℝ × V 4) : Pnt :=
  (x.2 0, s.sign * (x.1 * rz x.2), s.sign • dir (sp x.2))

section
variable (s : Half) {d : ℝ} {x : ℝ × V 4}

theorem blown_unit (hx : 0 < rz x.2) : rad (blown s x).u = 1 := by
  change rad (_ • dir (sp x.2)) = 1
  rw [rad_smul, rad_dir (rad_pos_iff.mp hx), mul_one, s.abs_sign]

theorem blown_polar (hx : x ∈ axisDom d) {b : ℝ} (hd : d ≤ b) :
    blown s x ∈ Fleet.polar b := by
  have hr := tube_pos (in_tube hx)
  refine ⟨?_, rad_pos_iff.mp (zero_lt_one.trans_eq (blown_unit s hr).symm)⟩
  have he : |x.2 0| + 2 * rz (sh x.1 x.2) < d := hx.2.2
  simpa only [rz_sh, blown, Pnt.t, Pnt.r, abs_mul, s.abs_sign, one_mul, abs_of_pos hr] using he.trans_le hd

theorem blown_cd (hx : x ∈ tube d) : ContDiffAt ℝ ∞ (blown s) x := by
  have hr := tube_pos hx
  have ht := contDiffAt_fst.mul ((rz_cd hr).comp x contDiffAt_snd)
  have h := (cd_signed (m := ∞) s (rad_pos_iff.mp hr)).comp x contDiffAt_snd
  exact h.fst.prodMk (((contDiffAt_const (c := s.sign)).mul ht).prodMk h.snd.snd)

end

namespace Room

variable (R : Room)

/-- Read an axis chart at a point on the ray: (r, radius-normalized point). -/
def face (q : VisitPt) : ℝ × V 4 :=
  (q.2, tx (R.look q).1 (R.side.sign • (R.look q).2))

theorem pull_face {q : VisitPt} (h : q ∈ R.trips) :
    sh (R.face q).1 (R.face q).2 = R.localPt q := by
  simp only [face, look, sh, tx_zero, sp_tx, localPt, Pnt.point]
  have hr : (R.trail q).r = R.side.sign * q.2 := Trip.trail_r h
  have hu : rad (R.trail q).u = 1 := (Trip.look_dome h).2
  rw [hr, dir_eq hu, smul_smul, mul_comm]

theorem face_maps : MapsTo R.face R.trips (axisDom R.d) := by
  intro q h
  refine ⟨Trip.nonneg h, ?_, (R.pull_face h).symm ▸ Trip.dia h⟩
  have hu : rad (R.look q).2 = 1 := (Trip.look_dome h).2
  rw [face, ann, rz, sp_tx, rad_smul, hu, R.side.abs_sign]
  norm_num

def entered (x : ℝ × V 4) : VisitPt :=
  let p := R.cone.launch (blown R.side x)
  ((p.t, p.u), x.1 * rz x.2)

variable {x : ℝ × V 4}

theorem entered_eq (hs : 0 < x.1) : R.entered x = R.boarding (sh x.1 x.2) := by
  have he : signed R.side (sh x.1 x.2) = blown R.side x := by
    rw [signed, sh, tx_zero, sp_tx, rad_smul, abs_of_pos hs, dir_smul hs]
    rfl
  rw [boarding, Cove.origin, he, rz_sh, abs_of_pos hs]
  rfl

theorem sh_punct (hx : x ∈ axisDom R.d) (hs : 0 < x.1) : punct R.d (sh x.1 x.2) :=
  ⟨hx.2.2, by rw [rz_sh]; exact mul_pos (abs_pos.mpr hs.ne') (tube_pos (in_tube hx))⟩

theorem entered_maps (g : R.Valid) : MapsTo R.entered (axisDom R.d) R.trips := by
  intro x hx
  have hr := tube_pos (in_tube hx)
  rcases hx.1.eq_or_lt with hs|hs
  · have hp := blown_polar R.side hx g.top
    have hu := blown_unit R.side hr
    have he : R.cone.launch (blown R.side x) = blown R.side x := by
      rw [g.g.star.launch_face hp, Pnt.normal, dir_eq hu]
      · change R.side.sign * (x.1 * _) = 0
        rw [← hs, zero_mul, mul_zero]
    rw [entered, he, ← hs, zero_mul]
    exact g.trip_zero ⟨dia_time (y := sh x.1 x.2) hx.2.2, hu⟩
  · rw [R.entered_eq hs]
    exact (g.boarding_step (R.sh_punct hx hs)).toTrip

end Room

namespace Hotel
open SmoothBranching.Extensions

variable (H : Hotel) {a : Hy (V 4 → E)}

theorem face : Tame β H.win.s H.R.face := by
  apply Tame.budget
  intro x hx
  exact (H.win.tame_radius _ hx).prodMk
    (tame_map (H.look _ hx) (contDiff_fst.tx ((contDiff_const (c := H.side.sign)).smul contDiff_snd)))

theorem entered : Tame β (axisDom H.d) H.R.entered := by
  apply Tame.budget
  intro x hx
  have ht := hx.mono fun h => in_tube h
  have b : TameAt .base (blown H.side) x :=
    .of_compact (compact_tube H.d) (fun _ => blown_cd H.side) ht
  have m : Ev (blown H.side x ∈ H.p.circle) :=
    hx.mono fun h => ⟨blown_polar _ h H.hd.2.le, blown_unit _ (tube_pos (in_tube h))⟩
  have l := b.comp_left (H.g.launch m)
  have r : TameAt .base (fun x => x.1 * rz x.2) x :=
    .of_compact (compact_tube H.d) (fun _ hx =>
      contDiffAt_fst.mul ((rz_cd (tube_pos hx)).comp _ contDiffAt_snd)) ht
  exact (l.fst.prodMk l.snd.snd).prodMk r

/-- Pull the axis class to a trip. -/
theorem raywise (ha : Axis β H.d a) :
    PolyLog β H.win (fun q => a (H.R.localPt q)) := by
  obtain ⟨A, hA, e⟩ := ha
  refine ⟨_, chart_pull_base hA H.win.tame_id H.face (.of_forall fun h => H.R.face_maps h), ?_⟩
  filter_upwards [e] with i h q hq hr
  rw [← H.R.pull_face hq]
  exact h _ _ (H.R.face_maps hq) hr

/-- Conversely, identify a field on positive radius; this builds its axis chart. -/
theorem to_axis (ha : PolyLog β H.win (fun q => a (H.R.localPt q))) :
    Axis β H.d a := by
  obtain ⟨A, hA, e⟩ := ha
  have hi : Tame β (axisDom H.d) (fun x => x) :=
    .compact (compact_tube _) in_tube (fun _ _ => contDiffAt_id)
  have hs : Tame β (axisDom H.d) (fun x => Real.log (rz x.2)) :=
    .compact (compact_tube _) in_tube (fun _ hx =>
      ((rz_cd (tube_pos hx)).comp _ contDiffAt_snd).log (tube_pos hx).ne')
  refine ⟨_, chart_pull hA hi H.entered hs (H.valid.mono fun g => H.R.entered_maps g), ?_⟩
  filter_upwards [e, H.valid] with i h g s z hz hs
  have hr := tube_pos (in_tube hz)
  have hq : H.R.localPt (H.R.entered (s, z)) = sh s z := by
    rw [H.R.entered_eq hs]
    exact g.right_inv (H.R.sh_punct hz hs)
  rw [← hq, h _ (H.R.entered_maps g hz) (mul_pos hs hr), ← Real.log_mul hs.ne' hr.ne']
  rfl

theorem realize {b : Hy (VisitPt → E)} (hb : PolyLog β H.win b)
    (he : Ev (∀ u r, H.R.Step u r → a (H.R.localPt (u, r)) = b (u, r))) : Axis β H.d a := by
  refine H.to_axis (hb.congr ?_)
  filter_upwards [he] with i h q hq hr using (h q.1 q.2 ⟨hq, hr⟩).symm

end Hotel

/-! ## Interior regularity -/

structure Interior (β : Budget) (d : ℝ) (a : Hy (V 4 → E)) : Prop where
  smooth : Ev (∀ z, punct d z → ContDiffAt ℝ ∞ a z)
  tame {s : Set (V 4)} (hs : IsCompact s) (hp : ∀ z ∈ s, 0 < rz z) :
    Tame β (s ∩ {z | punct d z}) a

theorem punct_open (d : ℝ) : IsOpen {z | punct d z} :=
  (open_dia d).inter
    (isOpen_lt continuous_const RingBox.rz_ct)

namespace Interior

variable {d : ℝ} {a : Hy (V 4 → E)}

theorem of_axis (ha : Axis β d a) : Interior β d a := by
  let q (z : V 4) := (rz z, FarEnd.unit z)
  let p (z : V 4) := (q z, Real.log (rz z))
  have he (z : V 4) : sh (q z).1 (q z).2 = z := by
    simpa only [FarEnd.pt, FarEnd.coords, inv_inv] using FarEnd.right_inv z
  have hp {z} (hz : punct d z) : q z ∈ axisDom d := by
    refine ⟨hz.2.le, ?_, by rw [he]; exact hz.1⟩
    simp only [ann, q, FarEnd.rz_unit hz.2]; norm_num
  have hc {z} (hz : 0 < rz z) : ContDiffAt ℝ ∞ p z :=
    let h := RingBox.rz_cd hz
    (h.prodMk (FarEnd.unit_cd hz)).prodMk (h.log hz.ne')
  obtain ⟨A, hA, e⟩ := ha
  have he' : Ev (∀ z, punct d z → a =ᶠ[𝓝 z] fun x => A (p x)) := by
    filter_upwards [e] with i h z hz
    filter_upwards [(punct_open d).mem_nhds hz] with y hy
    exact (congrArg a (he y)).symm.trans (h _ _ (hp hy) hy.2)
  constructor
  · filter_upwards [he', hA.smooth] with i h hA z hz
    exact ((hA _ (hp hz) _).comp (f := p) z (hc hz.2)).congr_of_eventuallyEq (h _ hz)
  · intro s hs h z hz
    have ht : TameAt β p z := .of_compact hs (fun z hz => hc (h _ hz)) (hz.mono And.left)
    refine (ht.comp_left (hA.tame β le_rfl (q z)
      (hz.mono fun hz => hp hz.2) _ ht.snd.val)).congr ?_
    filter_upwards [he', hz] with i he hz using he _ hz.2

theorem unscale (ha : Axis β d (fun z => rz z • a z)) : Interior β d a := by
  have ha := of_axis ha
  have he : Ev (∀ z, punct d z → a =ᶠ[𝓝 z] fun u => (rz u)⁻¹ • rz u • a u) :=
    .of_forall fun z hz => ((punct_open d).eventually_mem hz).mono
      fun _ hu => (inv_smul_smul₀ hu.2.ne' _).symm
  have hc {z} (hz : 0 < rz z) : ContDiffAt ℝ ∞ (fun z => (rz z)⁻¹) z :=
    (RingBox.rz_cd hz).inv hz.ne'
  constructor
  · filter_upwards [he, ha.smooth] with i he ha z hz
    exact ((hc hz.2).smul (ha _ hz)).congr_of_eventuallyEq (he _ hz)
  · intro s hs h z hz
    have hi : Tame β (s ∩ {z | punct d z}) (fun z => (rz z)⁻¹) :=
      .compact hs inter_subset_left (fun z hz => hc (h _ hz))
    refine ((hi.smul (ha.tame hs h)) z hz).congr ?_
    filter_upwards [he, hz] with i he hz using he _ hz.2

theorem tame_param {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ha : Interior β d a)
    {s : Set X} (hs : IsCompact s) {p : X → V 4}
    (hp : ∀ x ∈ s, punct d (p x) ∧ ContDiffAt ℝ ∞ p x) :
    Tame β s (fun x => a (p x)) := by
  have hc := hs.image_of_continuousOn
    (fun x hx => (hp x hx).2.continuousAt.continuousWithinAt)
  have h : Tame β (p '' s ∩ {z | punct d z}) a :=
    ha.tame hc (by rintro _ ⟨x, hx, rfl⟩; exact (hp x hx).1.2)
  intro x hx
  have ht : TameAt β p x := .of_compact hs (fun x hx => (hp x hx).2) hx
  exact ht.comp_left (h _ (hx.mono fun hx => ⟨⟨_, hx, rfl⟩, (hp _ hx).1⟩))

end Interior

namespace Dock

open Jetty
variable (B : Dock) {T : ℝ} {a : Hy (V 4 → E)}

/-- A thick subcollar in a room. -/
def thickLocal (T : ℝ) :=
  diaClosed T ∩ {z | B.h.L / 2 ≤ rz z}

def thick (T : ℝ) : Hy (Set (V 4)) :=
  B.R.chart '' (B.thickLocal T ∩ dia B.d)

lemma thick_compact (T : ℝ) : IsCompact (B.thickLocal T) :=
  (compact_diaClosed T).inter_right (isClosed_le continuous_const RingBox.rz_ct)

lemma thick_pos {z : V 4} (hz : z ∈ B.thickLocal T) : 0 < rz z :=
  (half_pos B.g.L_pos).trans_le hz.2

lemma compact_thick (h : T < B.d) : Ev (IsCompact (B.thick T)) := by
  have ht : IsCompact (B.thickLocal T ∩ dia B.d) := by
    rw [thickLocal, inter_eq_left.mpr (inter_subset_left.trans (diaClosed_inside h))]
    exact B.thick_compact T
  filter_upwards [B.H.valid] with i g
  exact ht.image_of_continuousOn fun _ hz =>
    (g.g.chart_cd (dia_mono g.top hz.2)).continuousAt.continuousWithinAt

lemma thick_prop (T : ℝ) :
    Ev (∀ x ∈ B.thick T, x ∈ B.p.c.diamond B.d ∧
      B.p.c.toChart x ∈ B.thickLocal T ∩ {z | punct B.d z}) := by
  filter_upwards [B.H.valid] with i g
  rintro _ ⟨z, hz, rfl⟩
  have e : B.p.c.toChart _ = z := g.g.left_inv (dia_mono g.top hz.2)
  exact ⟨⟨_, hz.2, rfl⟩, e.symm ▸ ⟨hz.1, hz.2, B.thick_pos hz.1⟩⟩

lemma thick_tame (T : ℝ) (ha : Interior β B.d a) :
    Tame β (B.thick T) (B.R.eu a) := by
  intro x hx
  have h := ((B.thick_prop T).and hx)
  have m : Ev (x ∈ B.p.c.diamond (15 * B.p.L)) :=
    h.mono fun h => B.p.c.diamond_mono B.hd.2.le (h.1 x h.2).1
  exact ((B.g.pier.toChart m).mono_budget β.base_le).comp_left
    (ha.tame (B.thick_compact T) (fun _ => B.thick_pos) _ (h.mono fun h => (h.1 x h.2).2))

lemma thick_of_on (h : T ≤ B.d) :
    Ev (∀ x ∈ B.q.overlap T, ∀ l, B.q.On B.side l x → x ∈ B.thick T) := by
  filter_upwards [B.g.core, B.g.range B.hd, B.g.pier.eqL] with i g d e x hx l ha
  have m : T ≤ B.q.c.maxT := h.trans d.top.le
  have z := g.toChart_mem m hx.1
  have r := g.overlap_radius m hx ha
  have el : B.q.c.L = B.h.L := e
  exact ⟨_, ⟨⟨dia_subset_diaClosed _ z, by rw [← el]; exact r.le⟩, dia_mono h z⟩, g.right_inv ha.mem⟩

lemma lane_fenced (ha : Interior β B.d a) (h : T < B.d) :
    Fenced β (B.q.overlap T ∩ B.q.lane B.side 12) (B.R.eu a) := by
  apply (Fenced.compact (B.thick_tame _ ha) (B.compact_thick h)).mono
  filter_upwards [B.thick_of_on h.le] with i h
  rintro x ⟨hx, l, ha, _⟩
  exact h x hx l ha

lemma section_tame (ha : Interior β B.d a) :
    Tame β B.q.labels (fun l => B.R.eu a (B.q.seam B.side l)) := by
  intro l hl
  apply ((B.seam_tame hl).mono_budget β.base_le).comp_left
  apply B.thick_tame B.d ha
  filter_upwards [B.gates hl, B.thick_of_on le_rfl] with i g h
  exact h _ g.overlap l g.onSeam

end Dock

/-! ## Phase primitives -/

def Room.follow (R : Room) (a : PhaseFn) (z : V 4) :=
  PolyLog.potential (fun q => -R.delay q * a (R.localPt q)) (R.boarding z)

namespace Hotel

variable (H : Hotel) {ψ a : Hy PhaseFn}

abbrev Based (β : Budget) (ψ : Hy PhaseFn) :=
  Axis β H.d (fun z => ψ z / rz z)

theorem based_axis (hψ : H.Based β ψ) : Axis β H.d ψ := by
  refine H.realize ((H.raywise hψ).smul_tame H.win.tame_radius) ?_
  apply Ev.of_forall
  intro i u r h
  dsimp only
  rw [smul_eq_mul, h.rz_eq, mul_div_cancel₀ _ h.pos.ne']

theorem starts (hψ : H.Based β ψ) : Ev (H.R.Starts ψ) := by
  filter_upwards [(Interior.of_axis (H.based_axis hψ)).smooth, H.valid, (H.raywise hψ).limit] with i hc g ht
  refine ⟨fun z hz => (hc _ hz).differentiableAt (by simp), ?_⟩
  intro u hu
  have h := g.trip_zero hu
  refine (ht u h).congr' ?_
  filter_upwards [self_mem_nhdsWithin, h.near.filter_mono nhdsWithin_le_nhds] with r
    (hr : 0 < r) h
  rw [smul_eq_mul, (h hr.le).rz_eq, mul_div_cancel₀ _ hr.ne']

theorem solve (ha : Axis β H.d a) :
    let ψ : Hy PhaseFn := H.R.follow a; H.Based β ψ ∧
      Ev (∀ z, punct H.d z → H.R.f.phaseOp H.R.side ψ z = a z) ∧
      (H.side = .out → Ev (∀ P, Past P → darkPhase H.d P a → darkPhase H.d P ψ)) := by
  intro ψ
  obtain ⟨hq, dq⟩ := ((H.raywise ha).smul_tame H.delay.budget.neg).potential_regular
  have hb : H.Based β ψ := by
    refine H.realize hq ?_
    apply Ev.of_forall
    intro i u r h
    dsimp only [ψ, Room.follow]
    rw [h.left_inv, h.rz_eq, div_eq_inv_mul]
    rfl
  have hs := H.starts hb
  have he : Ev (∀ z, punct H.d z → H.R.f.phaseOp H.R.side ψ z = a z) := by
    filter_upwards [hs, dq, H.valid] with i hs dq g z hz
    obtain ⟨u, r, h, rfl⟩ := g.exists_step hz
    rw [h.phase_iff (hs.diff _ hz)]
    refine (dq u r h.toTrip h.pos).1.congr_of_eventuallyEq ?_
    filter_upwards [h.near_step] with t ht
    simp only [ψ, Room.follow]
    rw [ht.left_inv]
    rfl
  refine ⟨hb, he, fun ho => ?_⟩
  filter_upwards [hs, he, H.valid] with i hs he g P hP hp
  refine hs.out_dark hP (fun z hz h => ?_) g ho
  rw [he z hz, hp z hz h]

/-! ## Difference from the face -/

variable {v : Hy (V 4 → E)}

/-- A field tame to radius zero. -/
def Through (β : Budget) (v : Hy (V 4 → E)) :=
  ∃ b : Hy (VisitPt → E), Tame β H.R.trips b ∧
    Ev (∀ u r, H.R.Step u r → v (H.R.localPt (u, r)) = b (u, r))

theorem Through.axis {H : Hotel} (h : H.Through β v) : Axis β H.d v :=
  let ⟨_, hb, he⟩ := h
  H.realize (.of_tame hb) he

theorem divide [CompleteSpace E] {b : Hy (VisitPt → E)} (hb : Tame β H.R.trips b)
    (he : Ev (∀ u r, H.R.Step u r →
      r • v (H.R.localPt (u, r)) = b (u, r) ∧ b (u, 0) = 0)) :
    H.Through β v := by
  obtain ⟨p, hp, e⟩ := Tame.split (w := H.win) hb
  refine ⟨_, hp, ?_⟩
  filter_upwards [he, e] with i h e u r hr
  apply smul_right_injective _ hr.pos.ne'
  simpa only [(h _ _ hr).1, (h _ _ hr).2, sub_zero] using e (u, r) hr.toTrip

theorem Through.bound {H : Hotel} (h : H.Through β v) {z : Hy (V 4)}
    (hz : Ev (punct H.d z)) : ‖v z‖ ≲[β] 1 := by
  obtain ⟨b, hb, e⟩ := h
  have ht := hb (H.R.boarding z) ((H.valid.and hz).mono fun h => (h.1.boarding_step h.2).toTrip)
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) ht.val
  filter_upwards [e, hz, H.valid] with i e hz g
  have he := e _ _ (g.boarding_step hz)
  rw [Prod.eta, g.right_inv hz] at he
  exact (congrArg norm he).le

theorem dome_tame {y : Hy (SkyPt → E)} (hy : DomeTame β H.d y) :
    Tame β H.R.trips (fun q => y q.1) :=
  fun q hq => (H.win.tame_id q hq).fst.comp_left (hy _ (hq.mono fun h => Room.Trip.dome h))

theorem look_tame {y : Hy (SkyPt → E)} (hy : DomeTame β H.d y) :
    Tame β H.R.trips (fun q => y (H.R.look q)) :=
  fun q hq => (H.look.budget q hq).comp_left (hy _ (hq.mono fun h => Room.Trip.look_dome h))

variable {y : Hy (SkyPt → ℝ)}

theorem origin_axis (hy : DomeTame β H.d y) :
    Axis β H.d (fun z => y (H.R.f.origin H.R.side z)) :=
  H.realize (.of_tame (H.dome_tame hy))
    (.of_forall fun _ _ h => congrArg y h.origin_eq)

theorem sight_axis (hy : DomeTame β H.d y) :
    Axis β H.d (fun z => y (sight H.R.side z)) :=
  H.realize (.of_tame (H.look_tame hy))
    (.of_forall fun _ _ h => congrArg y h.sight_eq)

theorem shift_axis (hy : DomeTame β H.d y) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (h0 : χ 0 = 1) :
    Axis β H.d (fun z => (y (H.R.f.origin H.R.side z) - χ (rz z) * y (sight H.R.side z)) / rz z) := by
  have ht : Tame β H.R.trips (fun q => χ q.2) :=
    Tame.budget fun _ h => tame_map (H.win.tame_radius _ h) hχ
  refine (H.divide ((H.dome_tame hy).sub (ht.smul (H.look_tame hy))) ?_).axis
  apply Ev.of_forall
  intro i u r h
  simp only [ h.origin_eq, h.rz_eq, h.sight_eq, smul_eq_mul, mul_div_cancel₀ _ h.pos.ne',
    h0, h.look_zero h.dome, one_mul, sub_self, and_self]

theorem shift_eq (hy : DomeTame β H.d y) :
    Ev (∀ z, punct H.d z → H.R.f.phaseOp H.R.side (fun z => y (H.R.f.origin H.R.side z)) z = 0) := by
  filter_upwards [(Interior.of_axis (H.origin_axis hy)).smooth, H.valid] with i h g z hz
  obtain ⟨u, r, hr, rfl⟩ := g.exists_step hz
  rw [hr.phase_iff ((h _ hz).differentiableAt (by simp)), mul_zero]
  exact (hasDerivAt_const r (y u)).congr_of_eventuallyEq
    (hr.near_step.mono fun _ ht => congrArg y ht.origin_eq)

theorem shift_dark (hs : H.side = .out) :
    Ev (∀ P, Past P → (∀ u, Dome H.d u → P u.1 → y u = 0) →
      darkPhase H.d P (fun z => y (H.R.f.origin H.R.side z))) := by
  filter_upwards [H.valid] with i g P hp hy z hz h
  obtain ⟨u, r, hr, rfl⟩ := g.exists_step hz
  exact (congrArg y hr.origin_eq).trans (hy u hr.dome (hp _ _ (hr.launch_out hs) h))

end Hotel

/-! ## Marking labels on a dome -/

namespace Mark

variable (q : Inlet)

def mask (u : SkyPt) :=
  Real.smoothTransition (21 - 2 * q.size (skyLabel u)) *
    Real.smoothTransition (2 * u.2 2)

def extend (v : Label → E) (u : SkyPt) : E :=
  mask q u • v (skyLabel u)

variable {q} {u : SkyPt} {d : ℝ}

theorem label {l : Label} (g : q.Core) (v : Label → E)
    (hl : q.size l < 10) :
    extend q v (domePoint l) = v l := by
  have hr := pow_lt_pow_left₀ (g.narrow (l := l) (hl.trans (by norm_num)))
    (rad_nonneg _) (by decide : 2 ≠ 0)
  have he : 1 / 2 < (domePoint l).2 2 := by
    change 1 / 2 < √(1 - rad l.2 ^ 2)
    apply (Real.lt_sqrt (by norm_num)).mpr
    rarith [hr]
  rw [extend, mask, Chart.skyLabel_domePoint,
    Real.smoothTransition.one_of_one_le (by rarith [hl]),
    Real.smoothTransition.one_of_one_le (by rarith [he]), mul_one, one_smul]

theorem off (v : Label → E) (hu : 21 / 2 ≤ q.size (skyLabel u)) :
    extend q v u = 0 := by
  rw [extend, mask, Real.smoothTransition.zero_of_nonpos (by rarith [hu]),
    zero_mul, zero_smul]

theorem mem {v : Label → E} (hu : rad u.2 = 1) (hne : extend q v u ≠ 0) :
    q.size (skyLabel u) < 21 / 2 ∧ domePoint (skyLabel u) = u ∧ v (skyLabel u) ≠ 0 := by
  refine ⟨lt_of_not_ge fun h => hne (off v h), Chart.domePoint_skyLabel hu ?_, fun h =>
    hne (by rw [extend, h, smul_zero])⟩
  by_contra! h
  apply hne
  rw [extend, mask, Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h.le), mul_zero, zero_smul]

variable {h : Harbor} (G : h.Core) {v : Hy (Label → E)}
include G

theorem size (w : 1 ≲[β] h.q.spread) {u : Hy SkyPt} (hu : TameAt .base skyLabel u) :
    TameAt β (fun u => h.q.size (skyLabel u)) u := by
  have a := (tame_map hu (.pow contDiff_fst 2)).mono_budget β.base_le
  have b := (tame_map hu (contDiff_sq_rad.comp contDiff_snd)).mono_budget β.base_le
  let T : Hy ℝ := (h.q.tw ^ 2)⁻¹
  let S : Hy ℝ := (h.q.spread ^ 2)⁻¹
  have t : ‖T‖ ≲[β] 1 := by unfold T; ugrow [G.tw_order]
  have s : ‖S‖ ≲[β] 1 := by unfold S; ugrow [w]
  have e := (a.mul (.const t)).add (b.mul (.const s))
  simp only [Inlet.size, div_pow]
  simp only [div_eq_mul_inv]
  simpa only [mul_one] using! e

theorem tame (w : 1 ≲[β] h.q.spread) (hv : Tame β {l | h.q.size l < 11} v) :
    DomeTame β d (extend h.q v) := by
  intro u hu
  have hc := Room.isCompact_cap d
  have hu' : Ev (u ∈ Room.cap d) := hu.mono fun hu => ⟨hu.1.le, hu.2⟩
  by_cases hl : Ev (h.q.size (skyLabel u) < 11)
  · have hs : TameAt .base skyLabel u :=
      .of_compact hc (fun _ _ => Chart.skyLabel_cd.contDiffAt) hu'
    let k (r : ℝ) := Real.smoothTransition (21 - 2 * r)
    have cd : ContDiff ℝ ∞ k := Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))
    have a : TameAt β k (h.q.size (skyLabel u)) := by
      refine .of_compact (isCompact_Icc (a := 0) (b := 11)) (fun _ _ => cd.contDiffAt)
        (hl.mono fun h => ⟨?_, h.le⟩)
      unfold Inlet.size; positivity
    have b : TameAt β (fun u : SkyPt => Real.smoothTransition (2 * u.2 2)) u :=
      .of_compact hc (fun _ _ => (Real.smoothTransition.contDiff.comp (contDiff_const.mul
        ((contDiff_apply ℝ ℝ 2).comp contDiff_snd))).contDiffAt) hu'
    simpa only [mul_one] using! (((size G w hs).comp_left a).mul b).smul
      ((hs.mono_budget β.base_le).comp_left (hv _ hl))
  · refine JAt.zero.congr ?_
    filter_upwards [ev_not.mpr hl] with i hn
    have hc := (h.q.cd_size.comp Chart.skyLabel_cd).continuous
    have he : 21 / 2 < h.q.size (skyLabel u) :=
      lt_of_lt_of_le (by norm_num) (not_lt.mp hn)
    filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds he)] with y hy
    exact off _ hy.le

/-- Tame label data supported at infinitesimal labels. -/
structure Ink (h : Harbor) (β : Budget) (v : Hy (Label → E)) : Prop where
  tame : Tame β h.q.labels v
  support (l : Hy Label) : Ev (l ∈ h.q.labels ∧ v l ≠ 0) → Near (𝓝 0) (h.q.size l)

theorem Ink.ext_tame (hv : Ink h β v) (w : 1 ≲[β] h.q.spread) :
    DomeTame β d (extend h.q v) :=
  Mark.tame G w (fun l hl => hv.tame l
    (hl.mono fun h => lt_trans h (by norm_num : (11 : ℝ) < 16)))

theorem Ink.spot (hv : Ink h β v) {u : Hy SkyPt} (hu : Ev (rad u.2 = 1))
    (hne : Ev (extend h.q v u ≠ 0)) : h.pier.Spotted u := by
  refine (G.spotted_iff hu).mpr ⟨skyLabel u, hv.support _ ?_, ?_⟩
  · filter_upwards [hu, hne] with i hu hn
    obtain ⟨hl, _, h⟩ := mem hu hn
    exact ⟨hl.trans (by norm_num), h⟩
  · filter_upwards [hu, hne] with i hu hn using (mem hu hn).2.1.symm

theorem Ink.all_labels (hv : Ink h β v) :
    Ev (∀ l ∈ h.q.labels, extend h.q v (domePoint l) = v l) := by
  refine ev_forall.mpr fun l => ev_imp.mpr fun hl => ?_
  by_cases hz : Ev (v l = 0)
  · exact hz.mono fun h => by rw [extend, Chart.skyLabel_domePoint, h, smul_zero]
  have hn := hv.support l (hl.and (ev_not.mpr hz))
  filter_upwards [hn.mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 10)), G.core] with i hs g
  exact label g v hs

end Mark

/-! ## Short reading -/

namespace Jetty

open MeasureTheory

theorem read {q : Inlet} (G : q.Core) {d} (hd : q.c.Range d) {ψ : PhaseFn} {w : MeanFn}
    (cd : ∀ z, punct d z → ContDiffAt ℝ ∞ ψ z)
    (h : (room q .back d).Starts ψ)
    (he : ∀ z, punct d z →
      q.c.phaseOp .back ψ z = -q.c.h (q.c.φ .back) w (q.c.chart z))
    {l} (hl : l ∈ q.labels) (hf : q.Edible w l) :
    q.c.phaseE ψ (q.seam .back l) = -q.readShort w l := by
  let a := q.stamp .back
  let b := q.c.clock l.1
  let f t := q.rhs w (q.point l t)
  let g t := q.c.phaseE ψ (q.point l t)
  let R := room q .back d
  let u := domePoint l
  let τ := R.stamp u
  change IntervalIntegrable f volume a b at hf
  change g a = -(∫ t in a..b, f t)
  have j := gate_ok G .back hd hl
  have lt {x} (hx : q.On .back l x) : x 0 < b := by
    simpa [Half.sign, b] using side G hx
  have hab : a < b := j.stamp.symm.trans_lt (lt j.onSeam)
  have deriv (t : ℝ) (ht : t ∈ Ico a b) : HasDerivAt g (f t) t := by
    obtain ⟨on, e, x⟩ := segment G j.onSeam hd.top.le j.overlap.1
      (by rw [j.stamp, uIcc_comm]; exact Icc_subset_uIcc ⟨ht.1, ht.2.le⟩) ht.2.ne
    have p := G.punct on hd.top.le x
    have z := phase_deriv G on e (f := q.c.phaseE ψ)
      ((cd _ p).comp _ (G.toChart_cd on.mem))
    have equation := he _ p
    rw [Cove.phaseOp, G.right_inv on.mem] at equation
    rw [equation, neg_mul_neg, mul_comm, ← div_eq_mul_inv] at z
    exact z
  have hz : R.Trip u 0 := j.step.trip_zero j.step.dome
  have lim : Tendsto τ (𝓝[>] 0) (𝓝 b) :=
    (show τ 0 = b from hz.stamp_zero hz.dome) ▸ hz.stamp_cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have e : ∀ᶠ r in 𝓝[>] 0, R.Step u r ∧ τ r ∈ Ico a b := by
    filter_upwards [lim.eventually (eventually_gt_nhds hab), Ioc_mem_nhdsGT j.step.pos]
      with r hr m
    have k := j.step.down_step m
    exact ⟨k, hr.le, lt (onStep G hl k)⟩
  have m : Tendsto τ (𝓝[>] 0) (𝓝[uIcc a b] b) := tendsto_nhdsWithin_iff.mpr
    ⟨lim, e.mono fun _ h => Icc_subset_uIcc ⟨h.2.1, h.2.2.le⟩⟩
  have cont := intervalIntegral.continuousOn_primitive_interval
    ((intervalIntegrable_iff' (by finiteness)).mp hf) b right_mem_uIcc
  rw [eq_neg_iff_add_eq_zero]
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.add (cont.tendsto.comp m))
    (h.zero u hz.dome) ?_
  filter_upwards [e] with r h
  have n : uIcc a (τ r) ⊆ Ico a b := by
    rw [uIcc_of_le h.2.1]
    exact fun _ ht => ⟨ht.1, ht.2.trans_lt h.2.2⟩
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => deriv t (n ht))
    (hf.mono_set (n.trans (Ico_subset_Icc_self.trans Icc_subset_uIcc)))
  rw [Function.comp_apply, i, add_sub_cancel]
  have p : q.point l (τ r) = _ := point G (onStep G hl h.1)
  dsimp only [g]
  rw [p]
  exact h.1.eu_eq ψ

end Jetty

/-! ## Passage contract -/

theorem passages : Passages where
  solve := by
    unfold Cove.follow
    refine Classical.epsilon_spec (p := Follows) ?_
    refine ⟨fun c s d => (Room.mk c s d).follow, ?_⟩
    intro p β d s g hd f hf
    exact (Hotel.mk p s d g hd).solve hf
  marking := by
    unfold Inlet.mark
    refine Classical.epsilon_spec (p := Marks) ?_
    refine ⟨Mark.extend, ?_⟩
    intro h β d G _ v hv w
    exact ⟨Mark.tame G w hv,
      G.core.mono fun g _ hl => Mark.label g _ hl⟩
  far_primitive := by
    unfold farPrim
    refine Classical.epsilon_spec (p := Primitives) ?_
    refine ⟨fun _ => FarEnd.potential, ?_⟩
    intro β d _ f hf
    exact FarEnd.primitive hf
  shift := by
    intro p β d s g hd y hy
    let H : Hotel := ⟨p, s, d, g, hd⟩
    exact ⟨H.origin_axis hy, H.shift_eq hy, H.sight_axis hy, H.shift_dark, H.shift_axis hy⟩
  phase_edge := by
    intro h β d s G hd T _ hlt ψ a
    exact (Dock.mk h s d G hd).lane_fenced (Interior.of_axis a) hlt
  section_tame := by
    intro h β d s G hd ψ a
    exact (Dock.mk h s d G hd).section_tame (Interior.of_axis a)
  read_short := by
    intro h β d G hd ψ a
    let B : Dock := ⟨h, .back, d, G, hd⟩
    have sm := (Interior.of_axis (B.H.based_axis a)).smooth
    filter_upwards [G.core, G.range hd, sm, B.H.starts a]
      with i g hd sm s w e l hl hf
    exact Jetty.read g hd sm s e hl hf

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Polar.Stream.passages

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Polar.Stream.tramLite
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Polar.Stream.tram

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Stream
