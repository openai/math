module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.StartBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.GasAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.Chart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Door.Pattern
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Cylinder disks for the anchor

Cut through the stage, using the two Door disks in X coordinates.
Chamber calculations locate the disks within the accessible portions
of charts I (past) and E (future). Via the panels we transfer the stage
gas and metric description to the recharted cylinder. The common plateau
of the disks at X time zero reads the overlap mark (`Stage.mid`) in both
charts, as needed to continue the cut along the adiabatic passage.

Here we obtain `Disks.Valid` and conclude the cut construction in
`StartAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix DecArith RealArith

open Bichar DeckStat Filter Set Cyl
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise
open Real (exp log)

sb_fix_matrix

@[expose] public section

/-! ## Disk location -/

lemma rad_ray {t : ℝ} {θ : V 3} (ht : 0 < t) (hθ : rad θ = 1) : rad (t • θ) = t := by
  rw [rad_smul, abs_of_pos ht, hθ, mul_one]

lemma ray_ne {t : ℝ} {θ : V 3} (ht : 0 < t) (hθ : rad θ = 1) : t • θ ≠ 0 :=
  rad_pos_iff.mp (by rwa [rad_ray ht hθ])

lemma ofI_polar {t : ℝ} {θ : V 3} (ht : 0 < t) (hθ : rad θ = 1) (τ : ℝ) :
    ofI (tx τ (t • θ)) = tx (exp (-τ) * qI (100*log (8*t))) ((exp (-τ)*t) • θ) := by
  rw [ofI_tx _ (ray_ne ht hθ), rI, rad_ray ht hθ, ← tx_smul, smul_smul]

open Attach.Door (Pattern)

structure Disk where
  B : ℝ
  i : Side

namespace Disk
open SmoothBranching.Extensions

variable (d : Disk)

def pat : Pattern := ⟨d.B,0,1⟩

def time (t : ℝ) := d.i.sign * Real.smoothTransition (2 - t/d.B)

def point (t : ℝ) (θ : V 3) := tx (d.time t) (t • θ)

def ref (t : ℝ) := toI (d.point t (1 : SO).ang)

def tau (t : ℝ) := d.ref t 0

def r (t : ℝ) := rad (sp (d.ref t))

def clock (t : ℝ) := 100 * log (8 * d.r t)

variable {t : ℝ} {θ : V 3}

lemma chart (ht : 0 < t) (hθ : rad θ = 1) :
    d.i.chart d.pat (tx 0 (t • θ)) = d.point t θ := by
  rw [point,time]
  cases d.i <;>
    simp [Side.chart, Pattern.plusChart, Pattern.minusChart, Pattern.plus, Pattern.minus,
      pat, Attach.Door.bump, rad_ray ht hθ, Side.sign]

lemma dom (ht : 0 < t) (hθ : rad θ = 1) : d.point t θ ∈ domI :=
  .inl (by rw [point, sp_tx]; exact ray_ne ht hθ)

lemma ofI_ref (ht : 0 < t) : ofI (d.ref t) = d.point t (1 : SO).ang :=
  ofI_toI (d.dom ht (SO.rad_ang _))

lemma space_eq (ht : 0 < t) : exp (-d.tau t) * d.r t = t := by
  have h := congrArg (fun z => rad (sp z)) (d.ofI_ref ht)
  simpa only [sp_ofI, point, sp_tx, rad_ray ht (SO.rad_ang _), rad_smul,
    abs_of_pos (Real.exp_pos _)] using! h

lemma r_pos (ht : 0 < t) : 0 < d.r t :=
  (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp ((d.space_eq ht).symm ▸ ht)

lemma time_eq (ht : 0 < t) : exp (-d.tau t) * qI (d.clock t) = d.time t := by
  have h := d.ofI_ref ht
  rw [← tx_sp (d.ref t), ofI_tx _ (rad_pos_iff.mp (d.r_pos ht))] at h
  simpa [point] using! congrFun h 0

lemma ofI_point (ht : 0 < t) (hθ : rad θ = 1) :
    ofI (tx (d.tau t) (d.r t • θ)) = d.point t θ := by
  rw [ofI_polar (d.r_pos ht) hθ, ← clock, d.space_eq ht, d.time_eq ht, point]

lemma cd_ref (ht : 0 < t) : ContDiffAt ℝ ∞ d.ref t := by
  refine (contDiffAt_toI (d.dom ht (SO.rad_ang _))).comp t
    (ContDiffAt.tx ?_ (contDiffAt_id.smul contDiffAt_const))
  exact contDiffAt_const.mul (Real.smoothTransition.contDiff.contDiffAt.comp t
    (contDiffAt_const.sub (contDiffAt_id.div_const _)))

lemma cd_tau (ht : 0 < t) : ContDiffAt ℝ ∞ d.tau t :=
  (contDiffAt_pi.mp (d.cd_ref ht)) 0

lemma cd_r (ht : 0 < t) : ContDiffAt ℝ ∞ d.r t :=
  (contDiffAt_rad (rad_pos_iff.mp (d.r_pos ht))).comp t (d.cd_ref ht).sp

lemma cd_clock (ht : 0 < t) : ContDiffAt ℝ ∞ d.clock t :=
  contDiffAt_const.mul ((contDiffAt_const.mul (d.cd_r ht)).log
    (mul_ne_zero (by norm_num) (d.r_pos ht).ne'))

lemma r_le (ht : 0 < t) (h : d.time t ≤ 0) : d.r t ≤ 0.125 := by
  by_contra! h'
  have c : 0 < d.clock t := mul_pos (by norm_num) (Real.log_pos (by darith [h']))
  have q : 0 < qI (d.clock t) := by
    have b := blend_zero.symm.trans_le (monotone_blend c.le)
    have e := (Real.one_lt_exp_iff.mpr c)
    rw [qI]
    rarith [b,e,b * e.le]
  rw [← d.time_eq ht] at h
  exact h.not_gt (mul_pos (Real.exp_pos _) q)

lemma le_r (ht : 0 < t) (h : 0 ≤ d.time t) : 0.125 ≤ d.r t := by
  by_contra! h'
  have c : d.clock t < 0 := mul_neg_of_pos_of_neg (by norm_num)
    (Real.log_neg (mul_pos (by norm_num) (d.r_pos ht)) (by darith [h']))
  have q : qI (d.clock t) < 0 := by
    have b := (monotone_blend c.le).trans_eq blend_zero
    have e := Real.exp_lt_one_iff.mpr c
    rw [qI]
    rarith [b, e, b * (Real.exp_pos (d.clock t)).le]
  rw [← d.time_eq ht] at h
  exact h.not_gt (mul_neg_of_pos_of_neg (Real.exp_pos _) q)

lemma past (hi : d.i = .past) (ht : 0 < t) : d.r t ≤ 0.125 := by
  apply d.r_le ht
  rw [time,hi,Side.sign,neg_one_mul]
  exact neg_nonpos.mpr (Real.smoothTransition.nonneg _)

lemma future (hi : d.i = .future) (ht : 0 < t) : 0.125 ≤ d.r t := by
  apply d.le_r ht
  rw [time,hi,Side.sign,one_mul]
  exact Real.smoothTransition.nonneg _

lemma rear (hi : d.i = .future) {b} (hb : 0.16 ≤ b) (ht : diskSize b ≤ t) :
    d.r t ≤ b := by
  have hp := diskSize_pos (lt_of_lt_of_le (by norm_num) hb)
  have tpos := hp.trans_le ht
  have ti : d.time t ≤ 1 := by
    rw [time,hi,Side.sign,one_mul]; exact Real.smoothTransition.le_one _
  have hn := ray_ne tpos (SO.rad_ang 1)
  rw [r, ← lat_ofI_le (radiusAt_half.le.trans ((by norm_num : (0.126:ℝ) ≤ 0.16).trans hb)),
    d.ofI_ref tpos, point]
  refine ((lat_strictMono _ hn).monotone ti).trans ?_
  rw [lat,tx_zero, rad_tx, rad_ray tpos (SO.rad_ang _), cut, one_pow,
    mul_comm b, ← diskSize]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (by gcongr))

lemma ofE_point (hi : d.i = .future) (ht : 0 < t) (hθ : rad θ = 1) :
    ofE (tx (d.clock t - d.tau t) (d.r t • θ)) = d.point t θ := by
  rw [ofE, World.switch_tx, radClock_eq, rI, rad_ray (d.r_pos ht) hθ,
    ← clock, sub_sub_cancel, d.ofI_point ht hθ]
  rw [rad_ray (d.r_pos ht) hθ]
  exact le_trans (by norm_num) (d.future hi ht)

lemma past_fixed (R : Rechart) (hi : d.i = .past) (ht : 0 < t) (hθ : rad θ = 1) :
    R.map (d.point t θ) = d.point t θ := by
  apply R.map_left
  rw [← d.ofI_point ht hθ, lat_ofI_le (radiusAt_half.le.trans (by norm_num)), sp_tx,
    rad_ray (d.r_pos ht) hθ]
  exact (d.past hi ht).trans (by norm_num)

lemma plateau (h : 0 < d.B) (ht : 2*d.B < t) :
    d.tau t = -log 8 - log t ∧ d.r t = 0.125 ∧ d.clock t = 0 := by
  have tp := (mul_pos zero_lt_two h).trans ht
  have q : d.time t = 0 := by
    rw [time, Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((le_div_iff₀ h).mpr ht.le)), mul_zero]
  have r := le_antisymm (d.r_le tp q.le) (d.le_r tp q.ge)
  refine ⟨?_,r,?_⟩
  · have e : exp (-d.tau t) = 8*t := by
      have m := d.space_eq tp
      rw [r] at m
      darith [m]
    apply_fun log at e
    rw [Real.log_exp, Real.log_mul (by norm_num) tp.ne'] at e
    rarith [e]
  · rw [clock,r]; norm_num

lemma center (h : 0 < d.B) (hi : d.i = .past) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), d.tau t = 0 ∧ d.r t = t := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds h),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (World.radiusAt_pos (-1 / 2)))] with t ht hu ha
  have e : d.time t = -1 := by
    have := (div_le_one h).mpr hu
    rw [time,hi,Side.sign, Real.smoothTransition.one_of_one_le (by rarith [this]), mul_one]
  have r : d.ref t = tx 0 (t • (1:SO).ang) := by
    apply injective_ofI
    rw [d.ofI_ref ht, ofI_left, tx_zero, sp_tx, neg_zero, Real.exp_zero, one_smul, point, e]
    rw [sp_tx, rad_ray ht (SO.rad_ang _)]; exact ha
  rw [tau, Disk.r, r, tx_zero, sp_tx, rad_ray ht (SO.rad_ang _)]
  exact ⟨rfl,rfl⟩

end Disk

/-! ## Model near a disk center -/

def centerHeight (Y t : ℝ) := -1 - Y / t

def centerTime (C Y t : ℝ) := -log (C * (1 + t/Y))

/-- In the Minkowski core the height and time of the cut have a
simple formula; the panel is linear in the null labels. Here we
test in chamber variables, then convert to null labels near the
axis. `Y` is a wave speed. -/
structure Central (J : Cut) (i : Side) (P : Panel) (window : Set ℝ)
    (C Y : ℝ) : Prop where
  pos : 0 < C
  speed : 0 < Y
  time : J.s =ᶠ[𝓝 0] centerTime C Y
  height : ∀ᶠ t in 𝓝[>] (0 : ℝ), J.y t = centerHeight Y t
  point : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    centerHeight Y t ∈ window ∧ ∀ s h, exp (-s) = h * (C * (1 + t/Y)) →
      ∀ θ, rad θ = 1 →
        P.point (s,centerHeight Y t) θ = tx (i.sign * h) ((t * h) • θ)

lemma lag_formula {C Y R t : ℝ} (pos : 0 < Y) (p : 0 < t)
    (e : R * (1 + 1 / centerHeight Y t) = C) :
    R = C * (1 + t/Y) := by
  rw [← e, mul_assoc]
  suffices (1 + 1 / (-1 - Y / t)) * (1 + t / Y) = 1 by rw [centerHeight,this,mul_one]
  rw [show -1 - Y / t = -((t+Y)/t) by field_simp; ring, div_neg]
  field_simp
  ring

namespace Central

variable {J : Cut} {i : Side} {P : Panel} {window : Set ℝ} {C Y : ℝ}
variable (h : Central J i P window C Y)
include h

lemma cd {n : ℕ∞ω} : ContDiffAt ℝ n J.s 0 := by
  apply ContDiffAt.congr_of_eventuallyEq _ h.time
  exact ((contDiffAt_const.mul
    (contDiffAt_const.add (contDiffAt_id.div_const _))).log
      (by simp [h.pos.ne'])).neg

lemma neg : deriv J.s 0 < 0 := by
  have a := h.pos
  have yp := h.speed
  have f : HasDerivAt (fun t => C * (1 + t/Y)) _ 0 :=
    (((hasDerivAt_id' (0:ℝ)).div_const Y).const_add 1).const_mul C
  have g : HasDerivAt (centerTime C Y) _ 0 := (f.log (by simp [a.ne'])).neg
  rw [h.time.deriv_eq, g.deriv]
  simp only [zero_div, add_zero,mul_one]
  exact neg_lt_zero.mpr (div_pos (mul_pos a (div_pos one_pos yp)) a)

lemma time_axis : ∀ᶠ t in 𝓝 0, exp (-J.s t) = C * (1 + t/Y) := by
  have a : ContinuousAt (fun t => 1 + t/Y) 0 :=
    continuousAt_const.add (continuousAt_id.div_const _)
  filter_upwards [h.time, a.eventually (lt_mem_nhds (show 0 < _ by simp))] with t he p
  rw [he, centerTime, neg_neg, Real.exp_log (mul_pos h.pos p)]

lemma coreY_axis {u v : ℝ}
    (hu : exp (-J.s u) = C * (1 + u/Y))
    (hv : exp (-J.s v) = C * (1 + v/Y))
    (lt : u < v) :
    J.coreY u v = -1 - Y * (1 + (u+v)/2/Y) / ((v-u)/2) := by
  have w := sub_pos.mpr lt
  have y := h.speed
  have p := h.pos
  rw [Cut.coreY,Cut.ret,Cut.ret,hu,hv,
    show -(C * (1 + u / Y)) - -(C * (1 + v / Y)) =
      C * (v-u) / Y by ring]
  field_simp
  ring

lemma center_cut : ∀ᶠ t in 𝓝[>] (0 : ℝ), J.y t = J.coreY (-t) t := by
  have a : Tendsto (fun t => -t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! (continuousAt_id.neg (x := (0:ℝ))).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h.height, a.eventually h.time_axis,
    mem_nhdsWithin_of_mem_nhds h.time_axis] with t ht e u v
  change 0 < t at ht
  rw [e,centerHeight, h.coreY_axis u v ((neg_lt_zero.mpr ht).trans ht),
    neg_add_cancel, zero_div, zero_div, add_zero, mul_one, show (t - -t)/2 = t by ring]

lemma center_points : ∀ᶠ z in 𝓝 (0, 0), z.1 < z.2 →
    J.coreY z.1 z.2 ∈ window ∧ ∀ θ, rad θ = 1 →
    P.point (J.s z.2, J.coreY z.1 z.2) θ =
      tx (i.sign * (1 + Y⁻¹ * ((z.1+z.2)/2))) (((z.2-z.1)/2) • θ) := by
  let f (z : ℝ × ℝ) := 1 + (z.1+z.2)/2/Y
  let r (z : ℝ × ℝ) := (z.2-z.1)/2 / f z
  have pos : 0 < f (0,0) := by simp [f]
  have cf : ContinuousAt f (0,0) := continuousAt_const.add
    (((continuousAt_fst.add continuousAt_snd).div_const _).div_const _)
  have tr : Tendsto r (𝓝 (0,0)) (𝓝 0) := by
    have c : ContinuousAt r (0,0) :=
      ((continuousAt_snd.sub continuousAt_fst).div_const _).div cf pos.ne'
    rwa [ContinuousAt, show r (0,0) = 0 by simp [r]] at c
  filter_upwards [cf.eventually (lt_mem_nhds pos),
    tr.eventually (eventually_nhdsWithin_iff.mp h.point),
    continuousAt_fst.eventually h.time_axis, continuousAt_snd.eventually h.time_axis]
    with z p k u v
  intro lt
  have rp : 0 < r z := div_pos (half_pos (sub_pos.mpr lt)) p
  have rr : r z * f z = (z.2-z.1)/2 := div_mul_cancel₀ _ p.ne'
  have y : J.coreY z.1 z.2 = centerHeight Y (r z) := by
    rw [h.coreY_axis u v lt,centerHeight,
      show r z = (z.2-z.1)/2 / f z from rfl, div_div_eq_mul_div Y]
  rw [y]
  have t : exp (-J.s z.2) = f z * (C * (1 + r z / Y)) := by
    rw [v]
    dsimp only [f] at rr ⊢
    rarith [rr * (C / Y)]
  refine ⟨(k rp).1, fun θ hθ => ?_⟩
  rw [(k rp).2 _ _ t θ hθ, rr,
    show 1 + Y⁻¹ * ((z.1+z.2)/2) = f z by dsimp [f]; ring]

end Central

end

/-! ## The cylinder disks -/

structure Drum where
  B : ℝ
  S : Stage
  R : Rechart
  r : ℝ

namespace Drum

variable (d : Drum)

abbrev past : Disk := ⟨d.B, .past⟩
abbrev future : Disk := ⟨d.B, .future⟩

def y (t : ℝ) := d.S.height (d.past.r t)

def x (t : ℝ) := d.S.Y - d.S.height (d.R.r (d.future.r t))

def left : Cut where
  y := d.y
  s t := if 0 < t then d.past.tau t - d.S.lagI (d.y t) else centerTime d.S.CI d.S.Y t

def right : Cut where
  y := d.x
  s t := d.future.tau t - d.future.clock t - d.S.lagE (d.x t)

def old : Side → Panel := sides d.S.I d.S.E

def disks : Disks where
  B := d.B
  a := diskSize d.r
  toMarks := markShot d.S.shot d.S.mid
  τ := -log 8 - d.S.lagI d.S.mid
  cut := sides d.left d.right
  P i := (d.old i).post d.R.symm.map
  c _ := d.S.Y⁻¹

abbrev g := met (d.R.fabric d.S.g)

structure OK (n : ℕ) (b : Glow) (zone : Set (V 4)) : Prop extends Input n d.S d.R d.r b zone where
  large : 2 < d.B
  upright : d.disks.pat.Upright d.g

namespace OK

variable {d} {n : ℕ} {b : Glow} {zone : Set (V 4)}
variable (h : d.OK n b zone) {t : ℝ}

include h

lemma B_pos : 0 < d.B := zero_lt_two.trans h.large

lemma r_pos : 0 < d.r := lt_trans (by norm_num) h.radius.1

lemma a_pos : 0 < d.disks.a := diskSize_pos h.r_pos

lemma a_lt : d.disks.a < d.disks.B := by
  have k : 0 ≤ log (8*d.r) := Real.log_nonneg (by darith [h.radius.1])
  have w : diskSize d.r ≤ d.r :=
    mul_le_of_le_one_left h.r_pos.le (Real.exp_le_one_iff.mpr (by rarith [k]))
  exact w.trans_lt (show d.r < d.B by darith [h.radius.2,h.large])

lemma marker_eq (θ : V 3) (hθ : rad θ = 1) :
    d.r = rad (ofDisk (d.disks.a • θ)) := by
  rw [ofDisk, rad_smul, abs_of_pos (Real.exp_pos _), rD, rI, rad_ray h.a_pos hθ]
  exact (ann_disk h.r_pos).symm

lemma past (ht : 0 < t) : d.y t ≤ d.S.mid := by
  rw [← h.valid.height_mid]
  exact h.valid.height_mono.monotoneOn (d.past.r_pos ht)
    (by norm_num [mem_Ioi]) (d.past.past rfl ht)

lemma future (ht : d.disks.a ≤ t) : d.x t ∈ Icc d.S.h (d.S.Y - d.S.mid) := by
  have tpos := h.a_pos.trans_le ht
  have lo := d.R.strictMono_r.monotone (d.future.future rfl tpos)
  have hi := d.R.strictMono_r.monotone (d.future.rear rfl h.radius.1.le ht)
  rw [d.R.r_left (by norm_num)] at lo
  rw [h.marker] at hi
  have p := d.R.r_pos.mpr (d.future.r_pos tpos)
  refine ⟨le_sub_comm.mp ((h.valid.le_radius p).mp hi), sub_le_sub_left ?_ _⟩
  rw [← h.valid.height_mid]
  exact h.valid.height_mono.monotoneOn (by norm_num [mem_Ioi]) p lo

lemma slice_past (ht : 0 < t) (θ : V 3) (hθ : rad θ = 1) :
    (d.disks.P .past).point (d.left.coords t) θ =
      Side.past.chart d.disks.pat (tx 0 (t • θ)) := by
  change d.R.symm.map (ofI (tx (1 * (d.left.s t + d.S.lagI (d.y t)))
    (d.S.radius (d.y t) • θ))) = d.past.i.chart d.past.pat _
  have e : d.left.s t = d.past.tau t - d.S.lagI (d.y t) := ite_eq_left ht
  rw [one_mul, e, sub_add_cancel, y, h.valid.radius_height (d.past.r_pos ht),
    d.past.ofI_point ht hθ, d.past.chart ht hθ, d.past.past_fixed _ rfl ht hθ]

lemma slice_future (ht : 0 < t) (θ : V 3) (hθ : rad θ = 1) :
    (d.disks.P .future).point (d.right.coords t) θ =
      Side.future.chart d.disks.pat (tx 0 (t • θ)) := by
  change d.R.symm.map (ofE (tx (-1 * (d.right.s t + d.S.lagE (d.x t)))
    (d.S.radius (d.S.Y - d.x t) • θ))) = d.future.i.chart d.future.pat _
  have p := d.R.r_pos.mpr (d.future.r_pos ht)
  rw [show d.right.s t = d.future.tau t - d.future.clock t - d.S.lagE (d.x t) from rfl,
    sub_add_cancel, neg_one_mul, neg_sub, x, sub_sub_cancel, h.valid.radius_height p,
    d.R.symm.map_ofE, d.R.symm.onE_tx, d.R.symm.space_smul_unit p.le hθ, d.R.symm_r_r,
    d.future.ofE_point rfl ht hθ, d.future.chart ht hθ]

omit h in
lemma le_inf {k : ℕ} : (k : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

lemma cd_y (ht : 0 < t) : ContDiffAt ℝ (n+2:ℕ) d.y t :=
  (h.valid.height_cd (d.past.r_pos ht)).comp t ((d.past.cd_r ht).of_le le_inf)

lemma cd_x (ht : 0 < t) : ContDiffAt ℝ (n+2:ℕ) d.x t :=
  contDiffAt_const.sub ((h.valid.height_cd (d.R.r_pos.mpr (d.future.r_pos ht))).comp t
    ((d.R.cd_r.contDiffAt.comp t (d.future.cd_r ht)).of_le le_inf))

lemma cd_left (ht : 0 < t) : ContDiffAt ℝ (n+2:ℕ) d.left.s t := by
  have lag : ContDiffAt ℝ (n+2:ℕ) d.S.lagI (d.y t) :=
    (h.valid.good_i ((h.past ht).trans_lt h.valid.mid_hi)).lag
  refine (((d.past.cd_tau ht).of_le ?_).sub (lag.comp t (h.cd_y ht))).congr_of_eventuallyEq ?_
  · exact le_inf
  exact (lt_mem_nhds ht).mono fun _ hu => ite_eq_left hu

lemma cd_right (ht : d.disks.a ≤ t) : ContDiffAt ℝ (n+2:ℕ) d.right.s t := by
  have lag : ContDiffAt ℝ (n+2:ℕ) d.S.lagE (d.x t) :=
    (h.valid.good_e ((h.future ht).2.trans_lt (sub_lt_sub_left h.valid.mid_lo _))).lag
  have p := h.a_pos.trans_le ht
  exact (((d.future.cd_tau p).sub (d.future.cd_clock p)).of_le le_inf).sub
    (lag.comp t (h.cd_x p))

lemma merge (ht : 2*d.B < t) :
    d.left.coords t = (d.disks.τ - log t, d.S.mid) ∧
    d.right.coords t = (d.disks.τ - log t - d.S.shot.w d.S.mid, d.S.Y - d.S.mid) := by
  obtain ⟨τ,r,-⟩ := d.past.plateau h.B_pos ht
  obtain ⟨σ,x,c⟩ := d.future.plateau h.B_pos ht
  have lag := h.valid.lag_match h.valid.mid_lo h.valid.mid_hi
  rw [h.valid.radius_mid] at lag
  norm_num at lag
  have p := (mul_pos zero_lt_two h.B_pos).trans ht
  simp only [Cut.coords, left, right, y, Drum.x, disks, ite_eq_left p, τ, r, σ, x, c,
    d.R.r_left (by norm_num : (0.125:ℝ) ≤ 0.145), h.valid.height_mid, Prod.mk.injEq, and_true]
  constructor
  · ring
  rarith [lag]

/-! ### The axis -/

lemma lag_core (ht : t ∈ Ioc 0 0.04) :
    exp (d.S.lagI (d.S.height t)) = d.S.CI * (1 + t/d.S.Y) := by
  have Y := h.valid.Y_pos
  have T := ht.1
  rw [h.valid.height_core ht]
  have k : -1 - d.S.Y / t ≤ -6 := by
    have w : 6 ≤ d.S.Y / t :=
      (le_div_iff₀ T).mpr (by darith [h.valid.length_large,h.valid.c_large,ht.2])
    rarith [w]
  exact lag_formula Y T (h.valid.lagI_core k)

lemma eq_core : d.left.s =ᶠ[𝓝 0] centerTime d.S.CI d.S.Y := by
  have a := d.past.center h.B_pos rfl
  rw [eventually_nhdsWithin_iff] at a
  filter_upwards [a, ge_mem_nhds (by norm_num : (0:ℝ) < 0.04)] with t ht k
  rcases lt_or_ge 0 t with p|p
  · change (if 0 < t then _ else _) = _
    rw [ite_eq_left p, (ht p).1, zero_sub, y, (ht p).2,
      centerTime, ← h.lag_core ⟨p,k⟩, Real.log_exp]
  exact ite_eq_right p.not_gt

lemma central : Central d.left .past (d.disks.P .past) (Iic d.S.mid) d.S.CI d.S.Y where
  pos := h.valid.CI_pos
  speed := h.valid.Y_pos
  time := h.eq_core
  height := by
    filter_upwards [d.past.center h.B_pos rfl,
      Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 0.04)] with t ht k
    change d.S.height (d.past.r t) = _
    rw [ht.2]
    exact h.valid.height_core k
  point := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 0.04),
      Ioc_mem_nhdsGT (World.radiusAt_pos (-1/2))] with t kt j
    have p := kt.1
    rw [centerHeight, ← h.valid.height_core kt]
    refine ⟨?_, fun s f e θ hθ => ?_⟩
    · rw [← h.valid.height_mid]
      exact h.valid.height_mono.monotoneOn p (by norm_num [mem_Ioi]) (kt.2.trans (by norm_num))
    have a : exp (-(s + d.S.lagI (d.S.height t))) = f := by
      rw [neg_add, ← sub_eq_add_neg, Real.exp_sub, div_eq_iff (Real.exp_pos _).ne',
        h.lag_core kt, e]
    change d.R.symm.map (ofI (tx (1 * (s + d.S.lagI (d.S.height t)))
      (d.S.radius (d.S.height t) • θ))) = _
    rw [one_mul,h.valid.radius_height p,d.R.symm.map_left,ofI_left,tx_zero,sp_tx,← tx_smul,
      a, smul_smul, mul_comm f t, Side.sign, mul_comm f]
    · rw [sp_tx,rad_ray p hθ]; exact j.2
    · rw [lat_ofI_le (radiusAt_half.le.trans (by norm_num)), sp_tx, rad_ray p hθ]
      exact kt.2.trans (by norm_num)

lemma past_of_zero {i} (e : d.disks.left i = 0) : i = .past := by
  cases i
  · rfl
  · exact (h.a_pos.ne' e).elim

/-! ### Transfer of panel data through rechart -/

omit h in
lemma continuous_grid {S : Stage} (hh : S.Valid n) (R : Rechart) (z) (hz : z ∈ X) :
    ContinuousAt (met (R.fabric S.g)) z :=
  EAlg.mat.continuous.continuousAt.comp
    (R.cd_fabric le_inf hz (hh.g_cd (R.map_ne_zero hz))).continuousAt

lemma sliced (z : V 4) (hz : z ≠ 0) : Sliced (d.g z) :=
  d.R.good h.valid.base.good z hz

lemma interior_zone : Render.region (cut 0.206) ⊆ interior zone :=
  interior_maximal h.sub Render.isOpen_region

lemma axis {s : ℝ} (hs : s < 0) :
    tx s 0 ∈ interior zone ∧ ContinuousAt d.g (tx s 0) ∧
    Sliced (d.g (tx s 0)) ∧ b (tx s 0) = 0 := by
  have e : ofI (tx (-log (-s)) 0) = tx s 0 := by
    rw [ofI_axis, neg_neg, Real.exp_log (neg_pos.mpr hs), neg_neg]
  have hz : tx s 0 ≠ 0 := e ▸ ofI_ne _
  have l : lat (tx s 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by rw [tx_zero]; exact hs.le) (rad_nonneg _)
  have p : tx s 0 ∈ Render.region (cut 0.206) := ⟨hz, l.trans_lt (cut_pos _)⟩
  refine ⟨h.interior_zone p, continuous_grid h.valid d.R _ hz, h.sliced _ hz, ?_⟩
  funext q
  rw [h.brightness _ p, d.R.map_left (l.trans (cut_pos _).le),
    Stage.B, Render.Gas.promote, ← e, h.valid.root_core]
  · simp
  rw [sp_tx,rad_zero]
  exact (h.valid.radius_pos _).le

structure Source (d : Drum) (n : ℕ) (i : Side) (z : ℝ × ℝ) (u : SO) : Prop where
  ne : (d.old i).atFrame z u ≠ 0
  lat : lat ((d.old i).atFrame z u) ≤ cut 0.205
  reg : (d.old i).RegularAt (n+2:ℕ) z u
  view : View (met d.S.g ((d.old i).atFrame z u)) ((d.old i).frame z u)
    ((d.disks.model.field i).q z) (((d.disks.model.field i).R z) ^ 2)⁻¹ (-i.sign)
  arc : ArcRoot ((d.old i).frame z u) ((d.disks.model.field i).q z) (-i.sign)
    (d.S.B ((d.old i).atFrame z u)) ((d.disks.model.field i).f z)

lemma transfer {k : ℕ} (le : k ≤ n+2) {i z} (s : ∀ u, Source d n i z u) :
    d.disks.model.Shows k zone d.g b i (d.disks.P i) z := by
  let x := (d.old i).atFrame z
  let y := (d.disks.P i).atFrame z
  have e (u) : d.R.map (y u) = x u := d.R.map_symm_map _
  have pos : ((n+2:ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have p (u) : y u ∈ Render.region (cut 0.206) := by
    have l : lat (y u) ≤ cut 0.205 := by
      rw [← d.R.lat_map_le (by norm_num), d.R.r_right le_rfl, e]
      exact (s u).lat
    exact ⟨d.R.symm.map_ne_zero (s u).ne, l.trans_lt
      (cut_strictMonoOn (by norm_num [mem_Ioi]) (by norm_num [mem_Ioi]) (by norm_num))⟩
  have frame (u) :
      jacmat d.R.map (y u) * (d.disks.P i).frame z u = (d.old i).frame z u := by
    have fr : (d.disks.P i).frame z u = jacmat d.R.symm.map (x u) * (d.old i).frame z u :=
      Panel.post_frame ((s u).reg.map.differentiableAt pos) (d.R.symm.diff_map (s u).ne)
    have j := d.R.symm.jac_symm_map (s u).ne
    rw [d.R.symm_symm] at j
    rw [fr, ← Matrix.mul_assoc,
      show jacmat d.R.map (y u) * jacmat d.R.symm.map (x u) = 1 from j, Matrix.one_mul]
  have v (u) : View (d.g (y u)) ((d.disks.P i).frame z u)
      ((d.disks.model.field i).q z) (((d.disks.model.field i).R z) ^ 2)⁻¹ (-i.sign) := by
    let w := (s u).view
    refine ⟨⟨w.pos, ?_⟩, h.sliced _ (p u).1,w.sign,?_⟩
    · rw [g,d.R.met_fabric,e,← pull_mul,frame]
      exact w.eqn
    · have eq := d.R.jac_map_time (p u).1 ((d.disks.P i).frame z u *ᵥ Pi.single 1 1)
      rw [Matrix.mulVec_mulVec, frame, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at eq
      exact w.orient.trans_eq (congrArg _ eq)
  refine ⟨fun u => ?_, fun u => h.interior_zone (p u), v, ?_⟩
  · have ne := (s u).ne
    exact ((s u).reg.post pos ((d.R.symm.cd_map ne).of_le le_inf)
      (d.R.symm.det_map ne)).of_le (by exact_mod_cast le)
  intro u
  refine ⟨fun q => d.S.B (x u)
    (Render.Gas.cross (d.g (y u)) (jacmat d.R.map (y u)) 1 q), ?_, ?_, ?_⟩
  · funext q
    have a := h.brightness _ (p u) q
    rw [e] at a
    exact a
  · simp [Render.Gas.cross, Stage.B, Render.Gas.promote]
  exact ArcRoot.pre (by rw [frame,one_mul]; exact (s u).arc) (v u)

omit h in
lemma factor (t r : ℝ) : ((exp t * r)^2)⁻¹ = (exp (-t)/r)^2 := by
  rw [← inv_pow, Real.exp_neg, mul_inv, div_eq_mul_inv]

lemma source_past {z : ℝ × ℝ} (hz : z.2 < d.S.Y - d.S.h) (u) :
    Source d n .past z u where
  ne := d.S.atFrameI_ne _ _
  lat := (h.valid.latI_le (radiusAt_half.le.trans (by norm_num)) _ _).mpr
    ((h.valid.i_range hz).le.trans (by norm_num))
  reg := h.valid.regularI hz _
  view := by
    change View _ _ _ (((exp z.1 * d.S.RI z.2)^2)⁻¹) (- -1)
    rw [neg_neg,factor]
    exact h.valid.viewI hz _
  arc := by
    rw [Side.sign,neg_neg]
    refine (h.valid.arcI hz u).congr (fun w _ => ?_)
    rw [Pair.field, Pulse.physical_f]
    exact congrArg _ ((h.valid.double.frozenI _ hz).pulse_f (t := z) w).symm

lemma source_future {z : ℝ × ℝ} (p : 0 < z.2) (hz : z.2 < d.S.Y - d.S.c) (u) :
    Source d n .future z u := by
  have r : d.S.e.radius z.2 < 0.17 :=
    (h.valid.radius_e_anti p).trans_eq h.valid.radius_zero
  have lo : -1.5*d.S.b < z.2 := h.valid.true_zone (r.le.trans (by norm_num))
  refine ⟨d.S.atFrameE_ne _ _,
    (h.valid.latE_le (radiusAt_half.le.trans (by norm_num)) _ _).mpr
      (r.le.trans (by norm_num)), h.valid.regularE hz _, ?_, ?_⟩
  · have v := h.valid.viewE' hz (r.le.trans (by norm_num)) u
    rw [Stage.aE, ← factor, h.valid.RE_eq lo hz, h.valid.qE_eq lo hz] at v
    exact v
  · have v := h.valid.arcE lo hz u
    rw [h.valid.qE_eq lo hz] at v
    refine v.congr (fun w _ => ?_)
    rw [Pair.field, Pulse.physical_f]
    have low : -(2*d.S.b) < z.2 := by darith [h.valid.b_pos,p]
    exact congrArg _ ((h.valid.double.frozenE _ low hz).pulse_f (t := z) w).symm

lemma display {k : ℕ} (le : k ≤ n+2) :
    d.disks.model.Display k zone d.g b d.disks.P d.disks.c where
  slice i _ _ ht := by
    filter_upwards [lt_mem_nhds ht] with r hr
    cases i
    · exact h.slice_past hr
    · exact h.slice_future hr
  shows i r a ht := by
    cases i
    · have q : (d.disks.model.cut .past).y r < d.S.Y - d.S.h :=
        (h.past ht).trans_lt h.valid.mid_hi
      filter_upwards [continuousAt_snd.eventually (gt_mem_nhds q)] with z hz
      exact h.transfer le (h.source_past hz)
    · have q := h.future a.1
      have lo : 0 < (d.disks.model.cut .future).y r := h.positive.trans_le q.1
      have hi : (d.disks.model.cut .future).y r < d.S.Y - d.S.c :=
        q.2.trans_lt (sub_lt_sub_left h.valid.mid_lo _)
      filter_upwards [continuousAt_snd.eventually (lt_mem_nhds lo),
        continuousAt_snd.eventually (gt_mem_nhds hi)] with z p hz
      exact h.transfer le (h.source_future p hz)
  pos _ := inv_pos.mpr h.valid.Y_pos
  axis i e := by
    obtain rfl := h.past_of_zero e
    exact (gt_mem_nhds (by norm_num [Side.sign])).mono fun _ => h.axis
  center i e := by
    obtain rfl := h.past_of_zero e
    filter_upwards [h.central.center_points] with z a
    exact fun lt =>
      ⟨h.transfer le (h.source_past (lt_of_le_of_lt (a lt).1 h.valid.mid_hi)), (a lt).2⟩

/-! ### Completion -/

lemma bright : ∃ z, 0 < z ∧ d.S.shot.I.f d.S.mid z ≠ 0 := by
  let q := d.S.shot.I.q d.S.mid
  have qp : 0 < q := h.valid.qI_mid
  obtain ⟨e,he⟩ := h.valid.double.prim
  have ep : 0 < e := lt_trans (by norm_num) (h.valid.double.primary he).1
  let z := e + Real.sqrt (e^2 + 2*q)
  have zp : 0 < z := add_pos_of_pos_of_nonneg ep (Real.sqrt_nonneg _)
  have en : Radial.energy q z = e := by
    rw [Radial.energy, div_eq_iff zp.ne']
    dsimp only [z]
    rarith [Real.sq_sqrt (show 0 ≤ e^2 + 2*q by positivity)]
  exact ⟨z,zp, ((h.valid.double.gasI _ h.valid.mid_hi z zp).mpr (.inl (by
    change Radial.energy q z ∈ _
    rwa [en]))).ne'⟩

lemma disks_valid {k : ℕ} (hk : 2 ≤ k) (le : k ≤ n+2) :
    d.disks.Valid k zone d.g b where
  order := hk
  large := h.large
  radius := ⟨h.a_pos.le,h.a_lt⟩
  upright := h.upright
  display := h.display le
  cd_s i t a := by
    refine ContDiffAt.of_le (n := ((n+2:ℕ) : ℕ∞ω)) ?_ (by exact_mod_cast le)
    cases i
    · rcases (show 0 ≤ t from a.1).eq_or_lt with e|lt
      · rw [← e]; exact h.central.cd
      exact h.cd_left lt
    exact h.cd_right a.1
  cd_y i _ _ ht := by
    cases i
    · exact (h.cd_y ht).of_le (by exact_mod_cast le)
    exact (h.cd_x ht).of_le (by exact_mod_cast le)
  patch i _ a ht := by
    cases i
    · exact h.past ht
    · exact h.future a.1
  neg i e := by obtain rfl := h.past_of_zero e; exact h.central.neg
  center i e := by
    obtain rfl := h.past_of_zero e
    exact h.central.center_points.mono fun _ hz lt => (hz lt).1
  core i e := by obtain rfl := h.past_of_zero e; exact h.central.center_cut
  mem := le_refl d.S.mid
  over := lt_trans (by norm_num) (h.valid.c_pos.trans h.valid.mid_lo)
  bright := h.bright
  merge := h.merge

end OK
end Drum

public theorem makeStartAPI [Adia.API] : StartAPI where
  start {k n S R r b zone} hk le h := by
    have e : Echo 1 S.g := fun x =>
      h.valid.css (show 0 < (2:ℝ) ^ ((1 : ℕ) : ℤ) by positivity) x
    have u := Attach.Door.Pattern.upright_eventually (R.good h.valid.base.good)
      (Drum.OK.continuous_grid h.valid R) Nat.zero_lt_one (R.echo e)
    filter_upwards [eventually_gt_atTop (2:ℝ), u] with B large upright
    let d : Drum := ⟨B,S,R,r⟩
    have ok : d.OK n b zone := ⟨h,large,upright⟩
    obtain ⟨p,s,pB,pa⟩ := (ok.disks_valid (k := k) (by omega) (by omega)).exists_start
      (Bridge.exists_marked (N := n+2) (by omega) (by omega) h.accessible
        h.valid.mid_lo h.valid.mid_hi ok.a_pos)
    exact ⟨p,s,pB,pa.symm ▸ ok.a_pos,fun θ hθ => by rw [pa]; exact ok.marker_eq θ hθ⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Caps.makeStartAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps
