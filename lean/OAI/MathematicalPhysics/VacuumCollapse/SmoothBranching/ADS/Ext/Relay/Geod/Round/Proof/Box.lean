module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof.Timing

/-!
# Geometry in the round screen

The screen reads variations in radial and angular side directions
(exactly even on the perturbed ray). Compare to the exact
Schwarzschild calculation to find leading screen coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ZoomCalc.KRing ZoomCalc.ZDiff KArith.Vector

open Ultra Set ZoomCalc DSL AxK ZoomCalc.Cloud
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

set_option genSizeOf false
set_option genInjectivity false

/-! ## Exact projection formula -/

section

variable [Zoom]

abbrev Box := K × Vec2 K

def east (r : K) (d e : KV 3) (y : Vec2 K) : KV 3 :=
  (K.sqrt 3 * y 0) • d + y 1 • (r • cross d e)

def north (r : K) (e : KV 3) : KV 3 := r • e

def sheet (r : K) (d e p : KV 3) (y : Vec2 K) : KV 3 :=
  let a := east r d e y
  let b := north r e
  a - ((p ⬝ᵥ a) / (p ⬝ᵥ b)) • b

variable (s : K) (g : Background K) (z : Phase K)

def lid : K := ksp z.2 ⬝ᵥ north (srad z.1) (star s g z)

theorem axes_write (y : Vec2 K) :
    axes s g z y =
      ktx 0 (sheet (srad z.1) (sdir z.1) (star s g z) (ksp z.2) y) := by
  simp only [axes, front_write, side_write, φ, turn_pos, dr,
    ← ktx_smul, ← ktx_add, ← ktx_sub, mul_zero, add_zero, sub_zero, dot_space, ktx_zero, ksp_ktx, zero_add]
  rfl

theorem axes_scale (a : K) (y : Vec2 K) : axes s g z (a • y) = a • axes s g z y := by
  simp only [axes, Pi.smul_apply, smul_eq_mul, dotProduct_add, dotProduct_smul]
  kmodule K

theorem axes_zero : axes s g z 0 = 0 := by
  simpa only [zero_smul] using axes_scale s g z 0 0

theorem axes_spatial (y : Vec2 K) : (axes s g z y) 0 = 0 := by
  rw [axes_write, ktx_zero]

variable {s g z}

theorem axes_annihilate (h : lid s g z ≠ 0) (y : Vec2 K) :
    z.2 ⬝ᵥ axes s g z y = 0 := by
  rw [axes_write, dot_space, ktx_zero, mul_zero, zero_add, ksp_ktx]
  simp only [sheet]
  unfold lid at h
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

theorem cross₁_dot (d e : KV 3) : d ⬝ᵥ cross d e = 0 :=
  (dotProduct_comm ..).trans (cross_dot₁ ..)

theorem cross₂_dot (d e : KV 3) : e ⬝ᵥ cross d e = 0 :=
  (dotProduct_comm ..).trans (cross_dot₂ ..)

theorem frame_band (h : Frame s g z) : z.1 ∈ band :=
  h.band.trans (by norm_num)

theorem frame_speed (h : Frame s g z) : speed s g z ≠ 0 := by
  have a := h.speed; rw [speed_write] at a; linarith only [a]

theorem rel_lin (s : K) (x v w : K4) (c : K) :
    rel s x (v + c • w) = rel s x v + c • rel s x w := by
  simp only [rel, ksp_add, ksp_smul, dotProduct_add, dotProduct_smul, φ, T,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  kmodule K

theorem side_vel (h : speed s g z ≠ 0) :
    cross (sdir z.1) (star s g z) ⬝ᵥ rel s z.1 (vel g z) = 0 := by
  rw [← show speed s g z • star s g z = _ from scale_unit _ h,
    dotProduct_smul, cross_dot₂, smul_zero]

theorem coords_axis (h : Frame s g z) (y : Vec2 K) (c : K) :
    coords s g z (axes s g z y + c • vel g z) = y := by
  have r := band_ne (frame_band h)
  have a := duo_star r (frame_speed h)
  have pn : pace g z ≠ 0 := by linarith only [h.pace.1]
  have t : T (axes s g z y + c • vel g z) = c * pace g z := by
    rw [pace, T, Pi.add_apply, Pi.smul_apply, smul_eq_mul, axes_spatial, zero_add, mul_div_assoc, T]
  simp only [coords, t, mul_div_cancel_right₀ _ pn, add_sub_cancel_right, side_write, dn_write, turn_dot,
    rel_lin, dotProduct_add, dotProduct_smul, side_vel (frame_speed h), smul_zero, add_zero]
  simp only [dr_dot, axes_write, sheet, east, north, rel, ksp_ktx, φ, T, ktx_zero,
    zero_div, mul_zero, zero_smul, sub_zero, dotProduct_sub, dotProduct_add, dotProduct_smul,
    a.dd, a.de, a.ff, cross₁_dot, cross_dot₁, cross_dot₂, smul_eq_mul, mul_one, zero_add, add_zero]
  have h3 : (K.sqrt 3 : K) ≠ 0 := (K.sqrt_pos.mpr (by norm_num)).ne'
  ext i; fin_cases i
  · exact mul_div_cancel_left₀ _ h3
  · change (srad z.1)⁻¹ * (y 1 * srad z.1) = y 1
    kring +merge [r]

/-- Invariants of the specific round screen, with the alignment to a shaft. -/
structure Boxed (s : K) (g : Background K) (z : Phase K) (lam : K) (o : Screen) : Prop where
  embed : o.embed = fun p => (sail g z p.1).1 + axes s g (sail g z p.1) p.2
  weight : o.weight = fun _ => 1 / 9
  time : o.time = fun u => u / lam
  factor : o.factor = 1 / 9 / lam
  nz : lam ≠ 0
  start : o.d.start o.ℓ (o.d.j o.ℓ) = rescale lam z
  metric : o.d.g = g

namespace Boxed

variable {lam t : K} {o : Screen} (k : Boxed s g z lam o)
include k

theorem mark (u : K) : o.embed (u, 0) = (sail g z u).1 := by
  simp only [k.embed, axes_zero, add_zero]

theorem factor_ne : o.factor ≠ 0 := k.factor ▸ div_ne_zero (by norm_num) k.nz

theorem roll (u : K) : HasDifZ o.time u 1 (1 / lam) := by
  simp only [k.time, div_eq_mul_inv]
  zdiff
  rw [mul_zero, add_zero]

theorem trans [ArcTheory] (h : HolAt o.embed (t, 0)) (v : Vec2 K) :
    difZ o.embed (t, 0) (0, v) = axes s g (sail g z t) v := by
  have a : HasDifZ (fun c : K => (t, c • v)) 0 1 (0, v) := by
    zdiff
    simp
  have b := (a.comp (g := o.embed) (by simpa)).difZ
  simp only [zero_smul] at b
  rw [← b]
  simp only [k.embed, axes_scale]
  apply HasDifZ.difZ
  zdiff
  simp

theorem roll_hol (u : K) : HolAt o.time u := by
  simp only [k.time, div_eq_mul_inv]
  zdiff

theorem weight_hol (p : Box) : HolAt o.weight p := by rw [k.weight]; exact .const _

end Boxed

/-- Exact facts needed at a place of the screen. -/
structure Seat (s : K) (g : Background K) (z : Phase K) (lam : K) (o : Screen)
    (t : K) : Prop extends Boxed s g z lam o where
  frame : Frame s g (sail g z t)
  lid_ne : lid s g (sail g z t) ≠ 0
  hol : HolAt o.embed (t, 0)
  jet : HasDifZ (fun u => (sail g z u).1) t 1 (vel g (sail g z t))
  ride : o.d.ride (o.ℓ, o.time t) = rescale lam (sail g z t)

namespace Seat

variable {lam t : K} {o : Screen} (k : Seat s g z lam o t)
include k

theorem pos : o.d.Z (o.ℓ, o.time t) = (sail g z t).1 := by rw [Guide.Z, k.ride]; rfl

theorem orth (v : K4) :
    bil (g (sail g z t).1) v (vel g (sail g z t)) = -((sail g z t).2 ⬝ᵥ v) := by
  rw [bil, dotProduct_comm, ← neg_neg (g (sail g z t).1 *ᵥ vel g (sail g z t)),
    dual_vel (isUnit_iff_ne_zero.mpr k.frame.regular), neg_dotProduct]

variable [ArcTheory]

theorem centered : o.centered t := by
  have b := ((HasDifZ.id (x := t) (v := 1)).pair (.const (0 : Vec2 K))).comp k.hol
  simp only [k.mark] at b
  have vel := b.difZ.symm.trans k.jet.difZ
  refine ⟨by rw [k.mark, k.pos], ?_, fun i => ?_⟩
  · rw [Screen.pace, (k.roll _).difZ, k.factor, k.weight]
    kring +merge
  · rw [Screen.crossForm, Screen.pull, k.metric, k.mark, Screen.axis, k.trans k.hol, vel, k.orth,
      axes_annihilate k.lid_ne, neg_zero, mul_zero]

variable [Theory] {h : ℝ} {w : Scale} (ready : o.Ready h w (o.time t))
include ready

theorem vel_eq : o.L (o.time t) = lam • vel g (sail g z t) := by
  have a : HolAt o.d.ride (o.ℓ, o.time t) := by
    simpa only [Guide.report, sub_add_cancel] using
      ready.guide.ride_fair.holAt.fst.add (.const (o.d.Z (o.ℓ, o.time t), 0))
  have d := (a.hasDifZ (0, 1)).fst
  rw [ready.guide.ride_time, k.metric, k.ride] at d
  refine d.difZ.trans ?_
  simp only [ham, vel, rescale, Matrix.mulVec_smul, smul_neg]

theorem orthogonal (v : K4) (hv : (sail g z t).2 ⬝ᵥ v = 0) :
    bil (o.g (o.time t)) (o.L (o.time t)) v = 0 := by
  rw [k.vel_eq ready, Shaft.g, k.metric, k.pos, bil, smul_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, k.frame.symm.eq, dotProduct_comm, ← bil, k.orth, hv, neg_zero, smul_zero]

variable [ScreenTheory] (place : o.Placed t)
include place

theorem project (v : K4) (hv : bil (o.g (o.time t)) (o.L (o.time t)) v = 0) :
    o.project t v = coords s g (sail g z t) v := by
  obtain ⟨c, a⟩ := (place.facts ready).decompose v hv
  rw [k.trans k.hol, k.vel_eq ready, smul_smul] at a
  exact (coords_axis k.frame _ _).symm.trans (congrArg (coords s g (sail g z t)) a.symm)

end Seat

def Printed (s : K) (g : Background K) (z : Phase K) (o : Screen) (t : K) : Prop :=
  (∀ v, (sail g z t).2 ⬝ᵥ v = 0 → o.project t v = coords s g (sail g z t) v) ∧
  o.xu t = coords s g (sail g z t) (o.U (o.time t)).1 ∧
  o.xn t = coords s g (sail g z t) (o.N (o.time t)).1 ∧
  o.xv t = coords s g (sail g z t) (o.V (o.time t)).1

variable [ArcTheory] [Theory]

theorem Seat.printed [ScreenTheory] {lam t : K} {o : Screen} {h : ℝ} {w : Scale}
    (k : Seat s g z lam o t) (r : o.Ready h w (o.time t)) (p : o.Placed t) :
    Printed s g z o t :=
  ⟨fun v hv => k.project r p v (k.orthogonal r v hv),
    k.project r p _ r.frame.orth_u, k.project r p _ r.frame.orth_n,
    k.project r p _ r.frame.orth_v⟩

-- Readiness persists locally, by safe perturbations at the prefixes
-- (the same disc-change argument at each).

omit [ArcTheory] in
theorem ready_near {a : Shaft} {h : ℝ} {w : Scale} {t : K} (k : a.Ready h w t) :
    ∀ᶠ v in nhdsZ t, a.Ready h w v := by
  refine (eventually_high_nhdsZ (100 * h)).mono fun v hv => ?_
  let z := a.d.start a.ℓ (a.d.j a.ℓ)
  have d : (z, v) ∈ disc (100 * h) (z, t) :=
    High.pair (show High _ (z - z) by rw [sub_self]; exact .zero) hv
  refine ⟨⟨k.guide.wide, k.guide.margin, (k.guide.safe.perturb.2 _ d).1, ?_⟩, k.fringe, k.axes⟩
  intro u hu x hx
  have p : High h (a.d.Z (a.ℓ, v * u) - a.d.Z (a.ℓ, t * u)) :=
    ((k.guide.safe.subtime hu).perturb.2 _ (scale_disc d hu)).2.fst
  apply k.guide.symm u hu
  change High h (x - a.d.Z (a.ℓ, t * u))
  rw [← sub_add_sub_cancel x (a.d.Z (a.ℓ, v * u))]
  exact High.add hx p

end

section

variable [Zoom] {s : K} {g : Background K} {z : Phase K} {lam t : K} {o : Screen}

def row (t : K) : Set Box := (fun u => (u, 0)) '' span t

theorem Boxed.smooth_probe [GenericTheory] [ArcTheory] [ElemTheory]
    (k : Boxed s g z lam o) (p : Medium g)
    (f : SmoothZ (endpoint g) (path z t))
    (fr : ∀ u ∈ span t, Frame s g (sail g z u) ∧ lid s g (sail g z u) ≠ 0) :
    SmoothZ o.probe (row t) := by
  have b : CompactZ (row t) :=
    (compact_span t).image (SmoothZ.id'.pair (.const _)).liftsOn
  have m : MapsTo Prod.fst (row t) (span t) := by rintro _ ⟨_, a, rfl⟩; exact a
  have x : SmoothZ (fun q => sail g z q.1) (row t) :=
    f.comp ((SmoothZ.const z).pair SmoothZ.id'.fst) b (fun _ a => path_span z t (m a))
  have h := p.orbitals (s := s) x b (fun _ a => frame_band (fr _ (m a)).1)
    (fun _ a => frame_speed (fr _ (m a)).1)
  have y : SmoothZ (fun q => q.2) (row t) := SmoothZ.id'.snd
  have e := (((SmoothZ.const (K.sqrt 3)).mul (y.apply 0)).smul h.d_s).add
    ((y.apply 1).smul (h.R_s.smul (smooth_cross h.d_s h.star_s)))
  have n := h.R_s.smul h.star_s
  have v := smooth_sp x.snd
  have c := (smooth_dot v e).div (smooth_dot v n) b (fun _ a => (fr _ (m a)).2)
  have emb : SmoothZ o.embed (row t) := by
    simp only [k.embed, axes_write]
    exact x.fst.add (smooth_tx (.const _) (e.sub (c.smul n)))
  unfold Screen.probe
  rw [k.weight, k.metric]
  refine emb.pair (.pair (.const _) (p.smooth.comp emb b ?_))
  rintro _ ⟨_, a, rfl⟩
  rw [k.mark]
  exact frame_band (fr _ a).1

theorem Boxed.carries [GenericTheory] (k : Boxed s g z lam o)
    (a : ∀ u ∈ span t, o.Placed u) (b : SmoothZ o.probe (row t)) :
    o.carries (span t) := by
  obtain ⟨r, h⟩ := b
  refine ⟨a, ?_, r, h.1.mono ?_, fun _ hu => h.2 _ ⟨_, hu, rfl⟩⟩
  · rw [k.time]
    exact (smooth_divc .id' _).liftsOn
  · rintro _ ⟨u, hu, x⟩
    exact ⟨_, ⟨_, hu, rfl⟩, x⟩

end

/-!
## The reference screen

Schwarzschild round orbit. Axis 0 radial and axis 1 lateral, both
of norm 1 under 1/9 times the metric. Here even off-axis the cross
form vanishes.
-/

section

variable [Zoom]

def switch : Mat2 K := !![1, 0; 0, -1]

def stroke : Box := (1, 0)

structure Board where
  d : KV 3
  e : KV 3

namespace Board

def hi (x : Box) := 3 + K.sqrt 3 * x.2 0

def we (x : Box) := 3 * x.2 1

def quad (x : Box) := hi x^2 + we x^2

def score (x : Box) := 1 / 9 * (-27 + hi x^2 + 54 / K.sqrt (quad x))

variable (b : Board)

def D (t : K) := K.cos t • b.d + K.sin t • b.e

def E (t : K) := -K.sin t • b.d + K.cos t • b.e

def F := cross b.d b.e

def board (x : Box) : K4 :=
  ktx (K.sqrt 27 * x.1) (hi x • b.D x.1 + we x • b.F)

def pull (x u v : Box) : K :=
  1 / 9 * bil (schwarz (b.board x)) (difZ b.board x u) (difZ b.board x v)

theorem edge (t : K) : cross (b.D t) (b.E t) = b.F := by
  rw [D, E, cross_linear, F]
  rw [show K.cos t * K.cos t - K.sin t * -K.sin t = 1 by
    kring [K.sin_sq_add_cos_sq t], one_smul]

theorem fd (t : K) : b.F ⬝ᵥ b.D t = 0 := by rw [← b.edge t, cross_dot₁]

theorem df (t : K) : b.D t ⬝ᵥ b.F = 0 := (dotProduct_comm ..).trans (b.fd t)

theorem fe (t : K) : b.F ⬝ᵥ b.E t = 0 := by rw [← b.edge t, cross_dot₂]

theorem quad_center (t : K) : quad (t, 0) = 9 := by norm_num [quad, hi, we]

theorem sqrt9 : (K.sqrt 9 : K) = 3 := by rw [show (9 : K) = 3^2 by norm_num, K.sqrt_sq (by norm_num)]

structure Good : Prop where
  basis : Duo b.d b.e

namespace Good

variable {b} (k : b.Good)
include k

theorem duo (t : K) : Duo (b.D t) (b.E t) := k.basis.travel _

theorem ff : b.F ⬝ᵥ b.F = 1 := k.basis.ff

theorem rad (x : Box) : srad (b.board x) = K.sqrt (quad x) := by
  simp only [board, srad, ksp_ktx, quad, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, b.df, b.fd, k.ff, (k.duo _).dd]
  apply congrArg; kring +merge

theorem center (t : K) : srad (b.board (t, 0)) = 3 := by rw [k.rad, quad_center, sqrt9]

end Good

variable [ElemTheory]

open scoped Calc

theorem ink (x v : Box) :
    HasDifZ (fun y : Box => b.D y.1) x v (v.1 • b.E x.1) := by
  unfold D E
  zdiff
  kmodule K

theorem stroke_dif (x : Box) :
    difZ b.board x stroke = ktx (K.sqrt 27) (hi x • b.E x.1) := by
  unfold board hi we
  apply HasDifZ.difZ
  zdiff [b.ink x stroke]
  simp [stroke]

theorem axis_dif (x : Box) (v : Vec2 K) :
    difZ b.board x (0, v) =
      ktx 0 ((K.sqrt 3 * v 0) • b.D x.1 + (3 * v 1) • b.F) := by
  unfold board hi we
  apply HasDifZ.difZ
  zdiff [b.ink x (0, v)]
  simp

omit [ElemTheory] in
theorem contraction (x : K4) (u v : K4) :
    bil (schwarz x) u v =
      ksp u ⬝ᵥ ksp v + (-1 + 2 / srad x) * u 0 * v 0 +
      2 / (srad x - 2) * (dr x ⬝ᵥ u) * (dr x ⬝ᵥ v) := by
  simp only [bil, schwarz, KerrK.square, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, dyad_apply, dotProduct_sub, dotProduct_add,
    dotProduct_smul, dotProduct_comm u (dr x), dotProduct_comm u dt, dt_dot]
  rw [dot_space u v]; kring +merge

namespace Good

variable {b} (k : b.Good)
include k

theorem radial_zero (x : Box) : dr (b.board x) ⬝ᵥ difZ b.board x stroke = 0 := by
  rw [b.stroke_dif, dr_dot, ksp_ktx, sdir, board, ksp_ktx]
  simp only [smul_dotProduct, add_dotProduct, dotProduct_smul, (k.duo _).de, b.fe,
    smul_zero, add_zero]

theorem null_score (x : Box) : b.pull x stroke stroke = score x := by
  rw [pull, contraction, k.radial_zero, b.stroke_dif, ktx_zero, ksp_ktx,
    smul_dotProduct, dotProduct_smul, (k.duo _).ee, k.rad, score]
  kring +merge [sqrt27_sq]

theorem cross_zero (x : Box) (i : Fin 2) : b.pull x (Screen.axis i) stroke = 0 := by
  rw [pull, contraction, k.radial_zero, b.stroke_dif, Screen.axis, b.axis_dif,
    ksp_ktx, ksp_ktx, ktx_zero]
  simp only [add_dotProduct, dotProduct_smul, smul_dotProduct, (k.duo _).de, b.fe]
  kring +merge

theorem bil_center (t : K) (u v : Vec2 K) :
    b.pull (t, 0) (0, u) (0, v) = u ⬝ᵥ v := by
  have d : sdir (b.board (t, 0)) = b.D t := by
    rw [sdir, k.center, board, ksp_ktx]
    simp only [hi, we, Pi.zero_apply, mul_zero, zero_smul, add_zero]
    exact inv_smul_smul₀ (by norm_num) _
  rw [pull, contraction, k.center, b.axis_dif, b.axis_dif]
  simp only [ktx_zero, dr_dot, d, ksp_ktx, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, (k.duo _).dd, b.fd, b.df, k.ff]
  rw [dotProduct, Fin.sum_univ_two]
  kring +merge [K.sq_sqrt (by norm_num : (0 : K) ≤ 3)]

theorem metric (t : K) (i j : Fin 2) :
    b.pull (t, 0) (Screen.axis i) (Screen.axis j) = (1 : Mat2 K) i j := by
  rw [Screen.axis, Screen.axis, k.bil_center]
  simp [Matrix.one_apply, Pi.single_apply, @eq_comm _ j i]

end Good

/-- First derivative. In (hi, we), row is
1/9 times (2 hi − 54 hi / r³, -54 we / r³). -/
def scoreSlope (v : Box) (x : Box) : K :=
  let u := K.sqrt 3 * v.2 0
  let w := 3 * v.2 1
  1 / 9 * (2 * hi x * u -
    54 * (hi x * u + we x * w) / (K.sqrt (quad x))^3)

variable {x : Box} (n : 0 < quad x)

omit [ElemTheory] in
theorem dif_hi (x v : Box) : HasDifZ hi x v (K.sqrt 3 * v.2 0) := by
  unfold hi; zdiff; kring +merge

omit [ElemTheory] in
theorem dif_we (x v : Box) : HasDifZ we x v (3 * v.2 1) := by
  unfold we; zdiff; kring +merge

include n

theorem dif_len (v : Box) :
    HasDifZ (fun y => K.sqrt (quad y)) x v
      ((hi x * (K.sqrt 3 * v.2 0) + we x * (3 * v.2 1)) / K.sqrt (quad x)) := by
  unfold quad
  zdiff [dif_hi x v, dif_we x v]
  · simp only [Nat.reduceSubDiff]; kring +merge
  · exact n

theorem slope (v : Box) : difZ score x v = scoreSlope v x := by
  have r := (K.sqrt_pos.mpr n).ne'
  unfold score
  apply HasDifZ.difZ
  zdiff [dif_hi x v, dif_len n v]
  · simp only [scoreSlope, Nat.reduceSubDiff]
    kring +merge [r]
  · exact r

theorem hol_score [ArcTheory] : HolAt score x := by
  unfold score quad hi we
  zdiff
  · exact n.ne'
  · exact (K.sqrt_pos.mpr n).ne'

omit n

omit [ElemTheory] in
theorem quad_pos (t : K) : 0 < quad (t, 0) := by rw [quad_center]; norm_num

theorem slope2 (t : K) (v w : Box) :
    HasDifZ (scoreSlope v) (t, 0) w (2 * (v.2 0 * w.2 0 - v.2 1 * w.2 1)) := by
  unfold scoreSlope; dsimp only
  zdiff [dif_hi (t, 0) w, dif_we (t, 0) w, dif_len (quad_pos t) w]
  · simp only [hi, we, Pi.zero_apply, quad_center, sqrt9, Nat.reduceSubDiff]
    kring +merge [K.sq_sqrt (by norm_num : (0 : K) ≤ 3)]
  · rw [quad_center, sqrt9]; norm_num

theorem second [ArcTheory] (t : K) (i j : Fin 2) :
    difZ (fun x => difZ score x (Screen.axis i)) (t, 0) (Screen.axis j) =
      2 * switch i j := by
  have h : HolAt quad (t, 0) := by unfold quad hi we; zdiff
  have a : ∀ᶠ x in nhdsZ (t, 0), 0 < quad x := h.contAtZ.tendsto.eventually (near_pos (quad_pos t))
  refine (difZ_congr (g := scoreSlope (Screen.axis i)) (a.mono fun _ hx => slope hx _) _).trans
    ((slope2 t _ _).difZ.trans ?_)
  fin_cases i <;> fin_cases j <;> norm_num [Screen.axis, Pi.single_apply, switch]

end Board

end

/-!
## Screen embedding comparison

Use jets on the box with at most one time direction. Such a jet
can also test transverse derivatives of the embedding velocity.
-/

section

variable [Overcast]

abbrev Point := [Drop] → Box

inductive Stencil : ℕ → List Point → Prop where
  | nil (n) : Stencil n []
  | edge {n d} : Stencil n d → ∀ i, Stencil n ((fun [Drop] => Screen.axis i) :: d)
  | tick {n d} : Stencil n d → Stencil (n + 1) ((fun [Drop] => stroke) :: d)

def page (t : HK) (d : List Point) : Spot Box := ⟨(t, 0), d⟩

variable {d : List Point} {t : HK} {n : ℕ}

theorem Stencil.up (h : Stencil n d) : Stencil (n + 1) d := by
  induction h with
  | nil => exact .nil _
  | edge _ i ih => exact ih.edge i
  | tick _ ih => exact ih.tick

theorem Stencil.cheap [GenericTheory] [ArcTheory] (h : Stencil n d) : Cheap (page t d) 1 := by
  induction h with
  | nil => simp [Cheap, page]
  | edge _ i ih =>
    refine (cheap_plus (w := page t _) (u := Screen.axis i)).mpr ⟨?_, ih⟩
    exact (Like.zero.pair (Like.single (w := page t []) (s := 1) i)).fstT.bound
  | tick _ ih =>
    refine (cheap_plus (w := page t _) (u := stroke)).mpr ⟨?_, ih⟩
    unfold stroke; cost +size []

variable [GenericTheory] [ArcTheory]
variable {A : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    {f g : [Drop] → K → A} {r : HK}

theorem Like.spread (k : Like (pulse t n) r f g) (h : Stencil n d) :
    Like (page t d) r (fun p => f p.1) (fun p => g p.1) := by
  refine Like.pull (φ := Prod.fst) (φ' := Prod.fst) (f := f) (g := g)
    (fun _ => HolAt.id.fst) (fun _ _ => HasDifZ.id.fst) ?_
  induction h generalizing f g with
  | nil => exact ⟨k.fstT.pt, k.sndT.pt, k.diff.pt⟩
  | @edge n d _ _ ih =>
    refine (like_plus (w := (page t d).map Prod.fst Prod.fst) (v := 0)).mpr ⟨ih k, ?_⟩
    simp only [difZ_dir_zero]; exact Like.zero
  | @tick n d _ ih =>
    obtain ⟨p, q⟩ := (like_plus (w := pulse t n) (v := 1)).mp k
    exact (like_plus (v := 1)).mpr ⟨ih p, ih q⟩

theorem Stencil.y (h : Stencil n d) : Tame (page t d) (fun p => p.2) := by
  simpa only [page, Prod.snd_sub, sub_zero] using h.cheap (t := t) |>.flex.delta.snd

end

def template [Zoom] (s : K) (g : Background K) (z : Phase K) : Board :=
  ⟨sdir z.1, star s g z⟩

def offset [Zoom] (z : Phase K) : K4 := ktx (z.1 0) 0

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}
    {r lam : HK} {o : [Drop] → Screen}

local notation "b₀" => template s g z
local notation "P[" u "]" => sail g z u

structure Print (m s E : HK) (g : [Drop] → Background K) (z : [Drop] → Phase K)
    (t r : HK) : Prop extends Trip m s E g z t where
  still : Still s g (watch (staticSpot z) t 1) r
  first : Grade 1 (sail g z t).1 1 r (g - schwarz)
  second : Grade 2 (sail g z t).1 1 (r * levy m s g z t 1) (g - schwarz)

section

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

theorem Trip.draft (p : Trip m s E g z t) : Print m s E g z t (m^997) :=
  ⟨p, still p.match1 (by cost [p.s0]) (by cost [p.m0]) (by cost [p.m0]),
    p.there.schwarz1.mono (by cost [p.m0]),
    p.there.to_schwarz ((p.there.spike (by decide)).mono
      (by cost [p.levy_hail p.actual_gap, p.m0])) (by cost [p.levy_one, p.s0])⟩

theorem HighTrip.pure_draft (p : HighTrip m s E g z t) : Print m s E g z t s :=
  ⟨p.toTrip, p.still_polar, p.there.polar_sch p.high (by decide),
    (p.there.polar_sch p.high le_rfl).mono (by cost [p.levy_one])⟩

end

namespace Print

variable (p : Print m s E g z t r)
include p

variable [GenericTheory] [ArcTheory] [ElemTheory]

theorem good : Fell (b₀).Good :=
  (p.pilot 1).basis.self.mono fun e => ⟨e⟩

theorem headings :
    Like (pulse t 1) r (fun u => (flight s g z u).d) (b₀).D ∧
    Like (pulse t 1) r (fun u => (flight s g z u).u) (b₀).E := by
  let w := pulse t 1
  let a := p.pilot 1
  have e : Like w r (elapsed s g z) (fun u => u) :=
    ((a.elapsed_like (clock_tame p.time 1)).slice.mono p.still.pays)
  have h : Like w r (fun _ => s) (fun _ => 0) :=
    ((Split.self p.sm.bound).constant p.sm.bound).mono p.still.pays
  have o := h.third.mul e
  have d := a.dir.slice.like r
  have v := a.heading.slice.like r
  refine ⟨(o.rotate ((e.trig.1.smul d).add (e.trig.2.smul v))).congrRight ?_,
    (o.rotate ((e.trig.2.neg.smul d).add (e.trig.1.smul v))).congrRight ?_⟩
  all_goals intro _ _; rw [zero_div, zero_mul, turn_zero]; rfl

omit [GenericTheory] [ElemTheory] in
theorem radial :
    Like (pulse t 1) r (fun u => srad P[u].1) (fun _ => 3) :=
  p.still.rad.slice

theorem along :
    Like (pulse t 1) r (fun u => sdir P[u].1) (b₀).D :=
  p.still.dir.slice.trans p.headings.1

theorem starred :
    Like (pulse t 1) r (fun u => star s g P[u]) (b₀).E :=
  p.still.star_like.slice.trans p.headings.2

theorem momentum :
    Like (pulse t 1) r (fun u => ksp P[u].2) (fun u => (-3 : K) • (b₀).E u) :=
  (p.still.p.sp.slice.congrRight (fun _ => ksp_ktx ..)).trans
    (Like.three.neg.smul p.headings.2)

theorem tall :
    Like (pulse t 1) r (fun u => lid s g P[u]) (fun _ => -9) := by
  refine (p.momentum.dot (p.radial.smul p.starred)).congr (.of_forall fun _ => rfl) ?_
  rainof [p.good]
  intro _ k
  refine Filter.Eventually.of_forall fun u => ?_
  dsimp only
  rw [smul_dotProduct, dotProduct_smul, (k.duo _).ee]
  norm_num

theorem high : 1 ≲ᶜ lid s g P[t] := by
  have h : lid s g P[t] - -9 ≲ᶜ r := p.tall.diff.val
  cost [h, p.still.sm]

theorem lid_ne : Fell (lid s g P[t] ≠ 0) := by cost [p.high]

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

theorem position :
    Like (pulse t 1) r (fun u => P[u].1 - offset z)
      (fun u => ktx (K.sqrt 27 * u) ((3 : K) • (b₀).D u)) := by
  have e := ((p.tour.from_match p.match0).elapsed (by cost [p.s0])).slice.mono p.still.pays
  refine ((Like.sqrt27.mul e).tx (p.radial.smul p.along)).congr ?_ (.of_forall fun _ => rfl)
  hereof [p.radial.fstT.nz (band_rad p.there.band)]
  intro _ u n
  rw [tau, mul_sub, t_zero, t_zero, ← space_d n, offset]
  refine ktx_ext ?_ ?_
  · rfl
  · rw [ksp_ktx, ksp_sub, ksp_ktx, sub_zero]

theorem image {d : List Point} (h : Stencil 1 d) (k : Fell (Boxed s g z lam o)) :
    Like (page t d) r (fun x => o.embed x - offset z) (b₀).board := by
  have D := p.along.spread h
  have U := p.starred.spread h
  have R := p.radial.spread h
  have Y := (h.y (t := t)).like r
  have a := ((Like.sqrt3.mul (Y.apply 0)).smul D).add
    ((Y.apply 1).smul (R.smul (D.cross3 U)))
  have c := ((p.momentum.spread h).dot a).div (p.tall.spread h) p.high (by cost [])
  refine ((p.position.spread h).add (Like.zero.tx (a.sub (c.smul (R.smul U))))).congr ?_ ?_
  · rainof [k]
    intro _ a
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [a.embed, axes_write]
    exact sub_add_eq_add_sub _ _ _
  · rainof [p.good]
    intro _ q
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Board.board, Board.hi, Board.we, dotProduct_add, smul_dotProduct, dotProduct_smul,
      cross₂_dot, (q.duo _).ed, smul_zero, add_zero, zero_div, zero_smul, sub_zero, ←ktx_add]
    rw [(b₀).edge]
    exact congrArg _ (by kmodule K)

variable (k : Fell (Boxed s g z lam o))
include k
variable {d : List Point} {v u : Point}

theorem flex (h : Stencil 1 d) : Flex (page t d) 1 o.embed := by
  simpa only [Flex, sub_sub_sub_cancel_right] using (p.image h k).fstT.flex

theorem nib (h : Stencil 1 ((@v) :: d)) :
    Like (page t d) r (fun x => difZ o.embed x v) (fun x => difZ (b₀).board x v) := by
  have f := (p.flex k h).hol
  refine (Like.dif (w := page t d) (v := v) (p.image h k)).congr ?_ (.of_forall fun _ => rfl)
  rainof [f]
  intro _ a
  refine a.eventually.mono fun x b => ?_
  dsimp only
  rw [b.difZ_sub (.const _), difZ_const, sub_zero]

theorem view (h : Stencil 1 d) : View (page t d) r o.embed (b₀).board where
  here := (k.mono (fun e => e.mark t) |>.and p.there.band).mono fun e => e.1.symm ▸ e.2
  there := p.good.mono fun e => by
    change |srad ((b₀).board (t, 0)) - 3| ≤ 0.01
    rw [e.center]; norm_num
  sp := by
    simpa only [offset, ksp_sub, ksp_ktx, sub_zero] using (p.image h k).sp

/-- Comparison of pulled-back forms. The second-jet error is not
necessarily tame; keep the metric spike term separate and use
linearity there. -/
theorem pull {w : HK} (h : Stencil 1 d)
    (h₁ : Stencil 1 ((@u) :: d)) (h₂ : Stencil 1 ((@v) :: d))
    (price : r ≲ᶜ w) (num : d.length ≤ 2)
    (paid : d.length = 2 → r * levy m s g z t 1 ≲ᶜ w) :
    Tiny (page t d) w (fun x => o.pull x u v - (b₀).pull x u v) := by
  have a := p.nib k h₁
  have b := p.nib k h₂
  have basic := a.dot ((p.view k h).black.mv b)
  have err : Tiny (page t d) w (fun x => (g - schwarz) (o.embed x)) := by
    refine (p.flex k h).post (by cost []) (fun j hj => ?_)
    have base : Grade j P[t].1 1 w (g - schwarz) := by
      change j ≤ d.length at hj
      match j with
      | 0 => exact p.there.schwarz0.mono (p.still.pays.trans price)
      | 1 => exact p.first.mono price
      | 2 => exact p.second.mono (paid (by omega))
      | _ + 3 => omega
    refine ⟨(k.and base.hol).mono (fun e => (e.1.mark t).symm ▸ e.2), fun v hv => ?_⟩
    refine CBound.trans (.of_le ?_) (base.test v hv)
    rainof [k]
    intro _ f; exact le_of_eq (by rw [← f.mark]; rfl)
  have spike := err.bil a.fstT b.fstT
  refine ((Tiny.constK (1 / 9) (by cost [])).smulL
    (spike.add (basic.diff.mono price))).congr ?_
  rainof [k]
  intro _ e
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.sub_apply, Matrix.sub_mulVec, dotProduct_sub, Screen.pull, Board.pull,
    e.weight, e.metric, bil]
  kring +merge

theorem metric : Like (pulse t 1) r o.A (fun _ => 1) := by
  have m1 : Tame (pulse t 1) (fun _ => (1 : Mat2 K)) := (Like.idmat (s := r)).fstT
  have diff : Tiny (pulse t 1) r (fun u => o.A u - 1) := by
    refine Tiny.pi fun i => Tiny.pi fun j => ?_
    have st := Stencil.tick (.nil 0)
    have x := p.pull k st (st.edge i) (st.edge j) (.refl r) (by simp) (by simp)
    refine (Tiny.pull (A := Box) (i := pulse t 1) (φ := fun u => (u, 0)) (φ' := fun v => (v, 0))
      (fun _ => .pair .id (.const _)) (fun _ _ => .pair .id (.const _)) x).congr ?_
    rainof [p.good]
    intro _ e
    refine Filter.Eventually.of_forall fun u => ?_
    dsimp only; rw [e.metric]; rfl
  refine ⟨?_, m1, diff⟩
  simpa only [sub_add_cancel] using (diff.mono p.still.sm.bound).add m1

theorem determinant : 1 ≲ᶜ (o.A t).det := by
  have h : (o.A t).det - (1 : Mat2 K).det ≲ᶜ r := (p.metric k).det.diff.val
  simp only [Matrix.det_one] at h
  cost [h, p.still.sm]

theorem det_ne : Fell ((o.A t).det ≠ 0) := by cost [p.determinant k]

theorem inverse : size ((o.A t)⁻¹ - 1) ≲ᶜ r := by
  have a := (p.metric k).mi (p.determinant k) (by simp only [Matrix.det_one]; cost [])
  simpa only [pulse, inv_one] using a.diff.bound

theorem rate : size (difZ o.A t 1) ≲ᶜ r := by
  have a := ((p.metric k).dif (w := pulse t 0) (v := 1)).diff.bound
  simpa only [pulse, difZ_const, sub_zero] using a

theorem cross_cost : size (o.D t) ≲ᶜ r := by
  refine Tiny.bound (w := pulse t 0) (f := fun _ => o.D t) (Tiny.pi fun i => Tiny.pi fun j => ?_)
  let st := (Stencil.nil 0).edge j
  have x : Tiny ((Spot.atPt (t, 0)).plus (Screen.axis j)) r (o.crossForm i) := by
    refine (p.pull k st.up (st.up.edge i) st.tick (.refl r) (by simp) (by simp)).congr ?_
    rainof [p.good]
    intro _ e
    refine Filter.Eventually.of_forall fun u => ?_
    dsimp only; rw [e.cross_zero, sub_zero]; rfl
  exact Tiny.const x.dif.bound

theorem curvature : size (o.R t - switch) ≲ᶜ r * levy m s g z t 1 := by
  let w : HK := r * levy m s g z t 1
  have pay : r ≲ᶜ w := by unfold w; cost [p.levy_one]
  let f : [Drop] → Box → K := fun x => o.nullForm x - Board.score x
  refine Tiny.bound (w := pulse t 0) (f := fun _ => o.R t - switch)
    (Tiny.pi fun i => Tiny.pi fun j => Tiny.const ?_)
  let st := ((Stencil.nil 0).edge j).edge i
  have x : Tiny (((Spot.atPt (t, 0)).plus (Screen.axis j)).plus (Screen.axis i)) w f := by
    refine (p.pull k st.up st.tick st.tick pay le_rfl (fun _ => .refl _)).congr ?_
    rainof [p.good]
    intro _ e
    refine Filter.Eventually.of_forall fun u => ?_
    dsimp only; rw [e.null_score]; rfl
  let c : HK := iterZ 2 f (t, 0) ![Screen.axis j, Screen.axis i]
  have h : c ≲ᶜ w := by
    simp only [c, iterZ_two]
    exact x.dif.dif.val
  have e : Fell ((o.R t - switch) i j = c / 2) := by
    rainof [x.hol]
    intro _ y
    change HolAt f (t, 0) at y
    have a := y.iterZ_add (Board.hol_score (Board.quad_pos t)) 2 ![Screen.axis j, Screen.axis i]
    change _ = c + _ at a
    simp only [f, sub_add_cancel, iterZ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Board.second] at a
    simp only [Screen.R, Matrix.sub_apply, Matrix.of_apply, a]
    kring +merge
  simp only [Cart.size_k]
  unfold w at h
  cost [h, e]

end Print

namespace Trip

variable (p : Trip m s E g z t)
include p

theorem near {Q : [Drop] → K → Prop} (h : ∀ u : HK, Trip m s E g z u → Fell (Q u)) :
    Fell (∀ᶠ u in nhdsZ t, Q u) := by
  have a : Fell (∀ u, |u - t| ≤ |1| → Q u) := by
    drip u hu
    exact h u ⟨p.toSpring, by cost [hu, p.time]⟩
  rainof [a]
  intro _ e
  obtain ⟨c, b⟩ := exists_low (one_ne_zero (α := K))
  exact (eventually_high_nhdsZ c).mono fun _ hy => e _ (hy.abs_lt b).le

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]
variable (k : Fell (Boxed s g z lam o))
include k

theorem seat : Fell (Seat s g z lam o t) := by
  rainof [k, p.frame, p.draft.lid_ne, (p.draft.flex k (.nil _)).hol, p.safe]
  rintro _ e f n h ⟨_, a⟩
  refine ⟨e, f, n, h, (safe_dif a (b := (z, t))).fst, ?_⟩
  simp only [e.time, Guide.ride, Guide.run, e.metric, e.start]
  exact (a.reach.scale e.nz).2

theorem placed : Fell (o.Placed t) := by
  have n : Fell (∀ᶠ u in nhdsZ t, o.centered u) :=
    p.near fun _ q => (q.seat k).mono fun a => a.centered
  rainof [p.seat k, p.draft.det_ne k, n]
  exact fun a d n => ⟨a.roll_hol _, a.hol, a.weight_hol _, n, a.factor_ne, d⟩

theorem printed_near [ScreenTheory] {h : [Drop] → ℝ} {w : [Drop] → Scale}
    (ready : Fell (o.Ready h w (o.time t))) :
    Fell (∀ᶠ u in nhdsZ t, Printed s g z o u) := by
  have a : Fell (∀ᶠ u in nhdsZ t, o.Ready h w (o.time u) → Printed s g z o u) :=
    p.near fun _ q => ((q.seat k).and (q.placed k)).mono fun e r => e.1.printed r e.2
  rainof [a, k, ready]
  intro _ x y r
  exact (((y.roll_hol _).contAtZ.tendsto.eventually (ready_near r)).and x).mono fun _ q => q.2 q.1

theorem carries : Fell (o.carries (span t)) := by
  have a : Fell (∀ u ∈ span t, o.Placed u ∧ Seat s g z lam o u) := by
    simp only [span_eq, forall_mem_image]
    drip u hu
    exact ((p.part hu).placed k).and ((p.part hu).seat k)
  rainof [a, k, p.medium, p.actual.field]
  intro _ h e b f
  exact e.carries (fun u hu => (h u hu).1)
    (e.smooth_probe b f (fun u hu => ⟨(h u hu).2.frame, (h u hu).2.lid_ne⟩))

end Trip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof
