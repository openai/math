module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heng
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEmber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.FavorPlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.PegRide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.VBrace

/-!
# Wall kinematics

* The canticle: measuring axial inclinations.
* Reading signals from launched wall pencils; some clearance helpers.
* The scanner test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Pole.VBrace ZoomCalc.Brace KArith

/-!
## Measuring the axial inclination of wall rays

* Express the physical ratio of momenta, or `peg` in `Heng`, in terms of
  the axial pitch `Merlin.axial` seen in chart coordinates. The signs
  match between hemispheres since we reverse both time and azimuth.
* `Signal`: pointwise single chart data and control. This lets us also
  test tiles at rays or other velocities. The difference in behavior
  between layers (different `peg`) can give a robust criterion, via
  `Test`. Between wall charts we can use the direct angle estimate.
-/

section
namespace Canticle

open Ultra ZoomCalc
open ZoomCalc.Cart ZoomCalc.BigZ Heng AxK
open Set Course Merlin
open scoped Matrix

variable [Zoom]

variable {s p : K} {e : Bool} {x v : Pt K} {q k : State K}
variable {g : Geod.Mat4 K}

open Pole (bitSign dot4)

theorem restore (e) (z : K) : bitSign e * (bitSign e * z) = z := by
  cases e <;> simp [bitSign]

theorem signs (e) : |(bitSign e : K)| = 1 := by cases e <;> simp [bitSign]

/-- Smallness hierarchy. -/
structure Range (s p : K) : Prop where
  seed : Brace.Initial 100 p
  pos : 0 < s
  tiny : s ≤ p^30
  real : ExactPrice 0 p

theorem Range.range (a : Range s p) : s ∈ Ioc 0 1 :=
  ⟨a.pos, by brace [a.tiny] a.seed⟩

/-- Physical and chart coordinates. -/
structure Site (s p : K) (e : Bool) (x : Pt K) (q : State K) : Prop
    extends Range s p where
  posn : x = flip e (cart s q)
  radial : q.2.2 ∈ Icc 0.10 0.22
  unit : Address.Spherical q
  vertical : 0.39 ≤ q.2.1 2

namespace Site

variable (l : Site s p e x q)
include l

theorem rad : 3 + s * q.2.2 ∈ Icc 3 4 := by brace [l.range, l.radial]

theorem hemisphere : 1 ≤ bitSign e * x 3 := by
  rw [l.posn]
  have h : 1 ≤ (3+s*q.2.2) * q.2.1 2 := by brace [l.rad, l.vertical]
  cases e
  · rw [show bitSign false = (1 : K) from rfl, one_mul]
    exact h
  · change 1 ≤ (-1) * - (cart s q 3)
    rw [neg_mul_neg, one_mul]
    exact h

theorem unique {b : Bool} (h : 0 < bitSign b * x 3) : b = e := by
  have i := l.hemisphere
  cases e <;> cases b <;> try rfl
  all_goals simp [bitSign] at i h; exfalso; karith [i, h]

variable [AxK.Theory]

theorem radius : srad x = 3 + s * q.2.2 := by
  rw [l.posn, l.unit.srad_cart (s := s) (by karith [l.rad.1])]

theorem bound : |srad x - 3| ≤ s := by
  rw [l.radius, add_sub_cancel_left, abs_mul, abs_of_pos l.pos]
  exact mul_le_of_le_one_right l.pos.le (by brace [l.radial])

theorem find : q = Address.frame s e x := by
  rw [l.posn, l.unit.frame_cart l.pos.ne' (by karith [l.rad.1])]

end Site

/-- Physical and state velocities. -/
structure Lift (s p : K) (e : Bool) (x : Pt K) (q : State K) (v : Pt K) (k : State K) :
    Prop extends Site s p e x q where
  tangent : q.2.1 ⬝ᵥ k.2.1 = 0
  lift : v = flip e (packVar s q k)

theorem spherical (e) (x v : Pt K) :
    ksp (flip e x) ⬝ᵥ ksp (flip e v) = ksp x ⬝ᵥ ksp v := by
  cases e
  · rfl
  · simp [Pole.Sizes.dot3, ksp_apply, flip]

def wedge (x v : Pt K) := x 1 * v 2 - x 2 * v 1

namespace Lift

variable (l : Lift s p e x q v k)
include l

theorem time : v 0 = bitSign e * k.1 := by
  rw [l.lift]
  cases e <;> simp [bitSign, flip, packVar]

omit l in
private theorem sp : ksp (packVar s q k) =
    (s*k.2.2) • q.2.1 + (3 + s*q.2.2) • k.2.1 := by
  funext i
  rw [ksp_apply, packVar, Matrix.cons_val_succ]

variable [AxK.Theory]

theorem rate : dr x ⬝ᵥ v = s*k.2.2 := by
  rw [dr, ← ktx_ksp v, ktx_dotProduct, zero_mul, zero_add,
    smul_dotProduct, smul_eq_mul, l.radius, l.posn, l.lift, spherical,
    Address.sp_cart, sp, smul_dotProduct, smul_eq_mul,
    inv_mul_cancel_left₀ (by karith [l.rad.1]), dotProduct_add,
    dotProduct_smul, dotProduct_smul, l.tangent, show _ = _ from l.unit]
  simp

theorem metric :
    ksp v ⬝ᵥ ksp v = (s*k.2.2)^2 + srad x^2 * (k.2.1 ⬝ᵥ k.2.1) := by
  rw [l.radius, l.lift, spherical, sp]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm k.2.1 q.2.1, l.tangent, show _ = _ from l.unit]
  karith

theorem pitch : wedge x v = bitSign e * srad x^2 * axial q k := by
  rw [l.radius, l.posn, l.lift, axial, Pole.Sizes.dot3]
  cases e <;> simp [wedge, flip, cart, packVar, bitSign, spin] <;> karith

end Lift

/-- A null ray with nearly standard normalization,
moving nearly tangentially to the sphere. -/
structure Tune (s p : K) (e : Bool) (x : Pt K) (q : State K)
    (g : Geod.Mat4 K) (v : Pt K) (k : State K) : Prop
    extends Lift s p e x q v k where
  frame : Heng.Frame s x g
  null : Geod.bil g v v = 0
  timed : |k.1 - K.sqrt 27| ≤ p^10
  slow : |k.2.2| ≤ 1e12

namespace Tune
open scoped KArith.Vector

variable (t : Tune s p e x q g v k)
include t

theorem time_range : k.1 ∈ Icc 5 6 := by brace [t.timed] t.seed

theorem time_abs : |v 0| ∈ Icc 5 6 := by
  rw [t.time, abs_mul, signs, one_mul]
  brace [t.time_range]

theorem ray : Ray g v :=
  ⟨abs_pos.mp (lt_of_lt_of_le (by norm_num) t.time_abs.1), t.null⟩

variable [GenericTheory]

theorem speed : size v ≤ 12 :=
  (t.frame.speed t.null).trans (by karith [t.time_abs.2])

open Geod.Round (schwarz)
omit t [GenericTheory] in
private theorem schwarz_apply (x v : Pt K) :
    schwarz x *ᵥ v = v + (2 / (srad x - 2) * (dr x ⬝ᵥ v)) • dr x -
      ((2 - 2 / srad x) * v 0) • dt := by
  have h : dt ⬝ᵥ v = v 0 := by rw [dot4]; simp [dt, vec4]
  simp only [schwarz, KerrK.square, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.vecMulVec_mulVec, h, op_smul_eq_smul, mul_smul]

variable [AxK.Theory]

/-- Near-flat momentum on the spherical tangent;
the radial excess costs `dr ⬝ᵥ v`, tiny in this regime. -/
theorem flat :
    size (g *ᵥ v - (v - (4/3*v 0) • dt)) ≤ p^10 := by
  have i := size_mulVec_le_of_le t.frame.close t.speed
  rw [Fintype.card_fin, Matrix.sub_mulVec, schwarz_apply] at i
  norm_num only [Nat.cast_ofNat] at i
  let h := 2 / (srad x - 2) * (dr x ⬝ᵥ v)
  let b := 2 - 2 / srad x
  let r := v + h • dr x - (b * v 0) • dt
  change size (g *ᵥ v - r) ≤ _ at i
  rw [show g *ᵥ v - (v - (4/3*v 0) • dt) =
    (g *ᵥ v - r) + (h • dr x + ((4/3-b)*v 0) • dt) by unfold r; kmodule K]
  refine (size_add_le ..).trans ((add_le_add i (size_add_le ..)).trans ?_)
  rw [size_smul, size_smul]
  have a : 4/3-b = (2/3) * (-(srad x - 3)) / srad x := by
    have hx : 0 < srad x := by karith [t.radius, t.rad.1]
    unfold b
    field_simp; karith
  have d : size (dr x) ≤ 3 := by
    rw [dr, ktx]
    refine size_vector_le (by norm_num) fun j => ?_
    cases j using Fin.cases
    · simp
    · rename_i j
      simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      brace [(abs_apply_le_size _ j).trans t.frame.position, t.frame.band]
  have z : size (dt : Pt K) ≤ 1 := by
    rw [Pole.Sizes.four]
    simp [dt, vec4]
  rw [a]
  unfold h
  brace [t.rate, t.tiny, t.pos, t.slow, t.time_abs, t.bound, t.frame.band,
    d, z, size_nonneg (dr x), size_nonneg (dt : Pt K)] t.seed

/-- Speed bound in the angular variables by nullness. -/
theorem angular : k.2.1 ⬝ᵥ k.2.1 ≤ 1.00001 := by
  have h : |v ⬝ᵥ (g *ᵥ v - (v - (4/3*v 0) • dt))| ≤ p^8 := by
    generalize he : (g *ᵥ v - (v - (4/3*v 0) • dt)) = z
    vbrace [show size z ≤ p^10 from he ▸ t.flat, t.speed] t.seed
  have tv : v ⬝ᵥ dt = v 0 := by rw [dot4]; simp [dt, vec4]
  have vv : v ⬝ᵥ v = v 0 * v 0 + ksp v ⬝ᵥ ksp v := by
    simpa only [ktx_ksp] using ktx_dotProduct (v 0) (v 0) (ksp v) (ksp v)
  rw [dotProduct_sub, ← Geod.bil, t.null, dotProduct_sub, dotProduct_smul, tv,
    smul_eq_mul, vv, t.metric] at h
  have v2 : v 0 ^ 2 ≤ 27.00001 := by
    rw [t.time]
    brace [t.timed, signs e] t.seed
  have e : srad x^2 * (k.2.1 ⬝ᵥ k.2.1) ≤ 9.00001 := by
    have a : p^8 ≤ 1e-6 := by brace t.seed
    karith [a, abs_le.mp h, v2, sq_nonneg (s*k.2.2)]
  apply le_of_mul_le_mul_left _ (show 0 < srad x ^ 2 from by brace [t.rad, t.radius])
  exact e.trans (by brace [t.rad, t.radius])

theorem temporal :
    |(g *ᵥ v) 0 + bitSign e * (K.sqrt 27 / 3)| ≤ p^9 := by
  have i := (abs_apply_le_size _ 0).trans t.flat
  change |(g *ᵥ v) 0 - (v 0 - 4/3*v 0 * 1)| ≤ _ at i
  rw [t.time] at i
  have b : |bitSign e * (k.1-K.sqrt 27)| ≤ p^10 := by
    rw [abs_mul, signs, one_mul]; exact t.timed
  refine le_trans (b := 2*p^10) (abs_le.mpr ?_) (by brace t.seed)
  constructor <;> karith [abs_le.mp i, abs_le.mp b]

theorem axial_cov :
    |wedge x (g *ᵥ v) - bitSign e * srad x^2 * axial q k| ≤ p^9 := by
  have h (w) (b : size w ≤ p^10) : |wedge x w| ≤ p^9 := by
    change |ksp x 0*w 2-ksp x 1*w 1| ≤ _
    vbrace [t.frame.position, b] t.seed
  rw [← t.pitch]
  convert h _ t.flat using 2
  simp [wedge, dt, vec4]
  karith

/-- Convert between axial momentum readings, using the flat calculation
on numerator and denominator. -/
theorem listens : |peg x g v + K.sqrt 27 * axial q k| ≤ p^7 := by
  have val : peg x g v * (g *ᵥ v) 0 = wedge x (g *ᵥ v) :=
    div_mul_cancel₀ _ (fun h => by
      have i := t.temporal
      rw [h, zero_add, abs_mul, signs] at i
      exact not_lt_of_ge i (by brace t.seed))
  suffices |(peg x g v + K.sqrt 27 * axial q k) * (bitSign e * srad x^2)| ≤ p^7 by
    rw [abs_mul] at this
    exact (le_mul_of_one_le_right (abs_nonneg _)
      (by rw [abs_mul, signs]; brace [t.rad, t.radius])).trans this
  rw [show (peg x g v + K.sqrt 27 * axial q k) * (bitSign e * srad x^2) = peg x g v *
      (K.sqrt 27 * ((g *ᵥ v) 0 + bitSign e * (K.sqrt 27 / 3)) +
        bitSign e * ((srad x - 3)*(srad x + 3))) -
      K.sqrt 27 * (wedge x (g *ᵥ v) - bitSign e * srad x^2 * axial q k) from ?_]
  · brace [t.frame.peg_le t.ray, t.temporal, t.axial_cov, t.rad, t.radius, t.bound, t.tiny,
      signs e] t.seed
  · rw [← val]
    karith [K.sq_sqrt (show (0 : K) ≤ 27 by norm_num) *
      (peg x g v * bitSign e)]

end Tune

/-! ### Wall reading -/

variable {c : Course K} {z : Param K} {w : Copy} {ν : Pt K}

abbrev bow (c : Course K) (s : K) (e : Bool) (z : Param K) :=
  difZ (c.place s e) z (0, 1)

/-- Data read at a particular wall point. The observed velocity
is proportional to the wall trajectory; we can test `ν` by the
tile pitch in launch parameters. -/
structure Signal (s p : K) (w : Copy) (c : Course K) (e : Bool) (z : Param K)
    (x v ν : Pt K) : Prop extends Range s p where
  fit : FitChart p (p^500) w c
  page : ∃ H, Page p (p^500) H
  mem : z ∈ sheet p
  aperture : 0.25*p ≤ z.1 1
  place : x = c.place s e z
  head : ∃ d ∈ Icc (0.05:K) 12, v = d • bow c s e z
  note :
    ∃ k ∈ Icc (0.009*p) (0.011*p), ∃ f ∈ Icc (0.9:K) 1.1, ∀ h,
      ν ⬝ᵥ difZ (c.place s e) z h = f * (h.1 2 / K.sqrt 27 + (w.sign*k) * h.1 0)

theorem copy_sign (w : Copy) : |(w.sign : K)| = 1 := by cases w <;> simp [Copy.sign]

theorem dir_of_smul {d : K} (hd : d ≠ 0) (v : Pt K) : Heng.dir (d • v) = Heng.dir v := by
  rw [Heng.dir, Pi.smul_apply, smul_eq_mul, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ hd, mul_one]
  rfl

theorem peg_of_smul {d : K} (hd : d ≠ 0) :
    peg x g (d • v) = peg x g v := by
  unfold peg
  simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm _ d, mul_left_comm _ d, ← mul_sub, mul_div_mul_left _ _ hd]

theorem null_smul (h : Geod.bil g v v = 0) (d : K) :
    Geod.bil g (d • v) (d • v) = 0 := by
  rw [Geod.bil, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, ← Geod.bil, h,
    smul_zero, smul_zero]

namespace Signal

variable (a : Signal s p w c e z x v ν)
include a

theorem deck : Ride.Deck s p c w :=
  ⟨⟨a.range, a.seed.1, by brace a.seed⟩,
    let ⟨_, h⟩ := a.page; ⟨_, _, a.fit, h.atlas a.fit⟩⟩

theorem read : ∃ y, Reading p (p^500) w c z (c z) y :=
  let ⟨_, h⟩ := a.page; ⟨_, (h.atlas a.fit).read a.mem⟩

theorem site : Site s p e x (c z) :=
  let ⟨_, j⟩ := a.read
  ⟨a.toRange, a.place, j.radial, a.deck.unit a.mem, j.vertical⟩

theorem lift (h) :
    Lift s p e x (c z) (difZ (c.place s e) z h) (difZ c z h) :=
  let ⟨_, j⟩ := a.read
  ⟨a.site, j.tangent h, j.place s e h⟩

theorem inverse [ArcTheory] [AxK.Theory] (h) :
    difZ c z h = difZ (Address.frame s e) x (difZ (c.place s e) z h) := by
  rw [a.place, Address.dif_frame_place (a.deck.hol a.mem) a.pos.ne'
    (a.deck.radius a.mem) (a.deck.near a.mem)]

theorem clocks : |(c.speed z).1 - K.sqrt 27| ≤ p^10 :=
  let ⟨_, j⟩ := a.read
  j.wing.time.trans (by brace a.seed)

theorem points : |bow c s e z 0| ∈ Icc 5 6 := by
  rw [bow, (a.lift _).time, abs_mul, signs, one_mul]
  change |(c.speed z).1| ∈ _
  brace [a.clocks] a.seed

theorem time : |v 0| ∈ Icc 0.2 100 := by
  obtain ⟨d, b, i⟩ := a.head
  rw [i, Pi.smul_apply, smul_eq_mul, abs_mul]
  brace [a.points, b]

theorem bearing : Heng.dir v = Heng.dir (bow c s e z) := by
  obtain ⟨d, b, i⟩ := a.head
  rw [i, dir_of_smul (by karith [b.1])]

variable [GenericTheory]

theorem radial : |(c.speed z).2.2| ≤ 10 := by
  obtain ⟨_, j⟩ := a.read
  rw [← size_k]
  exact (size_snd_le _).trans ((size_snd_le _).trans j.wing.speed)

theorem tune (f : Heng.Frame s x g) (n : Geod.bil g v v = 0) :
    Tune s p e x (c z) g (bow c s e z) (c.speed z) := by
  obtain ⟨d, b, i⟩ := a.head
  rw [i] at n
  have t := null_smul n d⁻¹
  rw [inv_smul_smul₀ (by karith [b.1])] at t
  exact ⟨a.lift _, f, t, a.clocks, a.radial.trans (by norm_num)⟩

variable [AxK.Theory]

/-- Wall rays have small axial ratio with controlled sign. -/
theorem tilt (f : Heng.Frame s x g) (n : Geod.bil g v v = 0) :
    w.sign * peg x g v ∈ Icc p (10*p) := by
  obtain ⟨d, b, i⟩ := a.head
  rw [i, peg_of_smul (by karith [b.1])]
  have h := (a.tune f n).listens
  obtain ⟨_, j⟩ := a.read
  have l := j.wing.tilt
  have hi := a.mem.1.2
  have lo := a.aperture
  rcases show (w.sign : K) = 1 ∨ (w.sign : K) = -1 from by cases w <;> simp [Copy.sign]
    with r|r <;> rw [r] at l ⊢ <;> brace [hi, lo, l, h] a.seed

/-- Test the wall tile on another null direction with substantial
axial momentum. This works both for scanners and other layers;
the other metric need not be ours. -/
theorem test (f : Heng.Frame s x g) {u} (r : Ray g u) (high : 0.1 ≤ |peg x g u|)
    (low : |dr x ⬝ᵥ Heng.dir u| ≤ 1e9 * s) :
    |ν ⬝ᵥ Heng.dir u| ∈ Icc 1e-8 1e4 := by
  obtain ⟨_, j⟩ := a.read
  let d := bitSign e * K.sqrt 27
  have dsize : |d| ∈ Icc 5 6 := by unfold d; rw [abs_mul, signs]; brace
  -- Rescale the other ray to have the target time component.
  let y := d • Heng.dir u
  obtain ⟨h, hv⟩ := j.surj e a.pos a.range.2 y
  let k := difZ c z h
  have l : Lift s p e x (c z) y k := hv ▸ a.lift h
  have tv : k.1 = K.sqrt 27 := by
    rw [← restore e k.1, ← l.time]
    unfold y
    rw [Pi.smul_apply, dir_time r.time, smul_eq_mul, mul_one]
    exact restore ..
  have slow : |k.2.2| ≤ 1e12 := by
    apply le_of_mul_le_mul_left _ a.pos
    rw [← abs_of_pos a.pos, ← abs_mul, ← l.rate, abs_of_pos a.pos]
    unfold y
    rw [dotProduct_smul, smul_eq_mul, abs_mul]
    karith [low, mul_le_mul_of_nonneg_right dsize.2 (abs_nonneg (dr x ⬝ᵥ Heng.dir u)), a.pos]
  have t : Tune s p e x (c z) g y k :=
    ⟨l, f, null_smul r.norm_null d, by rw [tv]; brace a.seed, slow⟩

  have pitch : 0.01 ≤ |axial (c z) k| := by
    have b := t.listens
    unfold y at b
    rw [peg_of_smul (abs_pos.mp (by karith [dsize.1])), peg_dir r.time] at b
    by_contra! bad
    exact not_lt_of_ge high (by brace [b, bad] t.seed)
  have test : Test (c z) k := ⟨tv, t.angular, pitch, slow⟩
  obtain ⟨b, bb, n, nn, gap⟩ := a.note
  have i : ν ⬝ᵥ y ∈ Icc 1e-6 100 := by
    rw [← hv, gap]
    have hb : |w.sign*b| ≤ p := by brace [copy_sign w, bb] a.seed
    brace [nn, j.scan test hb]
  unfold y at i
  rw [dotProduct_smul, smul_eq_mul] at i
  have dp : 0 < |d| := by karith [dsize.1]
  rw [← mul_div_cancel_left₀ (ν ⬝ᵥ Heng.dir u) (abs_pos.mp dp), abs_div]
  brace [i, dsize]

/-- Test the wall tile on the other wall wing. Use the two-chart
clearance in `Touch` instead of the one-chart `Test`. -/
theorem duo [ArcTheory] {c' : Course K} {z' : Param K} {e' : Bool} {v' ν'} {w'}
    (b : Signal s p w' c' e' z' x v' ν') (ne : w ≠ w') :
    |ν ⬝ᵥ Heng.dir v'| ∈ Icc (p^11) (1/p^11) := by
  obtain rfl := b.site.unique (one_pos.trans_le a.site.hemisphere)
  have pt : c z = c' z' := a.site.find.trans b.site.find.symm
  obtain ⟨_, j⟩ := a.read
  obtain ⟨_, j'⟩ := b.read
  obtain ⟨h, hv⟩ := j.surj e a.pos a.range.2 (bow c' s e z')
  have same : difZ c z h = c'.speed z' := by
    rw [a.inverse, hv]; exact (b.inverse _).symm
  obtain ⟨k, hk, f, hf, gap⟩ := a.note
  let note := h.1 2 / K.sqrt 27 + w.sign * k * h.1 0
  have pos : p^10 ≤ note := by
    obtain ⟨_, u⟩ := a.page
    have i : size (difZ c z h - c'.speed z') ≤ p^500 := by
      rw [same, sub_self, size_zero]; brace a.seed
    have k0 : 0.005*p ≤ k := by brace [hk] a.seed
    unfold note
    cases w <;> cases w' <;> try contradiction

    · have q := u.touch a.fit b.fit a.mem b.mem (by rw [pt, sub_self, size_zero]; brace a.seed)
      simpa [Copy.sign] using q.inPlus i k0
    · have q := u.touch b.fit a.fit b.mem a.mem (by rw [pt, sub_self, size_zero]; brace a.seed)
      simpa [Copy.sign, sub_eq_add_neg] using q.inMinus i k0
  have hi : |note| ≤ 1/p^10 := by
    have l := (j.dual h).lower
    rw [same] at l
    unfold note
    vbrace [l, size_fst_le h, size_nonneg (c'.speed z'), j'.wing.speed, hk, copy_sign w] a.seed
  rw [b.bearing, Heng.dir, dotProduct_smul, smul_eq_mul, show ν ⬝ᵥ bow c' s e z' = f * note by
    rw [← hv, gap], abs_mul, abs_inv]
  brace [pos, hi, hf, b.points] a.seed

end Signal

/-! ### Testing in the polar trench -/

namespace Signal

open Address Pole

variable {b : V4 K} (a : Signal s p w c e z x v ν)
include a

theorem same {e'} (bx : x = (cape p s e').cart gloss b) (hb : |b 1| ≤ 1) :
    e' = e := by
  apply a.site.unique
  have R : 0 < 3 + s * (level p b).2.2 := by
    change 0 < 3 + s * (0.116 + K.sqrt p * p * b 1)
    brace [a.range, hb] a.seed
  rw [bx, cape_cart]
  have l : 0 < cart s (level p b) 3 :=
    mul_pos R (show 0 < (level p b).2.1 2 from by rw [level_last]; exact inv_pos.mpr (sec_pos ..))
  cases e'
  · exact (mul_pos one_pos l)
  · exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr one_pos) (neg_lt_zero.mpr l)

theorem meet [AxK.Theory] (bx : x = (cape p s e).cart gloss b) (hb : |b 1| ≤ 1) :
    c z = level p b :=
  a.deck.meet a.mem (a.place.symm.trans bx) hb

theorem enters (m : c z = level p b) (hb : |b 1| ≤ 1) (hi : Pole.a b ≤ 0.68) :
    0.23 ≤ Pole.a b ∧ b ∈ trench := by
  have t : 0.25 ≤ z.1 1 / p := (le_div_iff₀ a.seed.1).mpr a.aperture
  have h := (a.deck.fix a.mem m hb (by karith [hi])).1
  refine ⟨?_, hb, ?_, ?_⟩ <;> karith [abs_le.mp h, t, hi]

/-- Inverting on tangent vectors. -/
theorem transverse (tan : (level p b).2.1 ⬝ᵥ k.2.1 = 0)
    (hi : Pole.a b ≤ 0.75) {u}
    (eq : p • y (express p (y b) k) = u)
    (hu : size u ≤ 1.01) : size k.2.1 ≤ 1.1 := by
  let U := p • y b
  let r := sec p (y b)
  have nr : r ≠ 0 := (sec_pos ..).ne'
  have bal : U ⬝ᵥ Address.flat k.2.1 + k.2.1 2 = 0 := by
    rw [level_n, smul_dotProduct, smul_eq_mul, mul_eq_zero, dot_flat, flat_tip, tip_end,
      one_mul] at tan
    exact tan.resolve_left (inv_ne_zero nr)
  have f : Address.flat k.2.1 = r⁻¹ • u + k.2.1 2 • U := by
    unfold U r
    rw [← eq, express_y, smul_smul p, mul_div_cancel₀ _ a.seed.1.ne',
      inv_smul_smul₀ nr, smul_smul, sub_add_cancel]
  rw [f, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at bal
  have tz : k.2.1 2 = -(r⁻¹ * (U ⬝ᵥ u)) / r^2 := by
    have sq : r^2 = 1 + U ⬝ᵥ U := sec_sq ..
    rw [eq_div_iff (pow_ne_zero _ nr), sq]
    karith [bal]
  vbrace expanding [Address.flat, U, r] [hu, hi, a.deck.flat (hi.trans (by norm_num)), tz, f] a.seed

/-- In the polar trench the tile test also works against directions
with particularly slow radial change; invoke `Merlin.Reading.glance`
after matching the cap velocity via the physical chart velocity. -/
theorem tests [AxK.Theory] [ArcTheory] [ElemTheory]
    (m : c z = level p b) (hb : b ∈ trench)
    {t} (ht : t ∈ Icc (3:K) 7) {r} (hr : |r| ≤ 1e-12)
    {u} (hu : size u ≤ 1.01) :
    |ν ⬝ᵥ (cape p s e).velocity gloss b (put t (s*r) u)| ∈ Icc (p^10) (1/p^10) := by
  obtain ⟨_, j⟩ := a.read
  have high : Pole.a b ≤ 0.75 := hb.2.2.trans (by norm_num)
  let B := cape p s e
  let q := put t (s*r) u
  have radius : B.r (b 1) ∈ Icc 2 4 :=
    (show 3 + s*(level p b).2.2 ∈ _ from m ▸ a.deck.radius a.mem)
  have here : x = (cape p s e).cart gloss b := a.place.trans (Ride.Deck.cart m)
  obtain ⟨h, hv⟩ := j.surj e a.pos a.range.2 (B.velocity gloss b q)
  let k := difZ c z h
  have eq : put k.1 (s*k.2.2) (p • y (express p (y b) k)) = q := by
    have mul := velocity_through a.seed.1 a.range radius (difZ (c.place s e) z h)
    simp only [← here, ← a.inverse] at mul
    have g := mul.trans hv
    have pos : B.Positive := cape_pos a.seed.1 a.range e
    have i : 0 < B.r (b 1) := by karith [radius.1]
    exact (pos.pull_velocity b _ i).symm.trans
      ((congrArg _ g).trans (pos.pull_velocity b q i))

  have first : k.1 = t := congrFun eq 0
  have last : k.2.2 = r := mul_left_cancel₀ a.pos.ne' (congrFun eq 1)
  have speed := a.transverse (k := k) (by rw [← m]; exact j.tangent h) high
    (by simpa only [q, y_put] using congrArg y eq) hu
  obtain ⟨g, hg, f, hf, gap⟩ := a.note
  have scan := j.glance (h := h) (k := w.sign*g)
    (by rw [m]; brace [a.deck.sight (high.trans (by norm_num)), hb.2])
    (by rw [m]; exact a.deck.span hb.1)
    (by brace [copy_sign w, hg] a.seed)
    (first.symm ▸ ht) speed (show |k.2.2| ≤ _ from by rw [last]; karith [hr])
  change |ν ⬝ᵥ B.velocity gloss b q| ∈ _
  rw [← hv, gap]
  brace [hf, scan] a.seed

end Signal

end Canticle
end

/-!
## Reading wall signals

The tile form and local velocity through a visible label are given
by the chart. Thus we can use the canticle measurements, both
for tile tests against other visitors and for comparing our own
ray to theirs.
-/

section
namespace Fife

open Ultra ZoomCalc Stage Silo
open ZoomCalc.Cart Heng Canticle Merlin
open DSL Stave Set
open scoped Matrix

section
variable [Zoom]

/-- Reading through one visible label, at position `x` in metric `g`. -/
structure Heard (x : K4) (g : Geod.Mat4 K) (f : Half K) (b : Coord K) : Prop where
  pos : f.win.pos b = x
  bright : Bright (f.ink b)
  head : f.shot.head 0 b = f.guide.heading b
  step : difZ f.win.pos b (0, 1) = f.guide.heading b
  gradient : f.shot.gradient b = f.grad b
  metric : f.guide.g x = g
  null : Geod.bil g (f.guide.heading b) (f.guide.heading b) = 0

variable [ArcTheory] [Geod.ShootAPI] [Geod.LensTheory]

open Geod

omit [ArcTheory] [LensTheory] in
theorem guide_hol {d : Guide K} {h w b} (rd : d.Ready h w b) : HolAt d.ride b := by
  have t := rd.ride_fair
  have i : HolAt (fun a => d.ride a - (d.Z b, 0)) b :=
    (show HolAt _ b from ⟨_, t.hol⟩).fst
  simpa only [sub_add_cancel] using i.add (.const (d.Z b, 0))

omit [LensTheory] in
theorem guide_null {x} {g} {d : Guide K} {h w b}
    (rd : d.Ready h w b) (pos : d.Z b = x) (met : d.g x = g) (nd : g.det ≠ 0) :
    Geod.bil g (d.heading b) (d.heading b) = 0 := by
  have hd := ((guide_hol rd).hasDifZ (0, 1)).fst
  rw [rd.ride_time] at hd
  have e : d.heading b = -((d.g (d.Z b))⁻¹ *ᵥ (d.ride b).2) := hd.difZ
  have i : g *ᵥ d.heading b = -(d.ride b).2 := by
    rw [e, pos, met, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nd), Matrix.one_mulVec]
  rw [Geod.bil, i, dotProduct_neg, dotProduct_comm, Guide.heading, rd.ride_pull]
  simp

theorem heard {x} {g} {f : Half K} {r b} (h : f.Groom r)
    (vis : f.Visible b) (pos : f.win.pos b = x) (met : f.guide.g x = g) (nd : g.det ≠ 0) :
    Heard x g f b := by
  have hb : Bright (f.ink b) := by rw [h.check (.inl vis)]; exact ⟨1, one_pos, by simp⟩
  have u := h.seat hb
  obtain ⟨_, j⟩ := u.guide
  refine ⟨pos, hb, h.head hb, ?_, h.gradient hb, met,
    guide_null j ((h.pos hb).symm.trans pos) met nd⟩
  have hz : HolAt f.guide.Z b := (guide_hol j).fst
  exact ((hz.hasDifZ (0, 1)).congr u.pos.symm).difZ

end

section

/-! ### From readings to clearance -/

variable [Zoom]

namespace Heard

variable {x : K4} {g h : Geod.Mat4 K} {f k : Half K} {a b : Coord K}
variable (i : Heard x g f a) (j : Heard x h k b)
include i

theorem dir : f.shot.dir a = Heng.dir (f.guide.heading a) := by
  rw [Lens.Shot.dir, Lens.Shot.time, i.head]
  rfl

theorem spot : f.shot.g (f.shot.chart.pos a) = g := by
  change f.guide.g (f.win.pos a) = g
  rw [i.pos, i.metric]

include j

theorem ring :
    f.shot.ring k.shot a b = Geod.bil g
      (Heng.dir (f.guide.heading a)) (Heng.dir (k.guide.heading b)) := by
  rw [Lens.Shot.ring, i.dir, j.dir, i.spot]
  rfl

theorem chime :
    f.shot.chime k.shot a b = f.grad a ⬝ᵥ Heng.dir (k.guide.heading b) := by
  rw [Lens.Shot.chime, i.gradient, j.dir]

end Heard

/-- The two angular tests at reference price zero. -/
structure Notes (f k : Half K) (a b : Coord K) : Prop where
  ring : ExactPrice 0 (f.shot.ring k.shot a b)
  chime : ExactPrice 0 (f.shot.chime k.shot a b)

theorem bright {z : K} : Bright z → 0 < z := by
  rintro ⟨r, hr, h⟩
  exact lt_of_lt_of_le (by simpa using K.real_strictMono hr) h

open Spark

theorem visible_place {r s f x ok a} (p : Spark.Place r s f x ok a)
    {t} (ht : t ∈ delta) : (f t).Visible (a t) :=
  .inl ⟨_, bright (p.hazy.fires t ht)⟩

variable [Request] [Design] [Forecast] [PiecerAll]
variable {a b : Take}

theorem visible_light (h : a.Clean) {e v c} (l : 0 < (a.half e v).light c) :
    (a.half e v).Visible c :=
  .inl ⟨false, lt_of_lt_of_eq one_pos (((h.solo.fit.broad e).groom v).haze_light _ l).symm⟩

theorem visible_mark (h : a.Clean) {e v s c} (l : 0 < (a.half e v).mark s c) :
    (a.half e v).Visible c :=
  .inl ⟨s, lt_of_lt_of_eq one_pos (((h.solo.fit.broad e).groom v).haze_mark l).symm⟩

/-- Pointwise both tests at price zero, whenever visible at a common position. -/
def Clearances (a b : Take) : Prop :=
  ∀ ⦃e i v c d x⦄, (a.half e v).Visible c → (b.half i v).Visible d →
    (a.half e v).win.pos c = x → (b.half i v).win.pos d = x →
    Notes (a.half e v) (b.half i v) c d

namespace Clearances

variable (h : Clearances a b)
include h

theorem strong (ha : a.Clean) (hb : b.Clean) {fee} (hf : 0 ≤ fee) (e i v) :
    Strong fee a.short (a.half e v) (b.half i v) where
  ring x y pos :=
    (h (visible_light ha (bright x)) (visible_light hb (bright y)) pos rfl).ring.low.mono hf
  chime x y pos :=
    (h (visible_mark ha (bright x)) (visible_light hb (bright y)) pos rfl).chime.low.mono hf

theorem sparkles (t i) : Sparkles (a.costume t) (b.costume t) i .clear := by
  intro v x e c d m n
  have k z (hz : z ∈ delta) : Notes (a.half e (v z)) (b.half i (v z)) (c z) (d z) :=
    h (visible_place m hz) (visible_place n hz) (m.pos z hz) (n.pos z hz)
  exact ⟨fun _ _ _ => ⟨0, fun z hz => (k z hz).ring, fun l => (lt_irrefl _ l).elim⟩,
    fun _ _ _ => ⟨0, fun z hz => (k z hz).chime, fun l => (lt_irrefl _ l).elim⟩,
    (by intro bad; cases bad), (by intro bad; cases bad)⟩

theorem sing (ha : a.Clean) (hb : b.Clean) {t}
    (hf : 0 ≤ (a.costume t).h + (b.costume t).h) (i) : a.Duet b t i .clear := by
  refine ⟨⟨fun _ _ _ => h.strong ha hb hf .., ?_, ?_, ?_, ?_, ?_⟩, ?_,
    fun _ _ _ _ => h.sparkles t i⟩
  all_goals intro bad; cases bad

end Clearances

variable [Block] [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]
variable {p : Province} {s s' : Stagebill} {t : Toll}

theorem valid (hs : s.OK p) (ha : a.Pays s t) : a.Valid p :=
  ⟨ha.plays, s.i, s.w, ha.eq.symm ▸ hs⟩

variable [Rider] [Ember]

theorem fee (hp : p.OK) (hs : s.OK p) (ha : a.Pays s t) : 0 ≤ (a.costume t).h := by
  have g := (Ember.paid hp hs ha).valid
  exact div_nonneg (g.η_nonneg.trans g.η_le) (by positivity)

theorem Clearances.duet [Film] (h : Clearances a b) (hp : p.OK)
    (hs : s.OK p) (hs' : s'.OK p) (ha : a.Pays s t) (hb : b.Pays s' t)
    (i) : a.Duet b t i .clear :=
  h.sing (Film.clean hp (valid hs ha)) (Film.clean hp (valid hs' hb))
    (add_nonneg (fee hp hs ha) (fee hp hs' hb)) i

end

section

/-! ### Using separation at the constant scale -/

variable [Zoom] {s p : K} (r : Range s p)
include r

/-- A convenient interval at price zero. -/
theorem earn {z : K} (h : |z| ∈ Icc (p^40) (1/p^40)) : ExactPrice 0 z := by
  have i : ExactPrice 0 (p^40) := by simpa using r.real.pow 40
  have j : ExactPrice 0 (1/p^40) := by simpa using i.inv
  exact ⟨j.price.of_abs_le (h.2.trans (le_abs_self _)),
    i.low.of_abs_le (by rw [abs_of_pos (pow_pos r.seed.1 _)]; exact h.1)⟩

variable [GenericTheory] {g h : Geod.Mat4 K} {x v w : K4}

theorem apart
    (f : Heng.Frame s x g) (f' : Heng.Frame s x h)
    (gap : p^8 ≤ |peg x g v - peg x h w|) :
    Apart x g h v w (p^8) := by
  refine ⟨by brace r.seed, by brace r.seed, ?_, .inr gap⟩
  rw [show g - h = (g - Geod.Round.schwarz x) + -(h - Geod.Round.schwarz x) by abel]
  refine (size_add_le ..).trans ?_
  rw [size_neg]
  exact (add_le_add f.close f'.close).trans (by brace [r.tiny] r.seed)

theorem ring
    (f : Heng.Frame s x g) (f' : Heng.Frame s x h)
    (hv : Ray g v) (hw : Ray h w)
    (gap : p^8 ≤ |peg x g v - peg x h w|) :
    ExactPrice 0 (Geod.bil g (Heng.dir v) (Heng.dir w)) := by
  have i := (apart r f f' gap).ring f f' hv hw
  exact earn r ⟨le_trans (by brace r.seed) i.lower, i.upper.trans (by brace r.seed)⟩

theorem chime
    (f : Heng.Frame s x g) (f' : Heng.Frame s x h)
    (hv : Ray g v) (hw : Ray h w)
    (gap : p^8 ≤ |peg x g v - peg x h w|)
    {k : K4} {c : K} (hc : |c| ∈ Icc 0.01 100)
    (symbol : size (c • k - g *ᵥ Heng.dir v) ≤ p^20) :
    ExactPrice 0 (k ⬝ᵥ Heng.dir w) := by
  have i := (apart r f f' gap).chime f f' hv hw
    (symbol.trans (by brace r.seed))
  have nz : c ≠ 0 := abs_pos.mp (by karith [hc.1])
  apply earn r
  rw [← mul_div_cancel_left₀ (k ⬝ᵥ Heng.dir w) nz, abs_div]
  brace [hc, i.lower, i.upper] r.seed

end

/-! ### Responses in a wall chart -/

variable [Request] [Design] [Forecast] [Block] [PiecerAll]
variable [Zoom]

omit [Block] in
theorem listen [ArcTheory] [Geod.ShootAPI] [Geod.LensTheory]
    {a : Take} (ha : a.Clean)
    {x s e v b} (fr : Heng.Frame s x (a.b.nom v x)) (vis : (a.half e v).Visible b)
    (pos : (a.half e v).win.pos b = x) : Heard x (a.b.nom v x) (a.half e v) b :=
  heard ((ha.solo.fit.broad e).groom v) vis pos (congrFun (ha.solo.fit.metric e v) x)
    fr.det_ne

variable [Factory] [Grain]

abbrev P : K := K.real Grain.p

def side (a : Take) := Copy.ofColor a.color

abbrev rig (a : Take) (e) := Factory.studio.rig a.b (side a) e

abbrev path (a : Take) (e) (v) := Factory.studio.chart a.b (side a) e v

abbrev pace (a : Take) (e : Bool) (b : Coord K) : K := (rig a e).pace (b.1 1)

abbrev addr (a : Take) (e) (b : Coord K) := (rig a e).parse b

structure Field (Y : Brochure) : Prop where
  range : Range Y.hall.s P
  page : ∃ H, Page P (P^500) H
  fit (w e v) : FitChart P (P^500) w (Factory.studio.chart Y w e v)

structure Equipped (a : Take) : Prop where
  field : Field a.b
  cinch (e v) : Cinch (rig a e) (path a e v) (a.half e v)
  frame {x} (v) : |AxK.srad x - 3| ≤ a.b.hall.s → Heng.Frame a.b.hall.s x (a.b.nom v x)
  clean : a.Clean

/-- A visible observation in a wall chart. Here `s` is the
scale from the hall. We allow it as its own parameter so we can
match observations from different stage bills. -/
structure At (s : K) (a : Take) (v : K) (e : Bool) (b : Coord K) (x : K4) : Prop where
  heard : Heard x (a.b.nom v x) (a.half e v) b
  signal : Signal s P (side a) (path a e v) e (addr a e b)
    x ((a.half e v).guide.heading b) ((a.half e v).grad b)
  head : (a.half e v).guide.heading b = pace a e b • bow (path a e v) s e (addr a e b)
  frame : Heng.Frame s x (a.b.nom v x)

namespace Equipped

variable [ArcTheory] [AxK.Theory] [Geod.ShootAPI] [Geod.LensTheory]
variable {a : Take} (h : Equipped a)
include h

theorem observe {e v b x} (vis : (a.half e v).Visible b) (pos : (a.half e v).win.pos b = x) :
    At a.b.hall.s a v e b x := by
  have c := h.cinch e v
  have z := c.visible vis
  have mem := c.ok.sheet z (by norm_num) (by norm_num)
  have head := c.head_parse mem
  have sg : Signal a.b.hall.s P (side a) (path a e v) e (addr a e b)
      x ((a.half e v).shot.head 0 b) ((a.half e v).grad b) := by
    refine ⟨h.field.range, h.field.fit .., h.field.page, mem, ?_,
      pos.symm.trans (c.pos_parse mem), ⟨_, Rig.pace_range .., head⟩,
      _, c.ok.pitch, _, c.ok.frequency, c.gradient_parse mem⟩
    exact (c.ok.lane z.angle (by norm_num)).1
  have fr := h.frame v sg.site.bound
  have t := listen h.clean fr vis pos
  rw [t.head] at sg head
  exact ⟨t, sg, head, fr⟩

end Equipped

namespace At

variable {a : Take} {v : K} {e : Bool} {b : Coord K} {x : K4} {s : K}
variable (t : At s a v e b x)
include t

theorem ray : Ray (a.b.nom v x) ((a.half e v).guide.heading b) :=
  ⟨abs_pos.mp (by karith [t.signal.time.1]), t.heard.null⟩

variable [GenericTheory] [AxK.Theory]

theorem tilt :
    (side a).sign * peg x (a.b.nom v x) ((a.half e v).guide.heading b) ∈ Icc P (10*P) :=
  t.signal.tilt t.frame t.heard.null

theorem bound : |peg x (a.b.nom v x) ((a.half e v).guide.heading b)| ≤ 10*P := by
  suffices |(side a).sign * peg x (a.b.nom v x) ((a.half e v).guide.heading b)| ≤ 10*P by
    simpa only [abs_mul, copy_sign, one_mul] using this
  rw [abs_of_nonneg (t.signal.seed.1.le.trans t.tilt.1)]
  exact t.tilt.2

end At

/-! ### Provinces -/

variable [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Desk] [Calendar]

/-- Charts available on the needed scale. -/
def Avail : Prop :=
  ∀ {p : Province} {s : Stagebill}, p.OK → s.OK p → Field s.b

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap]
variable [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Province.Trust] [Credit] [Broker] [Casting] [Film]

theorem equip (avail : Avail) {p : Province} {a : Take}
    (hp : p.OK) (ha : a.Valid p) (wall : a.role = .wall) :
    Equipped a := by
  obtain ⟨i, u, h⟩ := ha.event
  have hs : Stagebill.OK ⟨i, a.b, u⟩ p := h
  have f : Field a.b := avail hp hs
  refine ⟨f, ?_, ?_, Film.clean hp ha⟩
  · intro e v
    rw [Casting.cast.half wall]
    exact (((launching hp).pair hs (side a)).arm e).cinch v
  · have tiny : a.b.hall.s ≤ 1e-12 := by brace [f.range.tiny] f.range.seed
    intro x v hx
    rw [h.hall]
    have band : x ∈ Geod.Round.band := hx.trans (tiny.trans (by norm_num))
    have r := hp.depot.round h.taut v
    exact of_slate (h.hall ▸ tiny) band (r.symm _ band) ((hp.depot.service r).slate _ band)

theorem observation [ArcTheory] [AxK.Theory] [Geod.ShootAPI] [Geod.LensTheory]
    (avail : Avail) {p : Province} {a : Take}
    (hp : p.OK) (ha : a.Valid p) (wall : a.role = .wall)
    {e v b x} (vis : (a.half e v).Visible b) (pos : (a.half e v).win.pos b = x) :
    At p.hall.s a v e b x :=
  let ⟨_, _, h⟩ := ha.event; h.hall ▸ (equip avail hp ha wall).observe vis pos

end Fife
end

/-!
## Testing scanner directions on the wall

* `width`, `query`: two general helpers, expressing the cone condition in terms
  of `scanPeg`.
* On the wall this forces large axial momentum against the small aperture.
  Test both the ruling direction and tile.
-/

namespace Fife

open Ultra ZoomCalc Stage Silo
open ZoomCalc.Cart Heng Canticle AxK
open DSL Set
open scoped Matrix

variable [Zoom]

/-- Force scan peg by the cone test. -/
theorem query {h : Hall K} {μ : K} {x : K4} {g : Geod.Mat4 K} {ξ : KV 3}
    (hs : 0 < h.s) (hi : μ ≤ 1)
    (cone : h.Cone μ x ξ) (unit : ξ ⬝ᵥ ξ = 1)
    (radius : srad x ∈ Icc 2 4) (nz : OpticK.root g ξ ≠ 0) :
    let i := scanPeg x g ξ * (OpticK.root g ξ / srad x)
    |ksp x ⬝ᵥ ξ| ≤ 4*h.s ∧
      (|h.R x - i| ≤ μ ∨ (|h.R x - 1 / 200| ≤ μ ∧ 1 - |i| ≤ μ)) := by
  have len : Hall.length ξ = 1 := by
    change K.sqrt (ξ ⬝ᵥ ξ) = _
    rw [unit, K.sqrt_one]
  have rad : 0 < srad x := by karith [radius.1]
  have z := cone.2
  simp only [Hall.signal, max_le_iff, min_le_iff] at z
  constructor
  · have w := (div_le_iff₀ hs).mp (z.1.trans hi)
    rw [Hall.radial, len, mul_one, abs_div] at w
    change |ksp x ⬝ᵥ ξ| / |srad x| ≤ _ at w
    rw [abs_of_pos rad, div_le_iff₀ rad] at w
    karith [w, radius.2*hs]
  · have e : scanPeg x g ξ * (OpticK.root g ξ / srad x) = Hall.inclination x ξ := by
      rw [scanPeg, Hall.inclination, len, mul_one, div_neg, ← mul_div_assoc, neg_mul,
        div_mul_cancel₀ _ nz]
      rfl
    rw [e]
    exact z.2

section

variable [Request] [Design] [Forecast] [Block] [PiecerAll] [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Desk] [Calendar]

theorem width {p : Province} {a : Take} (hp : p.OK) (ha : a.Valid p) :
    a.b.hall.coneWidth a.b.slip.X 0.03 ≤ 1.01e-9 := by
  obtain ⟨i, _, h⟩ := ha.event
  have m : a.b.hall.Margin a.b.slip.X a.b.slip.x := by
    rw [h.hall, h.edition.slip]
    exact hp.conditions.margin (Calendar.run (by rcases h.index with rfl|rfl <;> decide))
  have lo : (1000000000000 : K) ≤ a.b.slip.X := by
    have c : High (-a.b.slip.x) (1000000000000 : K) :=
      (Price.ofNat 1000000000000).high (neg_neg_of_pos m.x_pos)
    have l := c.abs_lt m.X_exact.low
    rw [abs_of_pos m.X_pos] at l
    exact (le_abs_self _).trans l.le
  unfold Hall.coneWidth Hall.aperture
  brace [lo, m.eta_tiny]

end

section

open ZoomCalc.BigZ

variable [GenericTheory]

/-- Near tangency to the sphere for a scan. -/
theorem scan_tangent {s : K} {x : K4} {g : Geod.Mat4 K} {ξ : KV 3}
    (hs : 0 < s)
    (f : Heng.Frame s x g)
    (i : ScanInfo s x g ξ)
    (hr : |srad x - 3| ≤ 10*s)
    (ht : |ksp x ⬝ᵥ ξ| ≤ 10*s) :
    |dr x ⬝ᵥ Heng.dir (g⁻¹ *ᵥ scan g ξ)| ≤ 1e9*s := by
  let a := g⁻¹ *ᵥ scan g ξ
  let d := ksp a - ξ
  have si : Brace.Initial 11 s := ⟨hs, by norm_num; karith [f.small]⟩
  have sd : size d ≤ 1e6*s := by
    apply size_vector_le (by karith [hs])
    intro k
    have h := (abs_apply_le_size _ k.succ).trans (i.sharp hr ht).2
    rw [Pi.sub_apply, ktx, Fin.cons_succ] at h
    exact h
  have b : |ksp x ⬝ᵥ d| ≤ 1e7*s := by
    vbrace [f.position, sd] si
  have e : dr x ⬝ᵥ a = (srad x)⁻¹ * (ksp x ⬝ᵥ d + ksp x ⬝ᵥ ξ) := by
    nth_rw 1 [← ktx_ksp a]
    rw [dr, ktx_dotProduct, zero_mul, zero_add, smul_dotProduct, ← dotProduct_add]
    simp [d]
  rw [Heng.dir, dotProduct_smul, e, smul_eq_mul]
  brace [b, ht, i.time, hr] si

omit [GenericTheory] in
theorem scan_high {h : Hall K} {x : K4} {g : Geod.Mat4 K} {ξ : KV 3} {μ : K}
    (hs : 0 < h.s)
    (i : ScanInfo h.s x g ξ)
    (radius : srad x ∈ Icc 2 4)
    (high : 0.10 ≤ h.R x)
    (cone : h.Cone μ x ξ) (μb : μ ≤ 0.001) (unit : ξ ⬝ᵥ ξ = 1) :
    |ksp x ⬝ᵥ ξ| ≤ 10*h.s ∧ 0.1 ≤ |scanPeg x g ξ| := by
  obtain ⟨j, k⟩ := query hs (μb.trans (by norm_num)) cone unit radius
    (show OpticK.root g ξ ≠ 0 from by karith [i.root.1])
  refine ⟨by karith [j, hs], ?_⟩
  by_contra! bad
  rcases k with k|k
  · exact not_lt_of_ge k (by brace [μb, high, bad, i.root, radius])
  · exact not_lt_of_ge k.1 (by brace [μb, high])

variable [Request] [Design] [Forecast] [Block] [PiecerAll] [Grain] [Factory]
variable [AxK.Theory]

theorem scan_wall
    {a : Take} {x : K4} {e v b}
    (t : At a.b.hall.s a v e b x)
    {μ ξ} (cone : a.b.hall.Cone μ x ξ) (μb : μ ≤ 0.001) (unit : ξ ⬝ᵥ ξ = 1) :
    let g := a.b.nom v x
    let p := scan g ξ
    p ⬝ᵥ p ≤ 2 ∧
    1e-24 ≤ |p ⬝ᵥ (a.half e v).guide.heading b| ∧
    1e-9 ≤ |p ⬝ᵥ (g⁻¹ *ᵥ (a.half e v).grad b)| := by
  intro g p
  have s := t.signal
  have high : 0.10 ≤ a.b.hall.R x := by
    change 0.10 ≤ (srad x - 3) / a.b.hall.s
    rw [s.site.radius, add_sub_cancel_left, mul_div_cancel_left₀ _ s.pos.ne']
    exact s.site.radial.1
  have i := t.frame.scan_info unit
  obtain ⟨tan, h⟩ := scan_high s.pos i
    (by rw [s.site.radius]; brace [s.site.rad]) high cone μb unit
  refine ⟨i.bound, ?_, ?_⟩
  · apply le_trans _ (t.frame.scan_gap unit t.ray (δ := 0.05) (by norm_num) (by norm_num) ?_).hard
    · brace [s.time]
    · rw [abs_sub_comm]
      refine le_trans ?_ (abs_sub_abs_le_abs_sub ..)
      brace [t.bound, h] s.seed
  · have k := (s.test t.frame i.ray (by rw [i.ratio]; exact h)
      (scan_tangent s.pos t.frame i (by karith [s.site.bound, s.pos]) tan)).1
    have w : p ⬝ᵥ (g⁻¹ *ᵥ (a.half e v).grad b) =
        (a.half e v).grad b ⬝ᵥ (g⁻¹ *ᵥ p) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, t.frame.symm.inv.eq]
    rw [w]
    rw [Heng.dir, dotProduct_smul, smul_eq_mul, abs_mul] at k
    by_contra! bad
    unfold p g at bad
    rw [abs_inv] at k
    have b := i.time
    rw [abs_of_pos (by karith [b.1])] at k
    rw [le_inv_mul_iff₀ (by karith [b.1])] at k
    karith [k, b.1, bad]

end

variable [Request] [Design] [Forecast] [Block] [PiecerAll]
variable [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Desk] [Calendar]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap]
variable [T.Bridge.Outlook] [Geod.RoundTheory] [Margin] [Province.Trust]

theorem small_band [Grain] [Factory] [Casting] {p : Province} {a : Take}
    (hp : p.OK) (ha : a.Valid p) (wa : a.role = .wall) (v x) :
    |a.band v x| ≤ 1e-150 := by
  obtain ⟨_, _, e⟩ := ha.event
  rw [Casting.cast.band wa, e.card]
  have hd := hp.depot.d_pos
  rw [abs_of_pos (pow_pos hd _)]
  have b := hp.depot.d_small
  have l : 2 ≤ 2^4096 := le_self_pow₀ (by decide) (by decide)
  refine (pow_le_pow_of_le_one hd.le (b.trans (by norm_num))
    (l.trans ((Slot.base_step _).le.trans (s_start (by decide))))).trans ?_
  brace [b, hd]

end Fife

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
