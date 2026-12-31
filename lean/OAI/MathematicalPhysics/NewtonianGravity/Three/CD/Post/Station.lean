module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post.Payload
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.StripSpec
public import OAI.MathematicalPhysics.NewtonianGravity.PowerBound
public import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound

/-!
# Stations and scales in transmission

This file sets up call-specific public data (`Station`) and geometric
operations (see “One call” below). First we give scale bounds.

Use `power_bound` in base `scaleL`; this file isolates estimates for the
quantities whose exponents are not already in that form, and the hierarchy
assumptions needed.

* Pick the gateway magnification by a distinction based on the requested
  pitch. For larger pitches we need an adequate magnification to use
  the slider facility. Smaller pitches can be implemented by shifts of
  the tablet itself; use lower magnification. And some pitches are so
  small we can omit them in provisional computations.
* In all cases the wide channel per unit tablet uses a tiny width `Q`,
  while the momentum channel per unit tablet uses a large width `P`.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post
open Filter NC

section
variable (K : Knobs) (n step : ℕ)

def long := ⌈0.000050 / k * K.A * n⌉₊
def short := ⌈0.000012 / k * K.A * n⌉₊
def bigPitch := decide (step ≤ k * long K n)
def tiny := decide (⌈0.825 * K.A * n⌉₊ ≤ step)

def gainDigits := bif bigPitch K n step then long K n else short K n
def mag := k * gainDigits K n step

def F : ℝ := 2 ^ mag K n step
abbrev Q := K.tablet n / F K n step
abbrev P := K.tablet n * F K n step

lemma F_eq : F K n step = (radix : ℝ) ^ gainDigits K n step := by
  rw [F, mag, pow_mul, radix_cast]
end

structure Sep (K : Knobs) : Prop where
  knobs : 0 < K.b ∧ K.b ≤ 0.01 * K.ey ∧ 2 * K.ey ≤ K.ν ∧ K.ν ≤ 0.0000001 * K.A ∧ K.A ≤ 1
  loss (c) : Lab.loss K c ≤ 0.0000001 * K.A

lemma eventually_sep : ∀ᶠ K in hierarchy, Sep K := by
  have h : ∀ᶠ K in hierarchy, K.b ≤ 0.01 * K.ey ∧ 2 * K.ey ≤ K.ν ∧ K.ν ≤ 0.0000001 * K.A ∧
      Lab.para K ≤ 0.0000001 * K.A ∧ Lab.compact K ≤ 0.0000001 * K.A := by knobs
  filter_upwards [h] with K hk
  obtain ⟨a, b, c, d, e⟩ := hk
  refine ⟨⟨K.lo_pos _, a, b, c, K.lo_le_one _⟩, fun _ => ?_⟩
  unfold Lab.loss; split <;> assumption

structure Sizes (K : Knobs) (n step : ℕ) : Prop extends Sep K where
  large : 10 ^ 18 ≤ K.A * n
  pow : PowBase (scaleL n) (K.b / 10000)
  pitch : CE.pitch step ∈ Set.Icc (scaleL n ^ (-1.02 * K.A)) (scaleL n ^ (-K.ey))

private lemma pow_eq (n : ℕ) (r : ℝ) :
    scaleL n ^ r = (2 : ℝ) ^ (r * n) := by
  rw [mul_comm r, Real.rpow_mul (by est), Real.rpow_natCast]

lemma Sep.sizes {K : Knobs} (hs : Sep K) :
    ∀ᶠ n in atTop, ∀ step,
      CE.pitch step ∈ Set.Icc (scaleL n ^ (-1.02 * K.A)) (scaleL n ^ (-K.ey)) → Sizes K n step := by
  have ha := (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < K.A from by positivity)).eventually
    (eventually_ge_atTop (10 ^ 18))
  have hb := (tendsto_natCast_atTop_atTop.const_mul_atTop
    (show 0 < K.b / 10000 from by positivity)).eventually (eventually_ge_atTop 1)
  filter_upwards [ha, hb, eventually_gt_atTop 0] with n ha hb hn step hp
  refine ⟨hs, ha, ⟨one_lt_pow₀ one_lt_two hn.ne', ?_⟩, hp⟩
  rw [pow_eq]
  exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le one_lt_two.le hb)

private lemma pow_le (n k : ℕ) (r : ℝ) :
    (2 : ℝ) ^ k ≤ scaleL n ^ r ↔ k ≤ r * n := by
  rw [pow_eq, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff one_lt_two]

private lemma le_pow (n k : ℕ) (r : ℝ) :
    scaleL n ^ r ≤ (2 : ℝ) ^ k ↔ r * n ≤ k := by
  rw [pow_eq, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff one_lt_two]

variable {K : Knobs} {n step : ℕ}

private lemma ceil_width (x : ℝ) (h : 0 ≤ x) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) ≤ x + 1 :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one h).le⟩

namespace Sizes

variable (s : Sizes K n step)
include s
-- For a uniform API of methods on Sizes
set_option linter.unusedSectionVars false

lemma span_size : 10 ≤ span K n ∧ 87 * span K n ≤ n := by
  rw [← Nat.cast_le (α := ℝ), ← Nat.cast_le (α := ℝ)]
  unfold span
  push_cast
  have h := CK.unitD_bounds K n
  rw [k_val, Nat.cast_ofNat] at h
  constructor
  · est [h.1, s.large]
  · est [h.2, s.large, show K.A ≤ 1 from K.lo_le_one _]

lemma radix_lower (j : ℕ) :
    scaleL n ^ ((0.01 * j) * K.A) ≤ (radix : ℝ) ^ (j * span K n) := by
  rw [radix_cast, ← pow_mul, le_pow, k_val, span]
  push_cast
  have h := CK.unitD_bounds K n
  rw [k_val, Nat.cast_ofNat] at h
  est [h.1]

lemma radix_upper (j : ℕ) (hj : j ≤ 90) :
    (radix : ℝ) ^ (j * span K n) ≤ scaleL n ^ ((0.01 * j + 0.0000001) * K.A) := by
  rw [radix_cast, ← pow_mul, pow_le, k_val, span]
  push_cast
  have h := CK.unitD_bounds K n
  rw [k_val, Nat.cast_ofNat] at h
  est [h.2, s.large, show (j : ℝ) ≤ 90 from by exact_mod_cast hj]

lemma mass_lower (j : ℕ) (hj : j ≤ 79) :
    scaleL n ^ ((0.01 * j + 0.014) * K.A) ≤ (2 : ℝ) ^ (15 * CK.unitB K n + b * (j * span K n)) := by
  rw [le_pow, CK.unitB, b_val, span]
  push_cast
  have h := CK.unitD_bounds K n
  rw [k_val, Nat.cast_ofNat] at h
  est [h.1, s.large, show (j : ℝ) ≤ 79 from by exact_mod_cast hj]

lemma width_lower : scaleL n ^ K.ν ≤ (2 : ℝ) ^ K.width n :=
  le_pow_ceil ..

lemma gainDigits_le : gainDigits K n step ≤ CK.unitD K n := by
  unfold gainDigits short long CK.unitD
  cases bigPitch K n step <;> apply Nat.ceil_mono <;>
    est [show 0 < K.A from by positivity, show (0 : ℝ) < k from Nat.cast_pos.mpr k_pos]

lemma mag_le : mag K n step ≤ k * n := by
  have h := s.span_size
  unfold span at h
  exact Nat.mul_le_mul_left _ (s.gainDigits_le.trans (by omega))

lemma mag_large : 0.000012 * K.A * n ≤ (mag K n step : ℝ) := by
  rw [mag, Nat.cast_mul, k_val, Nat.cast_ofNat]
  unfold gainDigits short long
  rw [k_val, Nat.cast_ofNat]
  cases bigPitch K n step
  · dsimp only [Bool.cond_false]
    est [Nat.le_ceil (0.000012 / 16384 * K.A * n)]
  · dsimp only [Bool.cond_true]
    est [Nat.le_ceil (0.000050 / 16384 * K.A * n), show 0 < K.A from by positivity]

lemma tab_mag : K.tabBits n ≤ mag K n step := by
  refine Nat.ceil_le.mpr (le_trans ?_ s.mag_large)
  est [show 0 < K.A from by positivity]

lemma mag_four : 4 ≤ mag K n step := by
  rw [← Nat.cast_le (α := ℝ), Nat.cast_ofNat]
  est [s.mag_large, s.large]

lemma F_lower : scaleL n ^ (0.000012 * K.A) ≤ F K n step :=
  (le_pow ..).mpr s.mag_large

lemma F_short (h : bigPitch K n step = false) : F K n step ≤ scaleL n ^ (0.000013 * K.A) := by
  rw [F, pow_le, mag, gainDigits, h, Bool.cond_false, short, Nat.cast_mul, k_val, Nat.cast_ofNat]
  est [(ceil_width (0.000012 / 16384 * K.A * n) (by positivity)).2, s.large]

lemma F_upper : F K n step ≤ scaleL n ^ (0.000051 * K.A) := by
  cases h : bigPitch K n step
  · refine (s.F_short h).trans (Real.rpow_le_rpow_of_exponent_le s.pow.one_lt.le ?_)
    est [s.knobs]
  rw [F, pow_le, mag, gainDigits, h, Bool.cond_true, long, Nat.cast_mul, k_val, Nat.cast_ofNat]
  est [(ceil_width (0.000050 / 16384 * K.A * n) (by positivity)).2, s.large]

lemma t_lower : scaleL n ^ (-0.0000101 * K.A) ≤ K.tablet n := by
  rw [Knobs.tablet, neg_mul, Real.rpow_neg s.pow.pos.le]
  refine inv_anti₀ (by positivity) ?_
  rw [pow_le, Knobs.tabBits]
  est [s.large, (ceil_width (0.00001 * K.A * n) (by positivity)).2]

lemma t_upper : K.tablet n ≤ scaleL n ^ (-0.00001 * K.A) := by
  rw [neg_mul]; exact grain_le ..

lemma big_step (h : bigPitch K n step = true) : step ≤ mag K n step := by
  rw [mag, gainDigits, h, Bool.cond_true]
  exact of_decide_eq_true h

lemma small_pitch (h : bigPitch K n step = false) :
    CE.pitch step ≤ scaleL n ^ (-0.000050 * K.A) := by
  rw [CE.pitch, neg_mul, Real.rpow_neg s.pow.pos.le]
  apply inv_anti₀ (s.pow.rpow_pos _)
  rw [le_pow]
  have le : k * long K n ≤ step := (not_le.mp (of_decide_eq_false h)).le
  refine le_trans ?_ (Nat.cast_le.mpr le)
  rw [long, Nat.cast_mul, k_val, Nat.cast_ofNat]
  est [Nat.le_ceil (0.000050 / 16384 * K.A * n)]

lemma tiny_pitch (h : tiny K n step = true) : CE.pitch step ≤ scaleL n ^ (-0.825 * K.A) := by
  rw [CE.pitch, neg_mul, Real.rpow_neg s.pow.pos.le]
  exact inv_anti₀ (s.pow.rpow_pos _) ((le_pow ..).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (of_decide_eq_true h))))

lemma not_tiny_pitch (h : tiny K n step = false) :
    scaleL n ^ (-0.825 * K.A) ≤ CE.pitch step := by
  rw [CE.pitch, neg_mul, Real.rpow_neg s.pow.pos.le]
  exact inv_anti₀ (by positivity) ((pow_le ..).mpr
    (Nat.lt_ceil.mp (not_le.mp (of_decide_eq_false h))).le)

lemma tiny_small (h : tiny K n step = true) : bigPitch K n step = false := by
  apply Bool.eq_false_iff.mpr
  intro hb
  have lt : CE.pitch step * F K n step < 1 := by
    power_bound s.pow [s.tiny_pitch h, s.F_upper]
    all_goals first | (unfold F; positivity) | (unfold CE.pitch; positivity) | est [s.knobs]
  rw [CE.pitch, F, inv_mul_lt_iff₀ (by positivity), mul_one] at lt
  exact lt.not_ge (pow_le_pow_right₀ one_le_two (s.big_step hb))

lemma step_lb : 4 ≤ step := by
  have small : CE.pitch step ≤ 1 / 16 := by
    power_bound s.pow [s.pitch.2]
    all_goals first | positivity | (unfold CE.pitch; positivity) | est [s.knobs]
  rw [CE.pitch, one_div] at small
  have h := (inv_le_inv₀ (by positivity) (by positivity)).mp small
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num] at h
  exact (pow_le_pow_iff_right₀ one_lt_two).mp h

lemma step_ub : step ≤ 2 * n := by
  have h := s.pitch.1
  rw [neg_mul, Real.rpow_neg s.pow.pos.le, CE.pitch,
    inv_le_inv₀ (s.pow.rpow_pos _) (by positivity), pow_le] at h
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat]
  est [s.knobs, h]

end Sizes

/-- Shortcut for scalar comparisons at given sizes. Adds both power bounds on F,
tablet and pitch to the supplied power_bound hint lists (upper, lower). Uses the
third list for comparing exponents. -/
scoped syntax &"pb" ppSpace term:max (ppSpace "[" term,* "]")?
  (ppSpace "[" term,* "]")? (ppSpace "[" term,* "]")? : tactic

macro_rules
  | `(tactic| pb $s $[[$upper,*]]? $[[$lower,*]]? $[[$exps,*]]?) => do
    let u := upper.map (·.getElems) |>.getD #[]
    let l := lower.map (·.getElems) |>.getD #[]
    let e := exps.map (·.getElems) |>.getD #[]
    let u := u ++ #[← `(($s).F_upper), ← `(($s).t_upper), ← `(($s).pitch.2)]
    let l := l ++ #[← `(($s).F_lower), ← `(($s).t_lower), ← `(($s).pitch.1)]
    let e := e ++ #[← `(($s).knobs)]
    `(tactic|
      (power_bound ($s).pow
        [$u,*]
        [$l,*] <;>
       first
       | (have := radix_cast_pos
          try simp only [P, Q, F, Knobs.tablet, CE.pitch, scaleL]
          positivity)
       | est [$e,*]))

lemma F_pos : 0 < F K n step := by unfold F; positivity
lemma Q_pos : 0 < Q K n step := div_pos (K.tablet_pos _) F_pos
lemma P_pos : 0 < P K n step := mul_pos (K.tablet_pos _) F_pos

lemma Sizes.one_le_P (s : Sizes K n step) : 1 ≤ P K n step := by pb s

section
variable {α : Type} {C : Ctx α} {m : NC.Mode} (K : Knobs) {f : Filter α}
variable {u n j : α → ℕ}

@[nc] lemma runs_long (hn : Runs m C n) :
    Runs m C (fun a => long K (n a)) := by
  unfold long
  nc

@[nc] lemma runs_short (hn : Runs m C n) :
    Runs m C (fun a => short K (n a)) := by
  unfold short
  nc

@[nc] lemma runs_bigPitch (hn : Runs m C n) (hj : Runs m C j) :
    Runs m C (fun a => bigPitch K (n a) (j a)) := by
  unfold bigPitch
  nc

@[nc] lemma runs_tiny (hn : Runs m C n) (hj : Runs m C j) :
    Runs m C (fun a => tiny K (n a) (j a)) := by
  unfold tiny
  nc

@[nc] lemma poly_long (pn : NC.IsPoly f u n) :
    NC.IsPoly f u (fun a => long K (n a)) := by
  unfold long
  nc

@[nc] lemma poly_short (pn : NC.IsPoly f u n) :
    NC.IsPoly f u (fun a => short K (n a)) := by
  unfold short
  nc

@[nc] lemma runs_gainDigits (hn : Runs m C n) (hj : Runs m C j) :
    Runs m C (fun a => gainDigits K (n a) (j a)) := by
  unfold gainDigits
  nc

@[nc] lemma poly_gainDigits (pn : NC.IsPoly f u n) :
    NC.IsPoly f u (fun a => gainDigits K (n a) (j a)) := by
  unfold gainDigits
  refine ((poly_long K pn).max (poly_short K pn)).mono (.of_forall fun a => ?_)
  cases bigPitch K (n a) (j a)
  · exact le_max_right ..
  · exact le_max_left ..

@[nc] lemma runs_mag (hn : Runs m C n) (hj : Runs m C j) :
    Runs m C (fun a => mag K (n a) (j a)) := by
  unfold mag
  nc

@[nc] lemma poly_mag (pn : NC.IsPoly f u n) :
    NC.IsPoly f u (fun a => mag K (n a) (j a)) := by
  unfold mag
  nc

@[nc] lemma runsQ_F (hn : Runs m C n) (pn : C.Poly n) (hj : Runs m C j) :
    RunsQ m C (fun a => F K (n a) (j a)) := by
  unfold F
  nc

@[nc] lemma runsQ_Q (hn : Runs m C n) (pn : C.Poly n) (hj : Runs m C j) :
    RunsQ m C (fun a => Q K (n a) (j a)) := by
  unfold Q
  nc

@[nc] lemma runsQ_P (hn : Runs m C n) (pn : C.Poly n) (hj : Runs m C j) :
    RunsQ m C (fun a => P K (n a) (j a)) := by
  unfold P
  nc

@[nc] lemma runsR_F (hn : Runs m C n) (pn : C.Poly n) (hj : Runs m C j) :
    RunsR m C (fun a => F K (n a) (j a)) := by
  apply RunsQ.runsR
  nc

@[nc] lemma runsR_Q (hn : Runs m C n) (pn : C.Poly n) (hj : Runs m C j) :
    RunsR m C (fun a => Q K (n a) (j a)) := by
  apply RunsQ.runsR
  nc

@[nc] lemma runsR_P (hn : Runs m C n) (pn : C.Poly n) (hj : Runs m C j) :
    RunsR m C (fun a => P K (n a) (j a)) := by
  apply RunsQ.runsR
  nc

@[scoped nc] lemma runsR_pitch (hj : Runs m C j) (pj : C.Poly j) :
    RunsR m C (fun a => CE.pitch (j a)) := by
  apply RunsQ.runsR
  unfold CE.pitch
  nc

end
end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post

/-!
## One call

Station public data: the gateway scale, call, and port pad positions
before any slide shift. We give formulas for the following coordinate
operations in both orientations:

* write a stripe as a wide position;
* crossed solve for two wide positions produces the two momenta (we
  normally want them normalized to tablet capacity);
* direct solve from near position and momentum produces far position.

True = sending side as in `Lab`. The working coordinates of both
positions use the q axes, even though the stripe eventually used for
the receiving side is the static p stripe.

We provide geometry/accuracy bounds for safe settings, separately NC
lemmas for these operations. No recovery or choice of centers yet.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post
open NC Filter Two Final
open Lab (pick)

/-- Public data. -/
structure Station (D : Dim) {A : CB.Alphabet D.d} {E : CB.Engine A} (l : Lab E)
    (K : Knobs) where
  n : ℕ
  step : ℕ
  call : Lab.Call
  origin : PC D.d

namespace Station

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {l : Lab E} {K : Knobs}
variable (t : Station D l K)

def base (s : Setting D) : Bool → Words D.d :=
  basic K t.n (gainDigits K t.n t.step) s

def shift (side bit : Bool) : Rn D.d :=
  if t.call = Lab.slider ∧ side = true ∧ bit = true
  then Pi.single l.axis (CE.pitch t.step) else 0

def write (side bit : Bool) (u : Words D.d) : Rn D.d :=
  pick side t.origin + t.shift side bit + Q K t.n t.step • value (87 * span K t.n) u

def pair (bit : Bool) (u : Bool → Words D.d) : PC D.d :=
  (t.write true bit (u true), t.write false bit (u false))

def param (s : Setting D) : Param := (l.j, s.mass K t.n)

def point (s : Setting D) (bit : Bool) (u : Bool → Words D.d) : Lab.Cross D.d :=
  (t.param s, t.pair bit u)

def narrow (z : Lab.Cross D.d) : PC D.d := (l.raw t.call).narrow t.n z

def reply (side : Bool) (z : Lab.Cross D.d) : Rn D.d :=
  (P K t.n t.step)⁻¹ • pick side (t.narrow z)

def direct (side : Bool) (x : Loc D.d) : Rn D.d :=
  (((l.raw t.call).link.act side t.n).f x).1

def loc (side : Bool) (z : Lab.Cross D.d) : Loc D.d :=
  (z.1, pick side z.2, pick side (t.narrow z))

def domain (side : Bool) : Set (Loc D.d) :=
  (l.raw t.call).link.dom side t.n

lemma reply_scale (side) (z) :
    P K t.n t.step • t.reply side z = pick side (t.narrow z) :=
  smul_inv_smul₀ P_pos.ne' _

lemma shift_false (side) : t.shift side false = 0 := by simp [shift]

lemma shift_small (side bit) : ‖t.shift side bit‖ ≤ CE.pitch t.step := by
  have h : 0 ≤ CE.pitch t.step := by unfold CE.pitch; positivity
  unfold shift
  split
  · rw [Pi.norm_single, Real.norm_of_nonneg h]
  · rwa [norm_zero]

lemma dist_write (side bit) (u v) :
    dist (t.write side bit u) (t.write side bit v) =
      Q K t.n t.step * dist (value (87 * span K t.n) u) (value (87 * span K t.n) v) := by
  rw [write, write, dist_add_left, dist_smul₀, Real.norm_of_nonneg Q_pos.le]

lemma pick_pair (side bit) (u) : pick side (t.pair bit u) = t.write side bit (u side) := by
  cases side <;> rfl

lemma dist_pc {d : ℕ} {x y : PC d} {r : ℝ}
    (h : ∀ side, dist (pick side x) (pick side y) ≤ r) : dist x y ≤ r :=
  max_le (h true) (h false)

lemma dist_pick {d : ℕ} (side) (x y : PC d) :
    dist (pick side x) (pick side y) ≤ dist x y := by
  rw [Prod.dist_eq]
  cases side
  · exact le_max_right ..
  · exact le_max_left ..

lemma norm_pick {d : ℕ} (side) (x : PC d) : ‖pick side x‖ ≤ ‖x‖ := by
  cases side
  · exact le_max_right ..
  · exact le_max_left ..

/-! ## Geometry -/

structure Safe (s : Setting D) : Prop where
  size : Sizes K t.n t.step
  pad : dist t.origin (l.wides t.call) ≤ (2 ^ K.width t.n)⁻¹
  fits : s.Fits K t.n
  mass : dist (s.mass K t.n) l.ref.2 ≤ scaleL t.n ^ (-1.0399 * K.A)
  room : CK.Room K t.n
  rad : scaleL t.n ^ (-0.5 * K.ey) ≤ l.rad
  raw : (l.raw t.call).Bounds l.g K.b (Lab.loss K t.call) (l.cross t.call) t.n

namespace Safe

variable {t} {s : Setting D} (h : t.Safe s)
include h

lemma short (side) : Short (79 * span K t.n) (t.base s side) :=
  short_basic h.size.gainDigits_le s side

lemma wide (bit u) :
    dist (t.pair bit u) (l.wides t.call) ≤ scaleL t.n ^ (-0.9 * K.ey) := by
  refine dist_pc fun side => ?_
  rw [pick_pair, write, add_assoc, dist_eq_norm, add_sub_right_comm]
  have pad := (dist_pick side _ _).trans h.pad
  rw [dist_eq_norm] at pad
  pb h.size [pad, t.shift_small side bit, norm_value (87 * span K t.n) (u side)] [h.size.width_lower]

lemma near {z bit u}
    (hz : dist z (t.point s bit u) ≤ scaleL t.n ^ (-0.000001 * K.A)) : z ∈ l.cross t.call := by
  have center : dist (t.point s bit u) (l.center t.call) ≤ scaleL t.n ^ (-0.9 * K.ey) := by
    refine max_le ?_ (h.wide bit u)
    change dist (t.param s) l.ref ≤ _
    refine max_le ?_ (h.mass.trans ?_)
    · change dist l.j l.j ≤ _
      rw [dist_self]
      exact (h.size.pow.rpow_pos _).le
    · pb h.size
  refine (dist_triangle z (t.point s bit u) _).trans (le_trans ?_ h.rad)
  pb h.size [hz, center]

lemma mem (bit u) : t.point s bit u ∈ l.cross t.call :=
  h.near (by rw [dist_self]; exact (h.size.pow.rpow_pos _).le)

variable {z : Lab.Cross D.d}

lemma small (hz : z ∈ l.cross t.call) :
    ‖t.narrow z‖ ≤ scaleL t.n ^ (-K.b / 2) :=
  (h.raw.narrow z hz).norm_le (h.size.pow.rpow_pos _)

private lemma ip : ‖(P K t.n t.step)⁻¹‖ ≤ 1 := by
  rw [norm_inv, Real.norm_of_nonneg P_pos.le]
  exact inv_le_one_of_one_le₀ h.size.one_le_P

lemma reply_small (side) (hz : z ∈ l.cross t.call) : ‖t.reply side z‖ ≤ 1 / 128 := by
  rw [reply, norm_smul]
  pb h.size [h.ip, (norm_pick side _).trans (h.small hz)]

private lemma half :
    scaleL t.n ^ (-0.000001 * K.A) ≤ scaleL t.n ^ (-Lab.loss K t.call) / 2 := by
  pb h.size [] [] [h.size.loss t.call]

private lemma lip {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : V → Y} {x y : V} {e : ℝ}
    (hb : ABound (scaleL t.n ^ (-Lab.loss K t.call)) f x (scaleL t.n ^ e))
    (he : e ≤ 0.0000001 * K.A)
    (hy : dist y x ≤ scaleL t.n ^ (-0.000001 * K.A)) :
    dist (f y) (f x) ≤ scaleL t.n ^ (0.000001 * K.A) * dist y x := by
  have pos := h.size.pow.rpow_pos (-Lab.loss K t.call)
  refine (hb.lip (half_lt_self pos) (hy.trans h.half)
    (Metric.mem_closedBall_self (half_pos pos).le)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  rw [sub_half]
  pb h.size [] [] [he, h.size.loss t.call]

lemma reply_lip (side) (hz : z ∈ l.cross t.call) {y}
    (hy : dist y z ≤ scaleL t.n ^ (-0.000001 * K.A)) :
    dist (t.reply side y) (t.reply side z) ≤ scaleL t.n ^ (0.000001 * K.A) * dist y z := by
  rw [reply, reply, dist_smul₀]
  refine (mul_le_of_le_one_left dist_nonneg h.ip).trans ((dist_pick side _ _).trans ?_)
  exact h.lip (h.raw.narrow z hz) (by est [h.size.knobs]) hy

lemma reaches (side) (hz : z ∈ l.cross t.call) {x}
    (hx : dist x (t.loc side z) ≤ scaleL t.n ^ (-0.000001 * K.A)) : x ∈ t.domain side :=
  h.raw.reaches side z hz
    (hx.trans (h.half.trans (half_le_self (h.size.pow.rpow_pos _).le)))

private lemma match_direct (side) (hz : z ∈ l.cross t.call) :
    t.direct side (t.loc side z) = pick (!side) z.2 := by
  have hfull : ((l.raw t.call).link.act side t.n).eval (t.loc side z) = t.loc (!side) z := by
    have fwd : ((l.raw t.call).link.iso t.n).eval (t.loc true z) = t.loc false z :=
      h.raw.match_eq z hz
    cases side
    · rw [← fwd]; exact Arr.eval_inv_eval ..
    · exact fwd
  exact congrArg (·.2.1) hfull

lemma direct_lip (side) (hz : z ∈ l.cross t.call) {x}
    (hx : dist x (t.loc side z) ≤ scaleL t.n ^ (-0.000001 * K.A)) :
    dist (t.direct side x) (pick (!side) z.2) ≤
      scaleL t.n ^ (0.000001 * K.A) * dist x (t.loc side z) := by
  have hd : t.loc side z ∈ t.domain side :=
    h.reaches side hz (by rw [dist_self]; exact (h.size.pow.rpow_pos _).le)
  have hr := h.lip (h.raw.link.control side _ hd).bound (h.size.loss _) hx
  rw [← h.match_direct side hz]
  rw [Prod.dist_eq] at hr
  have h1 := (max_le_iff.mp hr).1
  rw [Prod.dist_eq] at h1
  exact (max_le_iff.mp h1).1

end Safe

/-! ## Prediction -/

variable {α : Type} {C : Ctx α} {m : NC.Mode}

@[nc_pred] structure Easy (C : Ctx α) (t : α → Station D l K) : Prop where
  lab : l.Good K
  large : Large C (fun a => (t a).n)
  step : Runs .nc C (fun a => (t a).step)
  poly : C.Poly (fun a => (t a).step)
  call : Runs .nc C (fun a => (t a).call)
  origin : RunsR .nc C (fun a => (t a).origin)

attribute [nc] Easy.poly

@[scoped nc] lemma runsR_pick {d : ℕ} (side) {v : α → PC d} (hv : RunsR m C v) :
    RunsR m C (fun a => pick side (v a)) := by
  cases side
  · exact hv.snd
  · exact hv.fst

private lemma parallel
    {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Coord V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
    (s : Lab.Call → ℕ → Set V) (f : Lab.Call → ℕ → V → Y)
    (par : ∀ c, Lab.Parallel (s c) (f c))
    {n} (hn : Large C n) {call} (hc : Runs .nc C call)
    {x} (hx : RunsR .nc C x) (mem : ∀ᶠ a in C.l, x a ∈ s (call a) (n a)) :
    RunsR .nc C (fun a => f (call a) (n a) (x a)) := by
  obtain rfl := hn.eq
  apply RunsR.finite_cases hc
  intro c
  refine (par c (C := C.on {a | call a = c}) (hn.tendsto.mono_left inf_le_left) (hx.on _)
    (C.eventually_on.mpr (mem.mono ?_))).congr (C.mem_on.mono ?_)
  · rintro a h (rfl : call a = c)
    exact h
  · rintro a (rfl : call a = c)
    rfl

namespace Easy

variable {t : α → Station D l K} (e : Easy C t)
variable {s : α → Setting D} {bit : α → Bool} {u : α → Words D.d} {v : α → Bool → Words D.d}

include e

lemma lift {β : Type} {B : Ctx β} {i} (h : Ext C B i) :
    Easy B (fun b => t (i b)) :=
  ⟨e.lab, e.large.lift h, e.step.lift h, by nc [e.poly], e.call.lift h, e.origin.lift h⟩

@[nc] lemma runs_n : Runs m C (fun a => (t a).n) := e.large.runs
@[nc] lemma poly_n : C.Poly (fun a => (t a).n) := e.large.poly
@[nc] lemma runs_step : Runs m C (fun a => (t a).step) := e.step.up
@[nc] lemma runs_call : Runs m C (fun a => (t a).call) := e.call.up
@[nc] lemma runs_origin : RunsR m C (fun a => (t a).origin) := e.origin.up

@[nc] lemma runs_base (hs : Runs m C s) :
    Runs m C (fun a => (t a).base (s a)) := by
  unfold base
  nc

@[nc] lemma runsR_shift (side) (hb : Runs m C bit) :
    RunsR m C (fun a => (t a).shift side (bit a)) := by
  unfold shift
  nc

@[nc] lemma runsR_write (side) (hb : Runs m C bit) (hu : Runs m C u) :
    RunsR m C (fun a => (t a).write side (bit a) (u a)) := by
  unfold write
  nc

@[nc] lemma runsR_pair (hb : Runs m C bit) (hv : Runs m C v) :
    RunsR m C (fun a => (t a).pair (bit a) (v a)) := by
  unfold pair
  nc

lemma spin : RunsR m C (fun _ => l.j) := by
  obtain ⟨q, hq⟩ := e.lab.j_rat
  rw [hq]
  exact RunsR.real_ratCast q

@[nc] lemma runsR_point (hs : Runs m C s) (hb : Runs m C bit) (hv : Runs m C v) :
    RunsR m C (fun a => (t a).point (s a) (bit a) (v a)) := by
  unfold point param
  refine RunsR.pair (.pair e.spin ?_) (e.runsR_pair hb hv)
  unfold Setting.mass
  apply RunsR.pair <;> apply RunsQ.runsR <;> nc

lemma reply_runs (side) {z} (hz : RunsR .nc C z)
    (mem : ∀ᶠ a in C.l, z a ∈ l.cross (t a).call) :
    RunsR .nc C (fun a => (t a).reply side (z a)) := by
  have hn : RunsR .nc C (fun a => (t a).narrow (z a)) :=
    parallel (fun c _ => l.cross c) (fun c => (l.raw c).narrow)
      (fun c => (e.lab.predict.raw c).narrow) e.large e.call hz mem
  unfold reply
  exact RunsR.smul (RunsQ.runsR (by nc)) (by nc)

lemma direct_runs (side) {x} (hx : RunsR .nc C x)
    (mem : ∀ᶠ a in C.l, x a ∈ (t a).domain side) :
    RunsR .nc C (fun a => (t a).direct side (x a)) := by
  have hd := parallel (fun c => (l.raw c).link.dom side)
    (fun c n => CE.readout (l.g n) ((l.raw c).link.act side n))
    (fun c => (e.lab.predict.raw c).link side) e.large e.call hx mem
  exact hd.fst.fst

end Easy
end Station
end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post
