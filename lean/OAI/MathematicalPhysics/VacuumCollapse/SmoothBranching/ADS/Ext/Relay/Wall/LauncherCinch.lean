module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Turn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Course

/-!
# Rigging a wall pencil

Coordinates and aperture markers, used both in construction (making
pencils) and applications (making connections in spacetime).

The angular labels `Param`, normalization and travel are as in
`Wall.Course`. On the other side, the cylinder coordinates `Coord`
include the scaled tile coordinate and affine ruling parameter.
We give a fixed identification (independent even of nomination). The
aperture, hinge, etc. are explicit in these coordinates.

`Cinch` gives geometric access through this rig: positions, directions,
tile gradients. See also `Stagecast.Ward` for the calibration criteria.
As in ADS, one copy includes both hemispheres (implemented as the
two wings).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc DSL Ops Set

/-- Numerical parameters, where `w` is a width (aperture trim),
`ν` a hinge width, `ℓ` a small pitch angle parameter and `k`
a tile frequency factor near one. -/
structure Rig (A : Type) where
  p : A
  s : A
  copy : Copy
  south : Bool
  w : A
  ν : A
  ℓ : A
  k : A

namespace Rig
section
variable {A : Type} [Field A] [Ops A] (r : Rig A)

/-- A smooth clamp into [0.01, 2], agreeing on [0.02, 1.99]. -/
def clamp (x : A) : A :=
  let y := rise (100*x-1) * rise (200-100*x)
  1 + y*(x-1)

/-- Rate of increase of angular time with affine parameter. -/
def pace (a : A) : A := 1 / (9 * clamp ((sin a - r.ℓ) / r.p))

def start (a : A) : A := hoist r.p r.copy a

def time (a z : A) : A := r.start a + r.pace a * z

def tick (a t : A) : A := (t - r.start a) / r.pace a

/-- The tile form in parameter coordinates. -/
def form (b : Vec A) : A := b 2 / sqrt 27 + r.copy.sign * r.ℓ * b 0

def pack (b : Vec A) : Launch A := ![b 0, b 1, r.s * r.form b]

def unpack (l : Launch A) : Vec A :=
  ![l 0, l 1, sqrt 27 * (l 2 / r.s - r.copy.sign * r.ℓ * l 0)]

def encode (z : Param A) : Coord A := (r.pack z.1, r.tick (z.1 1) z.2)

def parse (b : Coord A) : Param A := (r.unpack b.1, r.time (b.1 1) b.2)

def tile (l : Launch A) : A := r.k * (l 2 / r.s)

/-! ## Stencils

Thresholds in units of `w`, measured inwards from the aperture
boundaries. Time thresholds in angular time since turn.
-/

def lo (a : A) := a - low r.p r.copy

def hi (a : A) := high r.p r.copy - a

def bar (d a : A) : A :=
  rise (2 * (r.lo a / r.w - d)) * rise (2 * (r.hi a / r.w - d))

def clock (u t : A) : A :=
  rise (1 + 1000 * (u^2 - t^2))

def stencil (d u : A) (b : Coord A) : A :=
  r.bar d (b.1 1) * clock u (r.parse b).2

def shine (l : Launch A) : A := r.bar 49 (l 1)
def canvas := r.stencil 48 1.137
def light := r.stencil 47 1.139
def mark := r.stencil 46 1.142
def flag := r.stencil 45 1.145
def haze := r.stencil 44 1.148
def label := r.stencil 43 1.151
def ink := r.stencil 42 1.153

def hinge (b : Coord A) : A := rise (0.5 + b.2/r.ν)

def plus (b : Coord A) : A := rise (2 - b.2/r.ν)

def minus (b : Coord A) : A := rise (2 + b.2/r.ν)

def tagSide (j : Branch) : Bool := decide (j = 1)

/-! ## Bounds -/

end
variable [Zoom] (r : Rig K)

def tag (j : Branch) (b : Coord K) : K :=
  r.label b * Turn.val (tagSide j) (b.1 0 / (2*K.pi))

structure OK : Prop where
  p_pos : 0 < r.p
  small : r.p ≤ 0.001
  s_pos : 0 < r.s
  w_pos : 0 < r.w
  ν_pos : 0 < r.ν
  ν_small : r.ν ≤ 0.001
  pitch : r.ℓ ∈ Icc (0.009*r.p) (0.011*r.p)
  frequency : r.k ∈ Icc 0.9 1.1

theorem rise_range (x : K) : rise x ∈ Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

theorem rise_out {x : K} (h : 0 < rise x) : 0 < x :=
  lt_of_not_ge fun g => h.ne' (K.smoothTransition.zero_of_nonpos g)

theorem rise_in {x : K} (h : 1 ≤ x) : rise x = 1 :=
  K.smoothTransition.one_of_one_le h

theorem mul_unit {x y : K} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : x*y ∈ Icc (0 : K) 1 :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

theorem clamp_range (x : K) : clamp x ∈ Icc 0.01 2 := by
  let y := rise (100*x-1) * rise (200-100*x)
  change _ ≤ 1 + y*(x-1) ∧ 1 + y*(x-1) ≤ _
  obtain ⟨a,b⟩ : y ∈ Icc 0 1 := mul_unit (rise_range _) (rise_range _)
  rcases a.eq_or_lt with z|h
  · rw [← z]
    constructor <;> karith
  have l := rise_out (pos_of_mul_pos_left h (rise_range _).1)
  have u := rise_out (pos_of_mul_pos_right h (rise_range _).1)
  constructor
  · karith [l*a,b]
  · karith [u*a,b]

theorem clamp_eq {x : K} (hx : x ∈ Icc 0.02 1.99) : clamp x = x := by
  cases hx with
  | intro l u =>
    simp only [clamp]
    rw [rise_in (by karith [l]),rise_in (by karith [u])]
    karith

theorem pace_range (a) : r.pace a ∈ Icc 0.05 12 := by
  unfold pace
  obtain ⟨l,u⟩ := clamp_range ((sin a - r.ℓ) / r.p)
  constructor
  · apply (le_div_iff₀ (by karith [l])).mpr
    karith [u]
  · apply (div_le_iff₀ (by karith [l])).mpr
    karith [l]

theorem pace_pos (a) : 0 < r.pace a :=
  lt_of_lt_of_le (by karith) (r.pace_range a).1

variable {r}

theorem OK.start_abs (h : r.OK) (a) : |r.start a| ≤ 0.5 := by
  unfold start hoist
  obtain ⟨l,u⟩ := rise_range (10 * (a/r.p - 0.75))
  obtain ⟨m,v⟩ := rise_range (50 * (0.38 - a/r.p))
  have e : |rise (10 * (a/r.p - 0.75)) - rise (50 * (0.38 - a/r.p))| ≤ 1 :=
    abs_le.mpr ⟨by karith [l,v], by karith [u,m]⟩
  have s : |(r.copy.sign : K)| = 1 := by cases r.copy <;> simp [Copy.sign]
  change |_ * (r.p.sqrt * r.p) * _| ≤ _
  rw [abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) e).trans
  have a := K.sqrt_pos.mpr h.p_pos
  have b : r.p.sqrt ≤ 0.04 := by
    by_contra! g
    karith [g*g,g,K.sq_sqrt h.p_pos.le,h.small]
  rw [abs_mul, abs_mul, s, abs_of_pos (mul_pos a h.p_pos), abs_of_pos (show (0:K)<6600 by karith)]
  karith [mul_le_mul b h.small h.p_pos.le (by karith)]

theorem OK.unpack_pack (h : r.OK) (l : Vec K) : r.unpack (r.pack l) = l := by
  have t : 0 < (sqrt 27 : K) := K.sqrt_pos.mpr (by karith)
  simp [pack,form,unpack,mul_div_cancel_left₀ _ h.s_pos.ne', mul_div_cancel₀ _ t.ne']
  ext i; fin_cases i <;> rfl

theorem OK.pack_unpack (h : r.OK) (l : Launch K) : r.pack (r.unpack l) = l := by
  have t : 0 < (sqrt 27 : K) := K.sqrt_pos.mpr (by karith)
  simp [pack,form,unpack,mul_div_cancel_left₀ _ t.ne', mul_div_cancel₀ _ h.s_pos.ne']
  ext i; fin_cases i <;> rfl

theorem tick_time (r : Rig K) (a t) : r.tick a (r.time a t) = t := by
  simp [tick,time,mul_div_cancel_left₀ _ (r.pace_pos a).ne']

theorem time_tick (r : Rig K) (a t) : r.time a (r.tick a t) = t := by
  simp [tick,time,mul_div_cancel₀ _ (r.pace_pos a).ne']

theorem OK.parse_encode (h : r.OK) (z) : r.parse (r.encode z) = z :=
  Prod.ext (h.unpack_pack z.1) (r.time_tick (z.1 1) z.2)

theorem OK.encode_parse (h : r.OK) (b) : r.encode (r.parse b) = b :=
  Prod.ext (h.pack_unpack b.1) (r.tick_time (b.1 1) b.2)

theorem OK.tile_pack (h : r.OK) (l) : r.tile (r.pack l) = r.k * r.form l := by
  simp [tile,pack,mul_div_cancel_left₀ _ h.s_pos.ne']

variable (r)

/-- Enough room in angle. -/
def inside (d a : K) : Prop := d*r.w ≤ r.lo a ∧ d*r.w ≤ r.hi a

/-- Enough room in angle and time. -/
structure Zone (d u : K) (z : Param K) : Prop where
  angle : r.inside d (z.1 1)
  time : |z.2| ≤ u

theorem bar_range (d a) : r.bar d a ∈ Icc 0 1 :=
  mul_unit (rise_range _) (rise_range _)

theorem clock_range (u t : K) : clock u t ∈ Icc 0 1 := rise_range _

theorem stencil_range (d u b) : r.stencil d u b ∈ Icc 0 1 :=
  mul_unit (r.bar_range _ _) (clock_range ..)

theorem tag_range (j b) : r.tag j b ∈ Icc 0 1 :=
  mul_unit (r.stencil_range ..) (Turn.range ..)

theorem clock_eq {u t : K} (h : |t| ≤ u) : clock u t = 1 := by
  apply rise_in
  obtain ⟨m,n⟩ := abs_le.mp h
  karith [m*n]

theorem clock_clear {u t : K} (hu : 1 ≤ u) (h : 0 < clock u t) :
    |t| ≤ u + 0.001 := by
  have e := rise_out h
  by_contra! g
  karith [e,hu,g*hu,g*g,g,sq_abs t]

theorem clock_le {u s t : K} (h : |s| ≤ |t|) : clock u t ≤ clock u s := by
  apply K.smoothTransition.monotone
  karith [sq_le_sq.mpr h]

theorem clock_between (u : K) {s t v : K} (h : s ≤ t) (g : t ≤ v) :
    min (clock u s) (clock u v) ≤ clock u t := by
  rcases le_total t 0 with a|a
  · exact min_le_of_left_le (clock_le (by rwa [abs_of_nonpos a,
      abs_of_nonpos (h.trans a), neg_le_neg_iff]))
  · exact min_le_of_right_le (clock_le (by rwa [abs_of_nonneg a,
      abs_of_nonneg (a.trans g)]))

theorem time_mono (a) : StrictMono (r.time a) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (r.pace_pos _)) _

theorem stencil_between (d u l) {s t v} (h : s ≤ t) (g : t ≤ v) :
    min (r.stencil d u (l,s)) (r.stencil d u (l,v)) ≤ r.stencil d u (l,t) := by
  simp only [stencil]
  have n := (r.bar_range d (l 1)).1
  rw [← mul_min_of_nonneg _ _ n]
  exact mul_le_mul_of_nonneg_left (clock_between _
    ((r.time_mono (l 1)).monotone h) ((r.time_mono (l 1)).monotone g)) n

theorem bar_live {d u b} (h : 0 < r.stencil d u b) : 0 < r.bar d (b.1 1) :=
  pos_of_mul_pos_left h (clock_range ..).1

theorem clock_live {d u b} (h : 0 < r.stencil d u b) : 0 < clock u (r.parse b).2 :=
  pos_of_mul_pos_right h (r.bar_range ..).1

theorem label_live {j b} (h : 0 < r.tag j b) : 0 < r.label b :=
  pos_of_mul_pos_left h (Turn.range ..).1

namespace OK
variable {r} (h : r.OK)
include h

theorem inside_mono {d d' a} (g : r.inside d a) (e : d' ≤ d) : r.inside d' a :=
  have f := mul_le_mul_of_nonneg_right e h.w_pos.le
  ⟨f.trans g.1, f.trans g.2⟩

theorem zone_mono {d u d' u' z} (g : r.Zone d u z)
    (e : d' ≤ d) (f : u ≤ u') : r.Zone d' u' z :=
  ⟨h.inside_mono g.angle e,g.time.trans f⟩

theorem lane {d a} (g : r.inside d a) (e : 0 ≤ d) :
    a ∈ Icc (0.25*r.p) (1.01*r.p) := by
  obtain ⟨l,u⟩ := h.inside_mono g e
  have j : r.p^17 ≤ 0.001 := (pow_le_of_le_one h.p_pos.le
    (show r.p ≤ 1 by karith [h.small]) (by decide : (17:ℕ) ≠ 0)).trans h.small
  have k : r.p^18 ≤ 0.001*r.p := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right j h.p_pos.le
  simp only [lo, hi,low, high] at l u
  split at l
  · rename_i hc
    rw [ite_eq_left hc] at u
    constructor
    · karith [l,pow_nonneg h.p_pos.le 18]
    · karith [u,k,h.p_pos]
  · rename_i hc
    rw [ite_eq_right hc] at u
    constructor
    · karith [l]
    · karith [u,h.p_pos]

theorem sheet {d u z} (g : r.Zone d u z) (e : 0 ≤ d) (f : u ≤ 1.158) :
    z ∈ Course.sheet r.p := by
  obtain ⟨l,u⟩ := h.lane g.angle e
  exact ⟨⟨by karith [l,h.p_pos], by karith [u,h.p_pos]⟩,g.time.trans f⟩

theorem tick_abs {a t} (g : |t| ≤ 2) : |r.tick a t| ≤ 50 := by
  rw [tick,abs_div,abs_of_pos (r.pace_pos _),div_le_iff₀ (r.pace_pos _)]
  karith [abs_sub t (r.start a), h.start_abs a, g,(r.pace_range a).1]

theorem extent {b} (g : r.parse b ∈ Course.sheet r.p) : |b.2| ≤ 50 := by
  rw [← h.encode_parse b]
  exact h.tick_abs (g.2.trans (by karith))

theorem bar_eq {d a} (g : r.inside (d+0.5) a) : r.bar d a = 1 := by
  unfold bar
  rw [rise_in (by karith [(le_div_iff₀ h.w_pos).mpr g.1]),
    rise_in (by karith [(le_div_iff₀ h.w_pos).mpr g.2]), mul_one]

theorem clear_bar {d a} (g : 0 < r.bar d a) : r.inside d a := by
  have l := rise_out (pos_of_mul_pos_left g (rise_range _).1)
  have u := rise_out (pos_of_mul_pos_right g (rise_range _).1)
  exact ⟨(le_div_iff₀ h.w_pos).mp (by karith [l]),
    (le_div_iff₀ h.w_pos).mp (by karith [u])⟩

theorem stencil_eq {d u b} (g : r.Zone (d+0.5) u (r.parse b)) :
    r.stencil d u b = 1 := by
  have h₁ : r.bar d (b.1 1) = 1 := h.bar_eq g.angle
  rw [stencil,h₁,clock_eq g.time,mul_one]

theorem stencil_at {d u z} (g : r.Zone (d+0.5) u z) : r.stencil d u (r.encode z) = 1 :=
  h.stencil_eq (by rwa [h.parse_encode])

theorem clear {d u b} (g : 0 < r.stencil d u b) (hu : 1 ≤ u) :
    r.Zone d (u+0.001) (r.parse b) := by
  refine ⟨?_,clock_clear hu (r.clock_live g)⟩
  rw [show (r.parse b).1 1 = b.1 1 from rfl]
  exact h.clear_bar (r.bar_live g)

theorem zone {d u u' b} (g : 0 < r.stencil d u b) (hu : 1 ≤ u)
    (f : u+0.001 ≤ u') : r.Zone d u' (r.parse b) :=
  h.zone_mono (h.clear g hu) le_rfl f

theorem surround {d u b} (g : 0 < r.stencil d u b) {d' u'}
    (e : d'+0.5 ≤ d) (f : 1 ≤ u) (v : u+0.001 ≤ u') :
    r.stencil d' u' b = 1 :=
  h.stencil_eq (h.zone_mono (h.clear g f) e v)

/-! ## Hinge -/

theorem minus_mono (l) : Monotone (fun s => r.minus (l,s)) :=
  fun _ _ g => K.smoothTransition.monotone (add_le_add_right
    (div_le_div_of_nonneg_right g h.ν_pos.le) _)

theorem plus_anti (l) : Antitone (fun s => r.plus (l,s)) :=
  fun _ _ g => K.smoothTransition.monotone (sub_le_sub_left
    (div_le_div_of_nonneg_right g h.ν_pos.le) _)

theorem hinge_mono (l) : Monotone (fun s => r.hinge (l,s)) :=
  fun _ _ g => K.smoothTransition.monotone (add_le_add_right
    (div_le_div_of_nonneg_right g h.ν_pos.le) _)

theorem plus_bound {b} (g : 0 < r.plus b) : b.2 < 2*r.ν :=
  (div_lt_iff₀ h.ν_pos).mp (sub_pos.mp (rise_out g))

theorem minus_bound {b} (g : 0 < r.minus b) : -(2*r.ν) < b.2 := by
  rw [← neg_mul, ← lt_div_iff₀ h.ν_pos]
  karith [rise_out g]

theorem hinge_early {b : Coord K} (g : b.2 ≤ -r.ν) : r.hinge b = 0 := by
  apply K.smoothTransition.zero_of_nonpos
  have f : b.2/r.ν ≤ -1 := (div_le_iff₀ h.ν_pos).mpr (by karith [g])
  karith [f]

theorem hinge_late {b : Coord K} (g : r.ν ≤ b.2) : r.hinge b = 1 := by
  apply rise_in
  karith [(one_le_div h.ν_pos).mpr g]

theorem guard_plus {b} (g : r.hinge b ≠ 1) : r.plus b = 1 := by
  have f : b.2 < r.ν := lt_of_not_ge (fun w => g (h.hinge_late w))
  apply rise_in
  karith [(div_lt_one h.ν_pos).mpr f]

theorem guard_minus {b} (g : r.hinge b ≠ 0) : r.minus b = 1 := by
  have f : -r.ν < b.2 := lt_of_not_ge (fun w => g (h.hinge_early w))
  have v : -1 < b.2/r.ν := (lt_div_iff₀ h.ν_pos).mpr (by karith [f])
  apply rise_in
  karith [v]

omit h in
theorem sticker (r : Rig K) {a z} (g : |z| ≤ 2*r.ν) :
    |r.time a z - r.start a| ≤ 24*r.ν := by
  rw [time,add_sub_cancel_left,abs_mul,abs_of_pos (r.pace_pos _)]
  karith [mul_le_mul (r.pace_range a).2 g (abs_nonneg _) (by karith)]

theorem switch {l} (g : 0 < r.shine l) {z} (f : |z| ≤ 2*r.ν) :
    r.canvas (l,z) = 1 := by
  apply h.stencil_eq
  constructor
  · rw [show (r.parse (l,z)).1 1 = l 1 from rfl]
    exact h.inside_mono (h.clear_bar g) (by karith)
  · change |r.time (l 1) z| ≤ _
    karith [sticker r (a:=l 1) f,h.ν_small,h.start_abs (l 1),
      abs_sub_abs_le_abs_sub (r.time (l 1) z) (r.start (l 1))]

theorem stretch (b : Coord K) {z} (f : z ∈ uIcc 0 b.2) :
    r.ink b ≤ r.ink (b.1,z) := by
  have e : r.ink b ≤ r.ink (b.1,0) := by
    simp only [ink,stencil]
    rw [clock_eq (t := (r.parse (b.1,0)).2) (u := 1.153) ?_]
    · exact mul_le_mul_of_nonneg_left (clock_range ..).2 (r.bar_range ..).1
    · simp only [parse,time,mul_zero,add_zero]
      exact (h.start_abs _).trans (by karith)
  rcases mem_uIcc.mp f with ⟨l,u⟩|⟨l,u⟩
  · exact le_trans (le_min e le_rfl) (r.stencil_between _ _ _ l u)
  · exact le_trans (le_min le_rfl e) (r.stencil_between _ _ _ l u)

end OK
end Rig

variable [Zoom]

/-- Geometry of a rigged half. Access through the whole
inset sheet; paints and tile even globally. -/
structure Cinch (r : Rig K) (c : Course K) (f : Half K) : Prop where
  ok : r.OK
  shine : f.shine = r.shine
  canvas : f.canvas = r.canvas
  light : f.light = r.light
  mark (i) : f.mark i = r.mark
  flag : f.flag = r.flag
  haze (i) : f.haze i = r.haze
  ink : f.ink = r.ink
  tag : f.win.tag = r.tag
  hinge : f.hinge = r.hinge
  plus : f.plus = r.plus
  minus : f.minus = r.minus
  tile : f.fringe.tile = r.tile

  pos {z} : z ∈ Course.sheet r.p → f.win.pos (r.encode z) = c.place r.s r.south z
  guide {z} : z ∈ Course.sheet r.p → f.guide.Z (r.encode z) = c.place r.s r.south z
  head {z} : z ∈ Course.sheet r.p → f.shot.head 0 (r.encode z) =
    r.pace (z.1 1) • difZ (c.place r.s r.south) z (0,1)
  grad {z} : z ∈ Course.sheet r.p → ∀ d,
    f.grad (r.encode z) ⬝ᵥ difZ (c.place r.s r.south) z d = r.k * r.form d.1

namespace Cinch
variable {r : Rig K} {c : Course K} {f : Half K} (h : Cinch r c f)
include h

theorem shine_clear {l} (g : 0 < f.shine l) : r.inside 49 (l 1) :=
  h.ok.clear_bar (show 0 < r.shine l by rwa [← h.shine])

theorem shine_eq {l : Launch K} (g : r.inside 49.5 (l 1)) : f.shine l = 1 := by
  rw [h.shine]
  exact h.ok.bar_eq (h.ok.inside_mono g (by karith))

theorem canvas_clear {b} (g : 0 < f.canvas b) : r.Zone 48 1.138 (r.parse b) := by
  rw [h.canvas] at g
  exact h.ok.zone g (by karith) (by karith)

theorem canvas_at {z} (g : r.Zone 48.5 1.137 z) : f.canvas (r.encode z) = 1 := by
  rw [h.canvas]
  exact h.ok.stencil_at (h.ok.zone_mono g (by karith) le_rfl)

theorem light_clear {b} (g : 0 < f.light b) : r.Zone 47 1.140 (r.parse b) := by
  rw [h.light] at g
  exact h.ok.zone g (by karith) (by karith)

theorem light_at {z} (g : r.Zone 47.5 1.139 z) : f.light (r.encode z) = 1 := by
  rw [h.light]
  exact h.ok.stencil_at (h.ok.zone_mono g (by karith) le_rfl)

theorem mark_clear {i b} (g : 0 < f.mark i b) : r.Zone 46 1.143 (r.parse b) := by
  rw [h.mark] at g
  exact h.ok.zone g (by karith) (by karith)

theorem mark_at (i) {z} (g : r.Zone 46.5 1.142 z) : f.mark i (r.encode z) = 1 := by
  rw [h.mark]
  exact h.ok.stencil_at (h.ok.zone_mono g (by karith) le_rfl)

theorem flag_clear {b} (g : 0 < f.flag b) : r.Zone 45 1.146 (r.parse b) := by
  rw [h.flag] at g
  exact h.ok.zone g (by karith) (by karith)

theorem flag_at {z} (g : r.Zone 45.5 1.145 z) : f.flag (r.encode z) = 1 := by
  rw [h.flag]
  exact h.ok.stencil_at (h.ok.zone_mono g (by karith) le_rfl)

theorem haze_clear {i b} (g : 0 < f.haze i b) : r.Zone 44 1.149 (r.parse b) := by
  rw [h.haze] at g
  exact h.ok.zone g (by karith) (by karith)

theorem haze_at (i) {z} (g : r.Zone 44.5 1.148 z) : f.haze i (r.encode z) = 1 := by
  rw [h.haze]
  exact h.ok.stencil_at (h.ok.zone_mono g (by karith) le_rfl)

theorem ink_clear {b} (g : 0 < f.ink b) : r.Zone 42 1.154 (r.parse b) := by
  rw [h.ink] at g
  exact h.ok.zone g (by karith) (by karith)

theorem ink_at {z} (g : r.Zone 42.5 1.153 z) : f.ink (r.encode z) = 1 := by
  rw [h.ink]
  exact h.ok.stencil_at (h.ok.zone_mono g (by karith) le_rfl)

theorem light_canvas {b} (g : 0 < f.canvas b) : f.light b = 1 := by
  rw [h.canvas] at g
  rw [h.light]
  exact h.ok.surround g (by karith) (by karith) (by karith)

theorem mark_light (i) {b} (g : 0 < f.light b) : f.mark i b = 1 := by
  rw [h.light] at g
  rw [h.mark]
  exact h.ok.surround g (by karith) (by karith) (by karith)

theorem flag_mark {i b} (g : 0 < f.mark i b) : f.flag b = 1 := by
  rw [h.mark] at g
  rw [h.flag]
  exact h.ok.surround g (by karith) (by karith) (by karith)

theorem haze_flag (i) {b} (g : 0 < f.flag b) : f.haze i b = 1 := by
  rw [h.flag] at g
  rw [h.haze]
  exact h.ok.surround g (by karith) (by karith) (by karith)

theorem ink_haze {i b} (g : 0 < f.haze i b) : f.ink b = 1 := by
  rw [h.haze] at g
  rw [h.ink]
  exact h.ok.surround g (by karith) (by karith) (by karith)

theorem haze_mark {i b} (g : 0 < f.mark i b) : f.haze i b = 1 :=
  h.haze_flag _ (by rw [h.flag_mark g]; exact one_pos)

theorem haze_light (i) {b} (g : 0 < f.light b) : f.haze i b = 1 :=
  h.haze_mark (by rw [h.mark_light _ g]; exact one_pos)

theorem ink_light {b} (g : 0 < f.light b) : f.ink b = 1 :=
  h.ink_haze (i := false) (by rw [h.haze_light _ g]; exact one_pos)

theorem visible {b} (g : f.Visible b) : r.Zone 44 1.149 (r.parse b) := by
  rcases g with ⟨_,g⟩|g
  · exact h.haze_clear g
  · exact h.ok.zone_mono (h.flag_clear g) (by karith) (by karith)

theorem label {b} (g : f.Visible b) : r.label b = 1 :=
  h.ok.stencil_eq (h.ok.zone_mono (h.visible g) (by karith) (by karith))

theorem check {b} (g : f.Check b) : f.ink b = 1 := by
  have e : 0 < r.label b := by
    rcases g with g|⟨j,g⟩
    · rw [h.label g]
      exact one_pos
    · rw [h.tag] at g
      exact r.label_live (lt_trans (by karith) g)
  rw [h.ink]
  exact h.ok.surround e (by karith) (by karith) (by karith)

theorem sheet {b} (g : 0 < f.ink b) : r.parse b ∈ Course.sheet r.p :=
  h.ok.sheet (h.ink_clear g) (by karith) (by karith)

theorem pos_parse {b} (g : r.parse b ∈ Course.sheet r.p) :
    f.win.pos b = c.place r.s r.south (r.parse b) := by
  simpa only [h.ok.encode_parse] using h.pos g

theorem gradient_parse {b} (g : r.parse b ∈ Course.sheet r.p) (d) :
    f.grad b ⬝ᵥ difZ (c.place r.s r.south) (r.parse b) d = r.k * r.form d.1 := by
  simpa only [h.ok.encode_parse] using h.grad g d

theorem head_parse {b} (g : r.parse b ∈ Course.sheet r.p) :
    f.shot.head 0 b = r.pace (b.1 1) • difZ (c.place r.s r.south) (r.parse b) (0,1) := by
  have u := h.head g
  rwa [h.ok.encode_parse, show (r.parse b).1 1 = b.1 1 from rfl] at u

theorem theta (l) : f.shot.theta l = r.tile l / f.tau := by
  rw [← h.tile]; rfl

theorem aperture {v : ℝ} (hv : 0 ≤ v) : f.shot.Aperture v := by
  have i : f.shot.ink = r.ink := h.ink
  have s : f.shot.shine = r.shine := h.shine
  have a : f.shot.canvas = r.canvas := h.canvas
  have g : f.shot.hinge = r.hinge := h.hinge
  have p : f.shot.plus = r.plus := h.plus
  have m : f.shot.minus = r.minus := h.minus
  constructor
  · intro b; rw [i]; exact r.stencil_range ..
  · intro b z hz; rw [i]; exact h.ok.stretch b hz
  · intro b hb; exact h.ink_light hb
  · rintro b ⟨d,hd,w⟩
    have pos : 0 < K.real d := by simpa using K.real_strictMono hd
    have t := h.sheet (b:=b) (pos.trans_le w)
    exact ((Price.ofNat 50).of_abs_le ((h.ok.extent t).trans (le_abs_self _))).mono
      (neg_nonpos.mpr hv)
  · intro l; rw [s]; exact r.bar_range ..
  · intro b; rw [a]; exact r.stencil_range ..
  · intro b; rw [g]; exact Rig.rise_range ..
  · intro b hb; exact h.light_canvas hb
  · intro l u v w m n; rw [a]; exact r.stencil_between _ _ _ m n
  · intro l e
    rw [s] at e
    rw [a,g]
    have k : |r.ν| ≤ 2*r.ν := by rw [abs_of_pos h.ok.ν_pos]; karith [h.ok.ν_pos]
    exact ⟨-r.ν,r.ν,h.ok.switch e (by rwa [abs_neg]),h.ok.switch e k,
      h.ok.hinge_early le_rfl,h.ok.hinge_late le_rfl⟩
  · intro l _; rw [g]; exact h.ok.hinge_mono l
  · intro b; rw [p]; exact Rig.rise_range ..
  · intro b; rw [m]; exact Rig.rise_range ..
  · intro l; rw [p]; exact h.ok.plus_anti l
  · intro l; rw [m]; exact h.ok.minus_mono l
  · intro b _ _; rw [p,g]; exact h.ok.guard_plus
  · intro b _ _; rw [m,g]; exact h.ok.guard_minus

end Cinch

/-! ## Covering -/

namespace Rig
variable (r : Rig K)

def move (θ t : K) (z : Param K) : Param K :=
  (z.1 + ![θ,0,t],z.2)

def step (θ t : K) : Launch K := r.pack ![θ,0,t]

theorem move_az (θ t z) : (move θ t z).1 0 = z.1 0 + θ := rfl

theorem move_date (θ t z) : (move θ t z).1 2 = z.1 2 + t := rfl

theorem move_colat (θ t z) : (move θ t z).1 1 = z.1 1 := add_zero _

theorem move_sheet {p θ t z} : move θ t z ∈ Course.sheet p ↔ z ∈ Course.sheet p := by
  simp only [Course.sheet,mem_ofPred_eq,move_colat]
  rfl

theorem move_shift (θ z) : move θ 0 z = shift z θ := by
  unfold move shift axis
  ext i
  · fin_cases i <;> simp
  · simp

theorem step_az (θ t) : r.step θ t 0 = θ := rfl

theorem step_colat (θ t) : r.step θ t 1 = 0 := rfl

theorem form_add (b b') : r.form (b+b') = r.form b + r.form b' := by
  simp only [form,Pi.add_apply]
  karith

theorem pack_add (b b') : r.pack (b+b') = r.pack b + r.pack b' := by
  simp only [pack,Pi.add_apply,r.form_add,mul_add]
  ext i
  fin_cases i <;> rfl

theorem tick_move (θ t z) :
    r.tick ((move θ t z).1 1) (move θ t z).2 = r.tick (z.1 1) z.2 := by rw [move_colat]; rfl

theorem encode_move (θ t z) :
    r.encode (move θ t z) = r.encode z + (r.step θ t,0) :=
  Prod.ext (r.pack_add z.1 ![θ,0,t]) ((r.tick_move θ t z).trans (add_zero _).symm)

theorem OK.parse_step {r : Rig K} (h : r.OK) (θ t b) :
    r.parse (b + (r.step θ t,0)) = move θ t (r.parse b) := by
  nth_rw 1 [← h.encode_parse b]
  rw [← encode_move,h.parse_encode]

theorem stencil_eq_of (d u) {b b' : Coord K} (ha : b'.1 1 = b.1 1) (ht : b'.2 = b.2) :
    r.stencil d u b' = r.stencil d u b := by
  simp only [stencil,parse,ha,ht]

end Rig

namespace Cinch
variable {r : Rig K} {c : Course K} {f : Half K} (h : Cinch r c f)
include h

theorem echo {b b' : Coord K} (ha : b.1 1 = b'.1 1) (ht : b.2 = b'.2) : f.Echo b b' where
  snd := ht
  light _ := by rw [h.light]; exact r.stencil_eq_of _ _ ha rfl
  flag := by rw [h.flag]; exact r.stencil_eq_of _ _ ha ht
  haze _ := by rw [h.haze]; exact r.stencil_eq_of _ _ ha ht
  mark _ := by rw [h.mark]; exact r.stencil_eq_of _ _ ha ht
  ink _ := by rw [h.ink]; exact r.stencil_eq_of _ _ ha rfl
  shine := by rw [h.shine,Rig.shine,Rig.shine,ha]
  canvas := by rw [h.canvas]; exact r.stencil_eq_of _ _ ha ht
  hinge := by rw [h.hinge,Rig.hinge,Rig.hinge,ht]
  plus _ := by rw [h.plus]; rfl
  minus _ := by rw [h.minus]; rfl

open Rig

theorem deck (so : c.Sound r.p r.s)
    {b b' : Coord K} (ha : f.Check b) (ha' : f.Check b')
    (e : f.win.pos b = f.win.pos b') :
    ∃ k, IntK k ∧ b' = b + (r.step (k * (2*K.pi)) 0,0) := by
  have x := h.sheet (b := b) (by rw [h.check ha]; exact one_pos)
  have y := h.sheet (b := b') (by rw [h.check ha']; exact one_pos)
  rw [h.pos_parse x,h.pos_parse y] at e
  obtain ⟨k,hk,d⟩ := so.inj _ x y e.symm
  refine ⟨k,hk,?_⟩
  rw [← h.ok.encode_parse b',d,← move_shift,encode_move,h.ok.encode_parse]

private theorem deck_echo (so : c.Sound r.p r.s)
    {b b' : Coord K} (ha : f.Check b) (ha' : f.Check b')
    (e : f.win.pos b = f.win.pos b') : f.Echo b b' := by
  obtain ⟨k,_,rfl⟩ := h.deck so ha ha' e
  exact h.echo (add_zero _).symm (add_zero _).symm

theorem tag_live {j b} (e : 0 < f.win.tag j b) :
    0 < Turn.val (tagSide j) (b.1 0 / (2*K.pi)) := by
  rw [h.tag, Rig.tag] at e
  exact pos_of_mul_pos_right e (r.stencil_range ..).1

private theorem unique (so : c.Sound r.p r.s) (j) {b b'}
    (hb : 1/10 < f.win.tag j b) (hb' : 1/10 < f.win.tag j b')
    (e : f.win.pos b = f.win.pos b') : b = b' := by
  have t := h.tag_live ((show (0:K) < 1/10 by karith).trans hb)
  have t' := h.tag_live ((show (0:K) < 1/10 by karith).trans hb')
  obtain ⟨k,hk,rfl⟩ := h.deck so (.inr ⟨j,hb⟩) (.inr ⟨j,hb'⟩) e
  have pi := (mul_pos (show (0:K)<2 by karith) K.pi_pos).ne'
  simp only [Prod.fst_add, Pi.add_apply,step_az,add_div,mul_div_cancel_right₀ _ pi] at t'
  have z := Turn.unique t t' (by simpa)
  rw [left_eq_add] at z
  subst k
  rw [zero_mul,left_eq_add]
  refine Prod.ext ?_ rfl
  simp [step,pack,form]

private theorem cover (periodic : ∀ {x y}, x ∈ Course.sheet r.p →
      decked x y → c y = c x) {b : Coord K} (g : f.Visible b) :
    ∃ b' j, f.win.pos b = f.win.pos b' ∧ 9/10 ≤ f.win.tag j b' := by
  obtain ⟨w,k,hk,t⟩ := Turn.cover (b.1 0 / (2*K.pi))
  let θ := k*(2*K.pi)
  let b' : Coord K := b + (r.step θ 0,0)
  obtain ⟨j,hj⟩ : ∃ j, tagSide j = w := by
    cases w
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  refine ⟨b',j,?_,?_⟩
  · have x := h.ok.sheet (h.visible g) (by karith) (by karith)
    have e : r.parse b' = _ := h.ok.parse_step θ 0 b
    rw [h.pos_parse x, h.pos_parse (by rw [e]; exact move_sheet.mpr x),
      e,move_shift, Course.place, Course.place, periodic x ⟨k,hk,rfl⟩]
  · have l : r.label b' = 1 :=
      (r.stencil_eq_of (b := b) (b' := b') 43 1.151 (add_zero _) (add_zero _)).trans (h.label g)
    rw [h.tag, Rig.tag,l,hj,one_mul]
    simp only [b',θ, Prod.fst_add,Pi.add_apply, step_az, add_div,
      mul_div_cancel_right₀ _ (mul_pos (show (0:K)<2 by karith) K.pi_pos).ne', t]
    karith

/-- The paint and covering arguments for the wall, isolating the
non-paint criteria. -/
theorem groom (so : c.Sound r.p r.s)
    (periodic : ∀ {x y}, x ∈ Course.sheet r.p → decked x y → c y = c x)
    {v : Stave.Gear} (ha : 0 ≤ ask v) (tiled : v.tiled = true)
    (fit : f.bare.BaseFit v)
    (seat : ∀ {a}, Stave.Bright (f.ink a) → f.bare.Seat v a)
    (grid : ∀ l, f.bare.Grid v l)
    (dub : ∀ {a}, 0 < f.light a → ∀ k, IntK k →
      f.bare.Dub v a.1 (a.1 + r.step (k * (2*K.pi)) 0))
    (growth : ∀ {a}, f.win.Tagged a →
      Cart.size a ≤ (1 + |f.win.pos a 0| + f.tau⁻¹)^2) :
    f.Groom v where
  fit := fit
  seat := seat
  grid _ := grid _
  aperture := h.aperture ha
  between l := by rw [h.light]; exact fun g f => r.stencil_between _ _ _ g f
  light := by rw [h.light]; exact fun _ => r.stencil_range ..
  flag := by rw [h.flag]; exact fun _ => r.stencil_range ..
  haze i := by rw [h.haze]; exact fun _ => r.stencil_range ..
  mark i := by rw [h.mark]; exact fun _ => r.stencil_range ..
  tag := by rw [h.tag]; exact r.tag_range
  haze_light := h.haze_light
  haze_mark := h.haze_mark
  flag_mark := h.flag_mark
  mark_light _ := h.mark_light
  plain e := by rw [tiled] at e; cases e
  check := h.check
  echo := h.deck_echo so
  dub := by
    have live {a} (v : 0 < f.light a) : f.Check a :=
      .inl (.inl ⟨false, by rw [h.haze_light _ v]; exact one_pos⟩)
    intro a b x y e
    obtain ⟨k,hk,rfl⟩ := h.deck so (live x) (live y) e
    exact dub x k hk
  cover := h.cover periodic
  unique := h.unique so
  growth := growth

end Cinch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
