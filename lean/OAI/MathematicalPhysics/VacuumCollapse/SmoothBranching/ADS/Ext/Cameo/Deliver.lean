module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo.Map
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.SynthesisProgram
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole.Playback
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Venue.OK

/-!
# The optical core across all polarizations and knots

Companion to the wedge-by-wedge payment analysis. At a correction
stage (breact), suppose that for each optical direction one has:

* payment for a scalar `ore` at poses, by an optical linear
  combination of the pure polarization receipts;
* the physical control on the angular `film` given by those same
  receipts and the complementary double pole, for an appropriate
  stencil.

Here we do the angular inversion and price and normalize the operands,
so that this will give prescriptions of arbitrary film. This is for
the positive polarity of one transaction batch; the negative one will
follow by conjugation. We retain even the exact yaw.
Then feed in synthesis (Program) and pole playback, and prove MapTheory.

Cf. bchirp, “Angular control by complementary groups”, and breact,
“Removing the normal derivative”.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo

set_option autoImplicit false
set_option genSizeOf false

noncomputable section

section
namespace Dowel
open Credit Pen Ribbon ZoomCalc
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} (w : e.Wings)

local notation "m" => e.y.menu
local notation "s" => e.y.pen (Subtype.val (Prod.fst w))
local notation "gap" => e.y.x

/-! ## Angular panel -/

section matrix

/-- The optical line used for each slot. -/
def line (e : Venue) (d : Framelet) : Fin (Print.lines e.y.menu) :=
  d.slope.castLE (by unfold Print.lines Print.maxDegree; yearprice [])

abbrev Node (e : Venue) := Fin (Print.samples e.y.menu)

/-- Integer node value. -/
abbrev node (e : Venue) (t : Node e) : K := Pole.node t

private def index (e : Venue) (t : Node e) : ℝ := t.val + 1

private theorem index_ne (t : Node e) : index e t ≠ 0 := by unfold index; positivity
private theorem node_real : node e = K.real ∘ index e := by funext t; simp [node, Pole.node, index]
theorem node_exact (t : Node e) : ExactPrice 0 (node e t) :=
  node_real (e := e) ▸ ExactPrice.real (index_ne t)

variable [Press]

/-- Tilt condition in the pen's planar dictionary. -/
def Tilt : Prop :=
  ∑ j ∈ Press.left, (Press.family true).wt j * (Press.family true).u j ≠ 0

abbrev family := Press.family true
abbrev twist := (e.mill w.1).ζ
local notation "tint" => twist w

/-- Moment arm for the pole. -/
def arm (L : K) : Screen :=
  ∑ i ∈ Press.left, (algebraMap ℝ K (family.wt i)) • family.velocities (Print.yaw tint L) i

theorem spans (hz : Price 0 tint) (ht : Tilt) :
    Spans (fun i : Fin (c 175 + 1) => arm w i.val) := by
  let u := ∑ j ∈ Press.left, family.wt j * family.u j
  let v := ∑ j ∈ Press.left, family.wt j * family.f j
  let U := K.real u
  let V := K.real v
  have hu : ExactPrice 0 U := ExactPrice.real ht
  let δ := tint * V / U
  have hd : Price 0 δ := by
    unfold δ; rw [div_eq_mul_inv]
    simpa only [add_zero, neg_zero] using (hz.mul (Price.real v)).mul hu.inv.price
  refine ⟨fun _ => U, fun i => i.val + δ, ?_, fun _ => hu, fun i => (Price.natCast _).add hd, ?_⟩
  · intro i
    funext j
    fin_cases j
    · simp [arm, Family.velocities, Family.velocity, Print.yaw, Matrix.mulVec, dotProduct,
        show algebraMap ℝ K = K.real from rfl, U, u]
    · change arm w i.val 1 = U * (i.val + δ)
      rw [mul_add, show U * δ = tint * V from mul_div_cancel₀ _ hu.low.ne_zero]
      simp [arm, Family.velocities, Family.velocity, Print.yaw, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, show algebraMap ℝ K = K.real from rfl, U, V, u, v]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  · intro i j hij
    rw [add_sub_add_right_eq_sub]
    simpa only [map_sub, map_natCast] using ExactPrice.real
      (sub_ne_zero.mpr (show (i.val:ℝ) ≠ j.val from
        fun h => hij (Fin.ext (Nat.cast_injective h))))
end matrix

/-- Stencil weights and film inverse. -/
structure Table (e : Venue) where
  a : Framelet → Node e → K
  N : Matrix Framelet Framelet K

namespace Table
variable (T : Table e) [Press]

def J : Matrix Framelet Framelet K :=
  Matrix.of fun c d =>
    moment (node e) (T.a d) c.k * shape (arm w (line e d).val) c

structure Good : Prop where
  a (d t) : ExactPrice 0 (T.a d t)
  vanish (d j) : j < Print.stop m → ∑ t, T.a d t * node e t ^ j = 0
  J (c d) : Price 0 (T.J w c d)
  N (d c) : Price 0 (T.N d c)
  right : T.J w * T.N = 1

omit [Press] in
private theorem stencil [KnotTheory] (d : Framelet) :
    ∃ a : Node e → K, (∀ t, ExactPrice 0 (a t)) ∧
      (∀ j, j < Print.stop m → ∑ t, a t * node e t ^ j = 0) ∧
      (∀ k ≤ c 175, moment (node e) a k = if k = d.k then 1 else 0) := by
  have h : c 175 + Print.stop m + 3 ≤ Print.samples m := by
    unfold Print.samples Print.maxDegree
    yearprice []
  have inj : Function.Injective (index e) :=
    fun _ _ eq => Fin.ext (Nat.cast_injective (add_left_injective _ eq))
  obtain ⟨a, ha, hv, hm⟩ := KnotTheory.stencil _ _ _ d.k _ h inj index_ne
  rw [node_real]
  refine ⟨K.real ∘ a, fun t => ExactPrice.real (ha t), ?_, ?_⟩
  · intro j hj
    simpa using congrArg K.real (hv j hj)
  · intro k hk
    rw [← map_moment, hm k hk]
    split <;> simp

theorem exists_good [KnotTheory] (he : e.OK) (ht : Tilt) :
    ∃ T : Table e, T.Good w := by
  have hz : Price 0 (twist w) :=
    ((he.active w).leaflet.knob w.1 100).price.mono (by yearprice [])
  choose a ha hv hm using stencil (e := e)
  have hb := spans w hz ht
  obtain ⟨N, hN, h⟩ := KnotTheory.right_inverse_simple
    (J := (Table.mk a 0).J w) hb (fun _ => node_exact)
    (fun d t => (ha d t).price) hm (fun _ _ => rfl)
  refine ⟨⟨a, N⟩, ha, hv, ?_, hN, h⟩
  intro c d
  change Price 0 (moment _ (a d) c.k * shape _ c)
  rw [hm _ _ c.le]
  split
  · rw [one_mul]; exact price_shape (hb.price d.slope) c
  · rw [zero_mul]; exact .zero

omit [Press] in
/-- Angular solve in the leading system. -/
def decode (D : Framelet → Fiber) (d : Framelet) : Fiber :=
  fun X p => ∑ c, T.N d c • D c X p

namespace Good
variable {w T}

theorem solve (h : T.Good w) (D : Framelet → Fiber) (c X p) :
    ∑ d, T.J w c d • T.decode D d X p = D c X p := by
  unfold decode
  simp_rw [Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, h.right]
  simp [Matrix.one_apply]

theorem price_decode (h : T.Good w) {D : Framelet → Fiber} {q : ℝ}
    (hp : Price q D) : Price q (T.decode D) :=
  fun d X p => .sum fun c _ =>
    ((h.N d c).smul (hp c X p)).mono (by rw [zero_add])

end Good
end Table

/-! ## Fee for changing frame -/

abbrev det (p : Pos) : K := (panel w p).det

def drag (p : Pos) : K := (area w p)^24 * (station w p).rho⁻¹^2
def gain (p : Pos) : K := (station w p).rho^2 * (det w p)⁻¹^6

structure Lighting (p : Pos) : Prop where
  posed : (e.wing w p.1).Posed (e.gear w.1) (e.nom p.1) p.2.1 p.2.2
  frame : (station w p).Valid (e.gear w.1).b

namespace Lighting
variable {w} {p : Pos}

theorem gain_drag (h : Lighting w p) : gain w p * drag w p = 1 := by
  have hd : det w p ≠ 0 := h.posed.det_screen_pos.ne'
  have hr : (station w p).rho ≠ 0 := h.frame.rho_ne
  have had : area w p ^ 24 = det w p ^ 6 := by
    rw [show 24 = 4 * 6 by rfl, pow_mul]
    exact congrArg (· ^ 6) h.posed.area_pow
  rw [gain, drag, had, mul_assoc, ← mul_assoc (_⁻¹ ^ 6),
    ← mul_pow, inv_mul_cancel₀ hd, one_pow, one_mul, ← mul_pow, mul_inv_cancel₀ hr, one_pow]

theorem gain_price (h : Lighting w p) : Price (-s 1) (gain w p) := by
  exact ((h.frame.rho.pow 2).mul (h.posed.det_screen_low.inv.pow 6)).mono
    (by rw [show (e.gear w.1).b = e.y.charge from rfl, show (e.gear w.1).η = e.y.η from rfl]; yearprice [])

theorem drag_price (h : Lighting w p) : Price (-s 1) (drag w p) := by
  exact ((h.posed.area.pow 24).mul (h.frame.rho_low.inv.pow 2)).mono
    (by rw [show (e.gear w.1).b = e.y.charge from rfl, show (e.gear w.1).η = e.y.η from rfl]; yearprice [])

end Lighting

/-! ## The angular solve -/

variable (q : ℝ)

/-- Starting price (below target due to frame conditioning). -/
abbrev start := q - s 4

def unit : KC := mon (start w q)

theorem exact_unit : ExactPrice (start w q) (unit w q) := (ExactPrice.mon _).ofK

namespace Table

variable (T : Table e)

/-- Desired polarization sum on each direction. -/
def ore (D : Framelet → Fiber) (d : Framelet) : Fiber :=
  fun X p => (unit w q)⁻¹ * ↑(drag w p) * T.decode D d X p

variable [Press] {T q w}

/-- Predicted response factor. -/
def factor (T : Table e) (w : e.Wings) (q : ℝ) (p : Pos) (c d : Framelet) : KC :=
  unit w q * ↑(gain w p) * ↑(T.J w c d)

namespace Good

theorem price_ore (h : T.Good w) {D : Framelet → Fiber} (hp : Price q D)
    {p : Pos} (hl : Lighting w p) (d X) :
    Price 0 (T.ore w q D d X p) :=
  (((exact_unit w q).inv.price.mul hl.drag_price.ofK).mul (h.price_decode hp d X p)).mono
    (by yearprice [])

theorem price_factor (h : T.Good w) {p : Pos} (hl : Lighting w p) (q c d) :
    Price (start w q - s 1) (T.factor w q p c d) := by
  rw [sub_eq_add_neg, ← add_zero (start w q + _)]
  exact ((exact_unit w q).price.mul hl.gain_price.ofK).mul (h.J c d).ofK

theorem normalize (h : T.Good w) {p : Pos} (hl : Lighting w p) (D : Framelet → Fiber) (X c) :
    ∑ d, T.factor w q p c d * T.ore w q D d X p = D c X p := by
  refine Eq.trans ?_ (h.solve D c X p)
  refine Finset.sum_congr rfl fun d _ => ?_
  have e1 : unit w q * (unit w q)⁻¹ = 1 := mul_inv_cancel₀ (exact_unit w q).low.ne_zero
  have e2 : (gain w p : KC) * ↑(drag w p) = 1 := by
    rw [← KC.ofK_mul, hl.gain_drag, KC.ofK_one]
  unfold factor ore
  rw [mul_mul_mul_comm, mul_mul_mul_comm (unit w q) _ _ ((drag w p : K) : KC),
    e1, e2, one_mul, one_mul]
  exact (Algebra.smul_def ..).symm

/-- Polarization and framelet sum. We take `value` to be the
polarization receipt with exact yaw factor, `read` to be the
framelet measurement of actual response. -/
theorem collect (h : T.Good w) {p : Pos} (hl : Lighting w p) {X}
    {D : Framelet → Fiber} {c : Framelet}
    (value read : Framelet → Print.Pols → KC)
    (hvalue : ∀ d, Price (s 80) (∑ i, value d i - T.ore w q D d X p))
    (hread : ∀ d i, Price (q + gap) (read d i - T.factor w q p c d * value d i)) :
    Price (q + gap) (∑ d, ∑ i, read d i - D c X p) := by
  nth_rw 1 [← h.normalize (q := q) hl D X c, ← Finset.sum_sub_distrib]
  refine Price.sum fun d _ => ?_
  have g := ((h.price_factor hl q c d).mul (hvalue d)).mono
    (show q + gap ≤ start w q - s 1 + s 80 by
      have a : gap ≤ s 1 := by yearprice []
      have b : s 1 ≤ s 4 := by yearprice []
      have c : 3 * s 4 ≤ s 80 := by yearprice []
      unfold start
      linarith only [a, b, c])
  rw [mul_sub, Finset.mul_sum] at g
  have g' := (Price.sum («s» := Finset.univ) (fun i _ => hread d i)).add g
  rwa [Finset.sum_sub_distrib, sub_add_sub_cancel] at g'

end Good
end Table

/-! ## Wage through all transactions -/

abbrev tab (e : Venue) (q : ℝ) := q - 24 * e.y.p e.j

def beat (a : Addr e.y) : KC := e.leaf.amp w.1 a.batch

theorem beat_exact (he : e.OK) {a : Addr e.y} (ha : a.task.solo = false) :
    ExactPrice (e.y.p e.j) (beat w a) := by
  have hd := ((he.active w).leaflet.amplitude w.1.val.rank
    (muted a.batch) a.task.solo).ofK
  change ExactPrice (e.y.fare w.1.val.rank _ a.task.solo) (beat w a) at hd
  rwa [rank_eq, ha] at hd

theorem drum (a : Addr e.y) {l : (Print.staff m).Lane} (hl : laneBatch e.y l = a.batch)
    (i j k) : e.drum w.1 l i j k = beat w a := by
  rw [Parcel.drum, Leaflet.drum_lane]
  exact congrArg (fun b => (e.leaf.amp w.1 b : KC)) hl

omit [Request] [Design] [Forecast] in
theorem step_exact (n) : ExactPrice 0 (Badge.step n) := by
  have eq : Badge.step n = K.real (1 / (32 * (n + 1 : ℝ))) := by simp [Badge.step, map_ofNat]
  rw [eq]
  exact ExactPrice.real (by positivity)

variable [Press]

theorem α_exact (he : e.OK) : ExactPrice (s 400000) (e.mill w.1).α :=
  (he.active w).leaflet.knob w.1 400000

theorem q_exact (he : e.OK) : ExactPrice (s 160000) (e.mill w.1).q :=
  (he.active w).leaflet.knob w.1 160000

namespace Table

/-- Scalar multiplier of the issued waveform in one stencil. -/
def coin (T : Table e) (a : Addr e.y) (d : Framelet) (t : Node e) : KC :=
  unit w q * ((e.mill w.1).α : KC)^2 * ((e.mill w.1).q : KC)^2 * T.a d t /
    (↑(Badge.step (Print.staff m).lanes) * (beat w a)^24)

theorem Good.coin_price (he : e.OK) {T : Table e} (h : T.Good w)
    {a : Addr e.y} (ha : a.task.solo = false) (d t) :
    Price (tab e q + s 1700) (T.coin w q a d t) := by
  have pc := (((exact_unit w q).mul ((α_exact w he).ofK.pow 2)).mul
    ((q_exact w he).ofK.pow 2)).mul (h.a d t).ofK
  exact (pc.div ((step_exact _).ofK.mul ((beat_exact w he ha).pow 24))).price.mono
    (by yearprice [])

open scoped ComplexConjugate

variable (T : Table e) (a : Addr e.y) (d : Framelet) (i : Print.Pols)

def weight : Print.Form m → KC
  | .optic l t j => if l = line e d ∧ j = i then T.coin w q a d t else 0
  | _ => 0

theorem Good.weight_price {T : Table e} {a : Addr e.y} (he : e.OK)
    (h : T.Good w) (ha : a.task.solo = false) (b) :
    Price (tab e q + s 1700) (T.weight w q a d i b) := by
  cases b with
  | optic l t j =>
    rw [weight]
    split
    · exact h.coin_price w q he ha d t
    · exact .zero
  | _ => exact Price.zero

theorem weight_zero (b) (hb : ∀ t, b ≠ .optic (line e d) t i) :
    T.weight w q a d i b = 0 := by
  cases b with
  | optic l t j =>
    rw [weight]
    refine ite_eq_right ?_
    rintro ⟨rfl, rfl⟩
    exact hb t rfl
  | _ => rfl

def stripe (f : Fiber) (b : Print.Form m) (neg : Bool) : Fiber :=
  let f' := T.weight w q a d i b • f
  if neg then fun X p => conj (f' X p) else f'

theorem Good.stripe_price {T : Table e} {a : Addr e.y} (he : e.OK)
    (h : T.Good w) (ha : a.task.solo = false)
    {f : Fiber} (hf : Price (-s 1700) f) (b neg) :
    Price (tab e q) (T.stripe w q a d i f b neg) := by
  intro X p
  have z := (h.weight_price w q d i he ha b).mul (hf X p)
  rw [add_neg_cancel_right] at z
  cases neg
  · exact z
  · exact z.conj

def post (f : Fiber) : Item e.y :=
  fun b neg => dye w (T.stripe w q a d i f b neg)

variable (f : Fiber)

theorem mirror
    (ht : ∀ b neg, Signal.Turns e.group (T.post w q a d i f b neg)) :
    Item.Mirror e.group (T.post w q a d i f) := by
  intro b
  refine ⟨ht b, ?_⟩
  intro neg v X zx
  cases neg with
  | false => exact conj_dye w (T.stripe w q a d i f b false) _ _ _
  | true =>
    change conj (dye w (fun X p => conj (T.stripe w q a d i f b false X p)) v X zx) = _
    rw [← conj_dye, starRingEnd_self_apply]
    rfl

omit [Press] in
theorem dye_smul (C : KC) (v X) : dye w (C • f) v X = C • dye w f v X := by
  funext zx
  simp [dye, DSL.Chart.push, smul_eq_mul]
  rw [mul_left_comm C, Finset.mul_sum _ _ C]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm ..)

theorem ink_zero (l : (Print.staff m).Lane) (hl : laneBatch e.y l = a.batch)
    (h : ∀ t, l ≠ Print.lane m a.batch.2 (.optic (line e d) t i)) (v X wing) :
    Item.ink a (T.post w q a d i f) v X l wing false = 0 := by
  rw [Item.ink_lane]
  split
  · rw [post]
    have hw : T.weight w q a d i (Print.shape m l) = 0 := by
      apply weight_zero
      intro t ht
      apply h t
      rw [← ht, ← hl, laneBatch, Print.lane_shape]
    change dye w (T.weight w q a d i (Print.shape m l) • f) v X = 0
    rw [hw, zero_smul, dye_zero]
    rfl
  · rfl

end Table

/-- Unscaled signal, blank on the other wing. -/
def audio (f : Fiber) (v : K) (X : Credit.Dials) (wing : Bool) : K × K4 → KC :=
  if wing = w.2 then dye w f v X else 0

theorem Table.ink_paid (T : Table e) {a : Addr e.y} (ha : a.wing = w.2)
    (ho : a.task.solo = false)
    (d i f) (t : Node e) (v X wing) :
    Item.ink a (T.post w q a d i f) v X
      (Print.lane m a.batch.2 (.optic (line e d) t i)) wing false =
      T.coin w q a d t • audio w f v X wing := by
  rw [Item.ink_lane, laneBatch_lane, Print.shape_lane]
  have eq : (false, a.batch.2) = a.batch := Prod.ext ho.symm rfl
  simp only [Print.Shape.isSolo, eq, true_and, ha]
  rw [audio]
  split
  · simp only [post, stripe, weight, and_self, ite_true, Bool.false_eq_true, ite_false]
    exact dye_smul ..
  · rw [smul_zero]

/-! ## Use of the paid signal -/

omit [Press]
section
variable {w} (he : e.OK) {f : Fiber} {l : Lease} {r} {q}
  (hf : Sticker e.desk l (e.gear w.1).tiled r q (dye w f))
include hf

theorem audio_price (v X wing) : Price q (audio w f v X wing) := by
  rw [audio]
  split
  · exact hf.price v X
  · exact fun _ => .zero

theorem audio_shift (v X wing x) {z z'} (h : IntK (z' - z) ∨ (e.gear w.1).tiled = false) :
    audio w f v X wing (z', x) = audio w f v X wing (z, x) := by
  unfold audio
  split
  · rcases h with h|h
    · have ht := hf.offset v X x z _ (cartInt_k.mpr h)
      simpa using ht
    · exact (hf.untiled h ..).trans (hf.untiled h ..).symm
  · rfl

include he

theorem audio_lifts (v X wing) : Lifts (audio w f v X wing) := by
  rw [audio]
  split
  · have ht : Lifts (fun zx : K × K4 => (v, X + clocking e zx.2, zx)) :=
      .pair (.const _) (.pair
        (.add (.const _) ((uniform_clocking he).lifts.comp (.snd .id) (Set.mapsTo_univ ..))) .id)
    refine (hf.lifts.comp ht (Set.mapsTo_univ ..)).congr fun zx _ => ?_
    change dye w f v (X + clocking e zx.2 - clocking e zx.2) zx = _
    rw [add_sub_cancel_right]
  · exact .const 0

end

/-! ## Gain margin, including any regular background -/

theorem pay_bare : q + gap * c 179 ≤ start w q + gap * c 180 := by
  yearprice []

variable {q} {L : K}

theorem transfer (f : KnotFrame) (d : Framelet) (W Y : K4 → KC)
    (target : KC)
    (h : Price (start w q + s 108000) (film e.y L f Y d - target))
    (he : ∀ i, Price (q + gap * c 179)
      (W (knot e.y L f d i) - Y (knot e.y L f d i))) :
    Price (q + gap) (film e.y L f W d - target) := by
  have hn : Price (q + gap) (film e.y L f W d - film e.y L f Y d) := by
    rw [← film_sub]
    refine (price_dd_raw he).mono ?_
    unfold grain
    yearprice [d.le]
  have hh := hn.add (h.mono (by yearprice []))
  rwa [sub_add_sub_cancel] at hh

end Dowel
end

section

open Credit Pen Ribbon Pass Dowel DSL ZoomCalc
open Dict Dict.Mint SlotAperture

/-! ## Preparing synthesis

All posing done simultaneously for spectators and tone dials.
We preserve a predicate on views through synthesis: agreement on V
with some Weft fiber. Only glow through shade; V takes care of canvas.
-/

variable [Request] [Design] [Forecast] [Zoom]

abbrev Cases := K × Credit.Dials
abbrev pose (r : Mint.Ray Cases) (t : K) : Pos := (r.i.1, r.z, r.l, t)
abbrev seek (p : Pos) (X : Credit.Dials) : Mint.Ray Cases :=
  ⟨(p.1,X), p.2.1, p.2.2.1⟩
abbrev here (f : Fiber) : Mint.View Cases :=
  fun r t => f r.i.2 (pose r t)

variable [Press] {e : Venue} (w : e.Wings) (s : Spool)
local notation "k" => (e.y.key (Subtype.val (Prod.fst w)))
local notation "pen" => (e.y.pen (Subtype.val (Prod.fst w)))

def sleeve : Sleeve (Print.staff e.y.menu) Cases where
  gear _ := e.gear w.1
  snap i := e.snap w.1 i.1
  e _ := w.2
  shade r := ShadeLE 0.022 (s r.i.1 r.z r.l)
  gloss := 0
  waste := 0

local notation "U" => sleeve w s
variable {w s} {r : Mint.Ray Cases} {t : K} {g : K} {p : Pos} {tray : Tray}

lemma day (h : (U).V r t) : Day w s (pose r t) :=
  ⟨h.1, (ShadeLE.of_le (by norm_num : (0.062 : K) ≤ 0.17)).trans h.2⟩

lemma atNoon (h : Noon w s p) (X) :
    (U).V (seek p X) p.2.2.2 := by
  have h' := h.mono (by norm_num : (0.022 : K) ≤ 0.03) (by norm_num : (0.17 : K) ≤ 0.61)
  exact ⟨h'.glow, h'.canvas⟩

omit [Press] in
lemma atLight (hg : 0.03 ≤ g) (h : Lit w s g 0.615 p) : Noon w s p :=
  h.mono hg (by norm_num)

lemma shade [ArcTheory] (h : Booth tray w s) : (U).ShadeSound (pen 2) where
  shine hr := le_trans (by norm_num) (h.shade le_rfl hr le_rfl le_rfl).2
  band hr := (h.shade le_rfl hr (by norm_num) (by norm_num)).1
  near {j z l} hr hz hl := ShadeLE.of_high_right hr (glow_high h.works (by simp)
    (hz.mono (by yearprice [])) (hl.mono (by
      yearprice [(e.y.width_bounds (Year.penPage w.1) 0).1])))
  deck {j t a} hr ha := by
    change ShadeLE _ (s j.i.1 j.z a.1)
    rw [← h.works.mate ha]; exact hr
  shift {j z} hr hz := by
    change ShadeLE _ (s j.i.1 z j.l)
    rw [h.works.periodic _ _ hz]; exact hr

variable (w s)

/-- Setup for one correction delivery. -/
structure Salon (tray : Tray) (a : Addr e.y) (l : Lease) (g : K) : Prop
    extends Booth tray w s where
  built (v) : (e.snap w.1 v).Built k (e.gear w.1)
  wing : a.wing = w.2
  txn : a.task.solo = false
  lease : l.Good e.y e.j
  glow : 0.03 ≤ g

variable (a : Addr e.y) (l : Lease) (g : K)

abbrev plaid := Weft w s g 0.615 l (a.rate w.1 false)

def wove (f : Mint.View Cases) : Prop :=
  ∃ F, plaid w s a l g F ∧ ∀ ⦃r t⦄, (U).V r t → f r t = here F r t

variable {w s a l g}

namespace Salon
variable (h : Salon w s tray a l g)
include h

theorem setup [ArcTheory] : Program.Setup k (U) (e.leaf.knob w.1) :=
  let badge := (h.ok.active w).leaflet
  ⟨⟨fun _ => h.built _, shade h.toBooth⟩, fun _ => rfl,
   fun i => ⟨badge.knob _ i, badge.knob_pos _ i⟩⟩

theorem mid : Mid g 0.615 := ⟨le_trans (by norm_num) h.glow, by norm_num⟩

theorem lighting [KnotFrame.Theory] (d : Day w s p) : Lighting w p := by
  refine ⟨h.posed d, ?_⟩
  rw [station_family]
  exact h.ready.valid (h.region d)

variable [ArcTheory] [ChartTheory]
local notation "P" => wove w s a l g
local notation "W" => plaid w s a l g

theorem wide [Stave.Theory] {f} (hf : P f) : (U).Wide (pen 2) f := by
  obtain ⟨F,hF,he⟩ := hf
  have hu := hF.wide h.toLoom h.lease.range h.mid 2
  let m (i : Cases) (z : K × Coord K) := (i.2, i.1, z)
  constructor
  · intro i
    have l : Lifts (m i) := .pair (.const _) (.pair (.const _) .id)
    have li := l.mono (Set.subset_univ ((U).patch i))
    exact (hu.lifts.comp li (Set.mapsTo_univ ..)).congr (fun _ hz => (he hz).symm)
  · intro i z hz
    have mv : Set.MapsTo (m i) (disc (pen 2) z) (disc (pen 2) (m i z)) := by
      intro x hx
      simp only [m, disc_prod] at hx ⊢
      exact ⟨mem_disc_self, mem_disc_self, hx⟩
    exact ((hu.hol _).comp (.pair (.const _) (.pair (.const _) .id)) mv).congr
      (fun _ hz' => (he (h.setup.license.through hz hz')).symm)

theorem dot [Stave.Theory] [TransferTheory] [FilterTheory] {f} (hf : P f) :
    P (Mint.dot f) := by
  obtain ⟨F,hF,he⟩ := hf
  refine ⟨_, hF.dot h.toLoom h.lease h.mid, ?_⟩
  intro j t hj
  refine difZ_congr (g := here F j) ?_ 1
  have hj : (j.z,j.l,t) ∈ (U).patch j.i := hj
  filter_upwards [disc_mem_nhdsZ (pen 2)] with t' ht
  refine he (h.setup.license.through hj (show (_,_,t') ∈ _ from ?_))
  simp only [disc_prod]
  exact ⟨mem_disc_self, mem_disc_self, ht⟩

omit [ArcTheory] [ChartTheory] in
theorem acts {d : Pos → K} (hd : Stilt w s d) :
    Acts P (fun j t => d (pose j t)) := by
  intro f hf
  obtain ⟨F,hF,he⟩ := hf
  refine ⟨_, hF.mul h.toLoom h.lease.range h.mid hd.ofK, fun j t hj => ?_⟩
  exact congrArg ((d (pose j t) : KC) * ·) (he hj)

/-- Synthesizer operations realized, including differentiation
(with tone parameters fixed) and all requested geometric multipliers. -/
theorem weaver [Stave.Theory] [TransferTheory] [FilterTheory] [ElemTheory]
    {d} (hd : Price 0 d) : Program.Weaver k (U) P d where
  wide := h.wide
  congr := fun ⟨F,hF,e⟩ eq => ⟨F,hF,fun _ _ hz => (eq hz).symm.trans (e hz)⟩
  zero := ⟨0,Weft.zero,fun _ _ _ => rfl⟩
  add := fun ⟨F,hF,ef⟩ ⟨G,hG,eg⟩ =>
    ⟨_, hF.add h.ok.badge.good.disjoint hG, fun _ _ hz => congrArg₂ (· + ·) (ef hz) (eg hz)⟩
  smul z := fun ⟨F,hF,ef⟩ => ⟨_, hF.smul z, fun _ _ hz => congrArg (z • ·) (ef hz)⟩
  dot := h.dot
  stretch := h.acts h.stretch_stilt
  g' := h.acts h.speed_stilt
  inv_sqrt := h.acts h.inv_sqrt_stilt
  canvas := h.acts (h.canvasPaint.ramp 0.27 0.31).stilt
  G i j := h.acts (h.inv_stilt.entry i j)
  pol i j := h.acts (h.pol_stilt.entry i j)
  quad := by
    have hm : Price 0 (![1,d] : Fin 2 → K) := by
      intro i
      fin_cases i
      · exact Price.one
      · exact hd
    exact h.acts (h.quad_inv hm ExactPrice.one.low)

variable {T : Table e} {q : ℝ} {D : Framelet → Fiber}

omit h [Press] [ArcTheory] [ChartTheory] in
private lemma spow {z : Pos → K} (hz : Stilt w s z) (n : ℕ) :
    Stilt w s (fun p => z p ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Stilt.const (w := w) (s := s) (1:K)
  | succ n ih => simpa only [pow_succ] using ih.mul hz

omit [ArcTheory] [ChartTheory] in
lemma solved (hf : ∀ d, W (D d)) (d : Framelet) :
    W (T.decode D d) := by
  have x (c : Framelet) := (hf c).smul (T.N d c)
  convert Weft.sum (I := Finset.univ) h.ok.badge.good.disjoint (fun c _ => x c) using 1
  funext X p
  simp only [Table.decode, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => Algebra.smul_def _ _

lemma quality [KnotFrame.Theory] (hf : ∀ d, W (D d)) (d : Framelet) :
    P (here (T.ore w q D d)) := by
  have hd : Stilt w s (drag w) := (spow h.area_stilt 24).mul (spow h.rho_inv 2)
  have hs := h.solved (T := T) hf d
  have hm := (Stilt.const ((Dowel.unit w q)⁻¹)).mul hd.ofK
  exact ⟨_, hs.mul h.toLoom h.lease.range h.mid hm, fun _ _ _ => rfl⟩

/-- At high enough glow/canvas we both carry the signal and meet
the support rules for physical payment. -/
lemma hire {v : Mint.View Cases} (hv : Program.Stitch (U) k P v) :
    ∃ F, W F ∧ Price (-pen 1700) F ∧
      ∀ i : Cases, (U).Hired i v (audio w F i.1 i.2) := by
  obtain ⟨F,hf,he⟩ := hv.mem
  have hp : Price (-pen 1700) F := by
    intro X p
    by_cases hn : F X p = 0
    · rw [hn]; exact .zero
    have d := atNoon (atLight h.glow (hf.shade _ _ hn)) X
    have hp := hv.paid d
    rw [he d] at hp
    exact hp
  have hs := hf.sticker h.toLoom h.mid h.lease.range hp
  refine ⟨F,hf,hp,fun i => ⟨?_, ?_, audio_lifts h.ok hs _ _, audio_shift hs _ _⟩⟩
  · intro z launch t hd
    rw [audio, ite_eq_left (show (U).e i = w.2 from rfl), he hd]
    exact hf.dressed h.toLoom h.mid (h.on (day hd))
  · intro wing z x hn
    rw [audio] at hn
    split at hn
    · rename_i eq
      obtain ⟨⟨b,t⟩,he,hd⟩ := hf.occupy h.toLoom h.mid _ _ _ _ hn
      exact ⟨eq,b,t,atNoon (atLight h.glow hd) i.2,he.symm⟩
    · exact (hn rfl).elim

section
omit h
variable (w s a)

/-- Polarization receipt at the full yaw, using the **first** node. -/
def value (d : Framelet) (i : Print.Pols) (F : Fiber) : Fiber :=
  fun X p =>
    (Program.wy (e.snap w.1 p.1) w.2 p.2.1 p.2.2 (Dowel.line e d).val i : KC) *
    Program.scalar (sleeve w s) (seek p X) p.2.2.2
      (Print.lane _ a.batch.2 (.optic (Dowel.line e d) 0 i)) (audio w F p.1 X)

end

theorem synthesize [Stave.Theory] [TransferTheory] [FilterTheory] [ElemTheory]
    [KnotFrame.Theory] [ProgramTheory]
    (hT : T.Good w) (hf : ∀ d, W (D d)) (hp : Price q D)
    (d : Framelet) :
    ∃ F : Print.Pols → Fiber,
      (∀ i, W (F i)) ∧ Price (-pen 1700) F ∧
      ∀ X p, Noon w s p → Price (pen 80)
        ((∑ i, value w s a d i (F i) X p) - T.ore w q D d X p) := by
  obtain ⟨G, hg⟩ := ProgramTheory.optical h.setup a.batch.2 (Dowel.line e d) 0
    (h.weaver (Price.natCast _)) (h.quality (T := T) (q := q) hf d)
    (fun _ _ hz => hT.price_ore hp (h.lighting (day hz)) d _)
  choose F hF hp hh using fun i => h.hire (hg.stitch i)
  refine ⟨F,hF,hp,fun X p hn => hg.receipt (atNoon hn X) ?_ _ (fun i => hh i _)⟩
  exact (hn.canvas.gt (.milli (by norm_num))).le

end Salon
end

open Credit Pen Ribbon Pass Dowel DSL ZoomCalc WZ
variable [Request] [Design] [Forecast] [Zoom] [Press]

/-! ## Playing a polarity -/

variable {e : Venue} (w : e.Wings) (s : Spool)
local notation "pen" => e.y.pen (Subtype.val (Prod.fst w))
local notation "m" => e.y.menu

def site (p : Pos) : Pole.Site := ⟨w.2, p.2.1, p.2.2, Pi.single 0 1⟩
abbrev clock (p : Pos) : Clock Tone.Tick := fun _ => clk w p

structure Open : Prop where
  lit (p) : Noon w s p → ∀ a f X,
    (site w p).Lit ((gig w a).slip f false p.1 X (clock w p)) zone
  knots (p) : Noon w s p → ∀ d i,
    (site w p).sample (e.snap w.1 p.1) e.y d i ∈ zone

variable (q : ℝ) (T : Table e) (d : Framelet) (i : Print.Pols) (F : Fiber)

def song (v : K) (X : Credit.Dials) : Pole.Play m :=
  ⟨Dowel.line e d, i, T.a d, Dowel.unit w q, audio w F v X⟩

variable {w s q T d i F} {tray : Tray} {a : Addr e.y} {l : Lease} {g : K}
local notation "G" => gig w a
local notation "ticket" => T.post w q a d i F
local notation "part" => song w q T d i F

namespace Salon

variable (h : Salon w s tray a l g) (v : K) (X : Credit.Dials) (t : Clock Tone.Tick)
local notation "slip" => Gig.slip G ticket false v X t

include h in
lemma drum (n : Node e) (b j) :
    (slip).drum ((part v X).lane slip n) b j false = beat w a := by
  refine Dowel.drum w a ?_ b j false
  change laneBatch _ (Print.lane m a.batch.2 (.optic _ _ _)) = _
  rw [laneBatch_lane]
  exact Prod.ext h.txn.symm rfl

include h in
lemma rate (n : Node e) (b) : (part v X).rate slip n b = T.coin w q a d n := by
  rw [Pole.Play.rate]
  have eq : ∏ j, (slip).drum ((part v X).lane slip n) b j false = (beat w a)^24 := by
    calc
      _ = ∏ _j : Fin 24, beat w a := Finset.prod_congr rfl fun j _ => h.drum v X t n b j
      _ = _ := by simp
  rw [eq, mul_comm ((beat w a)^24), Table.coin]
  rw [mul_comm _ (slip).snap.mill.α, KC.ofK_mul, mul_pow, ← mul_assoc (part v X).base]
  rfl

section

variable [ArcTheory] [ChartTheory] (ht : T.Good w)
  (hf : plaid w s a l g F) (hp : Price (-e.y.pen w.1 1700) F)
include h ht hf hp

lemma runs : (part v X).Runs slip (start w q) := by
  have hs := hf.sticker h.toLoom h.mid h.lease.range hp
  refine ⟨h.txn, rfl, rfl, h.ok.lambda.ofK, ⟨e.leaf.knob w.1, rfl⟩, fun n => (ht.a d n).price,
    fun n => (ht.a d n).low.ne_zero, ht.vanish d,
    (exact_unit w q).price, (exact_unit w q).low.ne_zero, ?_,
    audio_lifts h.ok hs v X, fun _ _ {_ _} hz => audio_shift hs v X _ _ (.inl hz), ?_, ?_, ?_⟩
  · intro b
    change Price (-pen 1999) _
    exact (audio_price hs v X b).mono (by yearprice [])
  · intro n b j; rw [h.drum]; exact (beat_exact w h.ok h.txn).low.ne_zero
  · intro n b; rw [h.rate]
    exact T.ink_paid w q h.wing h.txn d i F n v X b
  · intro j hj hn b
    exact T.ink_zero w q a d i F j hj hn v X b

lemma offer :
    (G).Play l (tab e q) ticket ∧ (ticket).Mirror e.group ∧ Housed w s g 0.615 ticket := by
  have eq : a.rate w.1 true = -(a.rate w.1 false) := by
    unfold Addr.rate
    split
    · ext; simp [Tuning.mark, Credit.sign, Pi.single_neg]
    · simp
  have hs (b neg) : Weft w s g 0.615 l (a.rate w.1 neg) (T.stripe w q a d i F b neg) := by
    have z := hf.smul (T.weight w q a d i b)
    cases neg
    · exact z
    · rw [eq]; exact z.conj
  refine ⟨⟨h.ok, w.1.property, h.lease, ?_⟩, ?_, fun b n => (hs b n).occupy h.toLoom h.mid⟩
  · intro b _ n
    exact (hs b n).sticker h.toLoom h.mid h.lease.range
      (ht.stripe_price w q d i h.ok h.txn hp b n)
  · apply Table.mirror
    exact fun b n => (hs b n).turns h.toLoom h.mid

end

lemma response (p : Pos) (c) :
    (part p.1 X).model ((G).slip ticket false p.1 X t) (site w p) c =
      T.factor w q p c d * value w s a d i F X p := by
  let L := (G).slip ticket false p.1 X t
  let P := part p.1 X
  let r := site w p
  have ef : Dowel.unit w q * (P.factor L r c : KC) = T.factor w q p c d := by
    change _ * ((T.J w c d * (station w p).rho^2 * (det w p)⁻¹^6 : K) : KC) = _
    rw [mul_assoc, mul_comm (T.J ..), KC.ofK_mul, ← mul_assoc]
    rfl
  have ev : P.row L r • P.wash L r = value w s a d i F X p := by
    rw [Algebra.smul_def]
    rfl
  rw [Pole.Play.model, ev, Algebra.smul_def, ← mul_assoc]
  exact congrArg (· * _) ef

variable [Chief] [GigTheory] [Pole.LaneTheory] [ChartTheory] [ArcTheory]
local notation "premium" => q + e.y.x * c 179

include h in
theorem capture (ho : Open w s) (ht : T.Good w) (hf : plaid w s a l g F)
    (hp : Price (-pen 1700) F) :
    Capture w s a l g q (fun c X p => T.factor w q p c d * value w s a d i F X p) ticket := by
  obtain ⟨play,mirror,housed⟩ := h.offer (d := d) (i := i) (q := q) ht hf hp
  have sg := play.success.single false
  have read (v X t) := sg.coupon v X t
  choose cup view good valid vac bare mean using read
  have rd (v X t) := Pole.LaneTheory.play e.y ⟨_,rfl⟩ (good v X t) (valid v X t)
    (h.runs v X t ht hf hp)
  have margin := pay_bare w q
  have vp (v X t x) : Price premium ((G).Vac ticket false v X t x) := by
    rw [vac]
    exact ((rd v X t).vac x).mono margin
  have bp (v X t z) (hz : z ∈ zone) : Price premium ((G).Bare ticket false v X t z) := by
    rw [bare _ _ _ hz]
    refine ((rd v X t).bare hz ?_).mono margin
    exact (show ExactPrice 0 z.2 from hz).price.mono
      (neg_nonpos.mpr (pen_pos _ _ _).le)
  have mir := play.success.mirror mirror false
  refine ⟨play,mirror,housed,?_,?_,?_⟩
  · rintro (_|_) v X t x
    · exact vp _ _ _ _
    intro j k
    have vp := (vp v X t x j k).conj
    rw [mir.star] at vp
    exact vp
  · rintro (_|_) v X t z hz
    · exact bp v X t z hz
    have c := (bp v X t z hz).conj
    rw [mir.bare.star _ _ _ _ hz] at c
    exact c
  · intro c X p dnoon
    let v := p.1
    let t := clock w p
    have lt := ho.lit _ dnoon a ticket X
    have reading := (rd v X t).gain lt c
    rw [response (s := s)] at reading
    refine transfer w _ c _ _ _ reading ?_
    intro j
    let z := (site w p).sample (e.snap w.1 p.1) e.y c j
    have hz : z ∈ zone := ho.knots _ dnoon c j
    have hz0 : Gig.Q e v z = 0 := by
      obtain ⟨_, _, hf⟩ := lt.valid
      have hv : (station w p).quad z.2 = 0 := knot_quad hf.toLaws _ _
      change ((station w p).quad z.2 : KC) = _
      rw [hv, KC.ofK_zero]
    change Price premium ((G).W ticket false v X t z - (view v X t).mean z)
    rw [sg.trace _ _ _ _ hz, hz0, zero_mul, sub_zero, mean _ _ _ hz, add_sub_cancel_right]
    exact bp _ _ _ _ hz

end Salon

/-! ## Gathering the transactions -/

variable [Chief]

namespace Salon
variable (h : Salon w s tray a l g)
include h

omit [Chief] in
private lemma issue {ι : Type} (J : Finset ι) (f : ι → Item e.y)
    (hs : ∀ j, (G).Play l q (f j) ∧ (f j).Mirror e.group ∧ Housed w s g 0.615 (f j)) :
    (G).Play l q (∑ j ∈ J, f j) ∧
    (∑ j ∈ J, f j).Mirror e.group ∧
    Housed w s g 0.615 (∑ j ∈ J, f j) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨⟨h.ok, w.1.property, h.lease, .zero⟩, .zero, .zero⟩
  | @insert j J hj ih =>
    rw [Finset.sum_insert hj]
    exact ⟨(hs j).1.add ih.1, (hs j).2.1.add ih.2.1, (hs j).2.2.add ih.2.2⟩

variable [GigTheory] [Pole.LaneTheory] [ChartTheory] [ArcTheory]
  [Stave.Theory] [TransferTheory] [FilterTheory] [ElemTheory]
  [KnotFrame.Theory] [KnotTheory] [Dict.ProgramTheory] [Press.Rank]

theorem deliver (ho : Open w s) {D : Framelet → Fiber}
    (hf : ∀ c, plaid w s a l g (D c)) (hp : Price q D) :
    ∃ f, Capture w s a l g q D f := by
  obtain ⟨T,ht⟩ := Table.exists_good w h.ok Press.Rank.optical.left.tilt
  choose F hF hp pay using h.synthesize ht hf hp
  let f (j : Framelet × Print.Pols) := T.post w q a j.1 j.2 (F j.1 j.2)
  have hc (j : Framelet × Print.Pols) :=
    h.capture (q := q) (d := j.1) (i := j.2) ho ht (hF j.1 j.2) (hp j.1 j.2)
  have hv : ∀ j ∈ Finset.univ, (G).Valid (f j) := fun j _ => (hc j).play.valid
  obtain ⟨play, mir, housed⟩ := h.issue Finset.univ f fun j =>
    ⟨(hc j).play, (hc j).mirror, (hc j).housed⟩
  have hz := play.empty.valid
  refine ⟨_, play, mir, housed, ?_, ?_, ?_⟩
  · intro neg v X t x
    rw [hz.vac_sum hv]
    simp only [Finset.sum_apply]
    exact .sum fun j _ => (hc j).vac _ _ _ _ _
  · intro neg v X t z zp
    rw [hz.bare_sum hv _ _ _ _ _ zp]
    exact .sum fun j _ => (hc j).bare _ _ _ _ _ zp
  · intro c X p noon
    have lit := h.lighting (day_of_noon noon)
    let read (k : Item e.y) := Visage.tape w ((G).W k false) c X p
    have eq : read (∑ j, f j) = ∑ j, read (f j) := by
      let Y (j : Framelet × Print.Pols) (u : K4) :=
        (G).W (f j) false p.1 X (clock w p) (actual (e.wing w) p, u)
      refine Eq.trans (film_congr _ _ _ ?_) (film_sum _ _ _ Finset.univ Y c)
      exact fun i => hz.W_sum hv _ _ _ _ _ (ho.knots _ noon c i)
    change Price _ (read _ - _)
    rw [eq, Fintype.sum_prod_type]
    exact ht.collect lit (fun d i => value w s a d i (F d i) X p)
      (fun d i => read (f (d,i))) (fun d => pay d X p noon)
      (fun d i => (hc (d,i)).focus _ _ _ noon)

end Salon

omit [Chief] in
lemma canopy [KnotFrame.Theory] (he : e.OK) (hs : s.Works tray e w) : Open w s := by
  have lamp (p) (hn : Noon w s p) : Visage.Lamp w p :=
    Visage.lamp_of_day he hs (day_of_noon hn).glow (day_of_noon hn).canvas
  refine ⟨?_, fun p hn d i => ((lamp p hn).knot_mem he d i).1⟩
  intro p hn a f X
  have L := lamp p hn
  refine ⟨⟨L.face ?_, ?_⟩, ?_, ⟨_, Visage.small_charge w, L.valid⟩, ?_⟩
  · exact .trans (.of_le (by norm_num)) hn.canvas
  · change IntK (clk w p - clk w p)
    rw [sub_self]; exact .zero
  · exact (hn.canvas.gt (.milli (by norm_num))).le
  intro z hz
  have d : High (Tone.room e.y e.j) (z - (actual (e.wing w) p, (Visage.frame w p).send 0)) :=
    High.mono hz (Visage.aim_lt w 300000 105000).le
  refine ⟨?_, L.open_center z d⟩
  have t := L.center.add (d.snd.mono (by yearprice []))
  rw [Prod.snd_sub, add_sub_cancel] at t
  exact t

omit [Zoom] in
public theorem makeMapTheory [GigTheory] [Pole.LaneTheory] [ChartTheory] [ArcTheory]
    [Stave.Theory] [TransferTheory] [FilterTheory] [ElemTheory]
    [KnotFrame.Theory] [KnotTheory] [Dict.ProgramTheory] [Press.Rank]
    [Tuning.Theory] [Pass.Theory] :
    MapTheory := by
  constructor
  intro _ e he tray hr w s hs a ha hm l hl g hg q D hf hp
  let h : Salon w s tray a l g :=
    ⟨booth he hr hs, he.snap_built w, ha, hm, hl, hg⟩
  exact h.deliver (canopy he hs) hf hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Cameo.makeMapTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo
