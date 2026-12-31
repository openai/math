module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFSideband

/-!
# Stencils and spot data in angular frequency

ADS estimates for sideband interactions (hstable). We will get
estimates through two differences in frequency. In particular in
the large-mixer sector we will have analytic continuation over
frequency scales of order ℓ (in pricing), hence can actually pay
for the differences.

* `tickMark`, `printMark` centralize the stencil.
* `SmoothPrice` sends analytic priced estimates at a given width
  through the stencil. `crude` instead uses just lattice spacing.
* `zone`, `actual`: the domain for analytic estimates on the
  frequency pair, and the restricted domain of exact winding.
* `Note`, `Spot`: exact slot data versus more flexible centered
  expansions (shift and tilt of a post). Analyticity conditions on
  their motion.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

open Sideband

abbrev Desk := K × K
abbrev Paper := Desk → KC

inductive Axis | x | y

section

variable {p q c : ℝ} {s t : K} {F G : Paper} {X : Desk} {D : Set Desk}

def Axis.move (A : Axis) (t : K) (X : Desk) : Desk :=
  match A with
  | .x => (X.1-t,X.2)
  | .y => (X.1,X.2-t)

theorem Axis.zero (A : Axis) (X : Desk) : A.move 0 X = X := by
  cases A <;> simp [move]

theorem Axis.comm (A B : Axis) (s t : K) (X : Desk) :
    B.move t (A.move s X) = A.move s (B.move t X) := by
  cases A <;> cases B <;> simp only [move,sub_right_comm]

def Stable (D : Set Desk) (t : K) : Prop :=
  ∀ (A : Axis) ⦃X⦄, X ∈ D → A.move t X ∈ D

def Spread (D : Set Desk) : Prop := ∀ ⦃t⦄, High 0 t → Stable D t

def tickMark (t : K) (A : Axis) (i : Mark) (F : Paper) : Paper :=
  match i with
  | .front => F
  | .back => fun X => F (A.move t X)
  | .rise => fun X => t⁻¹ • (F X - F (A.move t X))

/-- Our two-mark stencil. -/
def printMark (t : K) (A B : Axis) (i j : Mark) (F : Paper) : Paper :=
  tickMark t A i (tickMark t B j F)

def up (i : Mark) : ℝ := if i = .rise then 1 else 0

def wears (i j : Mark) := up j + up i

variable (A B : Axis) (i j : Mark)

omit [Zoom] in
theorem wears_le : wears i j ≤ 2 := by unfold wears up; split_ifs <;> norm_num

omit [Zoom] in
theorem wears_one (h : i ≠ .rise ∨ j ≠ .rise) : wears i j ≤ 1 := by
  unfold wears up; split_ifs
  · exact False.elim (h.elim (· ‹_›) (· ‹_›))
  all_goals norm_num

omit [Zoom] in
theorem wears_zero (hi : i ≠ .rise) (hj : j ≠ .rise) : wears i j = 0 := by
  simp [wears,up,hi,hj]

theorem tick_add (t : K) (F G : Paper) :
    tickMark t A i (F+G) = tickMark t A i F + tickMark t A i G := by
  funext X
  cases i
  · rfl
  · rfl
  · simp only [tickMark,Pi.add_apply,add_sub_add_comm (F X),smul_add]

theorem tick_sub (t : K) (F G : Paper) :
    tickMark t A i (F-G) = tickMark t A i F - tickMark t A i G :=
  sub_eq_of_eq_add (by rw [← tick_add, sub_add_cancel]) |>.symm

theorem tick_congr (d : Stable D t) (h : Set.EqOn F G D) :
    Set.EqOn (tickMark t A i F) (tickMark t A i G) D := by
  intro X hX
  cases i
  exacts [h hX,h (d A hX),by simp only [tickMark,h hX,h (d A hX)]]

theorem print_add (t : K) (F G : Paper) :
    printMark t A B i j (F+G) = printMark t A B i j F + printMark t A B i j G := by
  unfold printMark; rw [tick_add,tick_add]

theorem print_sub (t : K) (F G : Paper) :
    printMark t A B i j (F-G) = printMark t A B i j F - printMark t A B i j G := by
  unfold printMark; rw [tick_sub,tick_sub]

theorem print_congr (d : Stable D t) (h : Set.EqOn F G D) :
    Set.EqOn (printMark t A B i j F) (printMark t A B i j G) D :=
  tick_congr _ _ d (tick_congr _ _ d h)

theorem print_mark (t : K) (H : K → K → KC) (x y : K) :
    mark i j t H x y = printMark t .x .y i j (Function.uncurry H) (x,y) := by
  cases i <;> cases j <;> rfl

def Fixed (D : Set Desk) (p : ℝ) (F : Paper) : Prop := ∀ X ∈ D, Price p (F X)

theorem Fixed.mono (h : Fixed D p F) (e : q ≤ p) : Fixed D q F :=
  fun X hX => (h X hX).mono e

theorem Fixed.tick (d : Stable D t) (h : Fixed D p F) (ht : Price (-c) t⁻¹) :
    Fixed D (p-up i*c) (tickMark t A i F) := by
  intro X hX
  cases i <;> simp only [tickMark,up,reduceCtorEq,↓reduceIte,zero_mul,sub_zero]
  exacts [h X hX,h _ (d A hX),by zprice [ht,h X hX,h _ (d A hX)]]

theorem Fixed.crude (d : Stable D t) (h : Fixed D p F) (ht : Price (-c) t⁻¹) :
    Fixed D (p-wears i j*c) (printMark t A B i j F) :=
  ((h.tick B j d ht).tick A i d ht).mono (by rw [wears, add_mul, sub_add_eq_sub_sub])

def Smooth (D : Set Desk) (c : ℝ) (F : Paper) : Prop :=
  ∀ (A : Axis), ∀ X ∈ D, Arc (fun t => F (A.move (mon c*t) X))

theorem Smooth.add (f : Smooth D c F) (g : Smooth D c G) : Smooth D c (F+G) :=
  fun A X hX => (f A X hX).add (g A X hX)

theorem Smooth.sub (f : Smooth D c F) (g : Smooth D c G) : Smooth D c (F-G) :=
  fun A X hX => (f A X hX).sub (g A X hX)

theorem Smooth.tick (d : Stable D t) (h : Smooth D c F) :
    Smooth D c (tickMark t A i F) := by
  intro B X hX
  have a := h B X hX
  have b : Arc (fun s => F (A.move t (B.move (mon c*s) X))) :=
    (h B _ (d A hX)).congr (fun s _ => congrArg F (A.comm ..))
  cases i
  exacts [a,b,(Arc.const _).smul (a.sub b)]

structure SmoothPrice (D : Set Desk) (c p : ℝ) (F : Paper) : Prop where
  arc : Smooth D c F
  cost : Fixed D p F

theorem factor_high {t} (ht : t ∈ delta) : High c (mon c*t) := by
  change High _ _ at ht
  zprice [ht]

theorem factor_mem (d : Spread D) (hc : 0 ≤ c) (hX : X ∈ D) (ht : t ∈ delta) :
    A.move (mon c*t) X ∈ D :=
  d ((factor_high ht).mono hc) A hX

variable [ArcTheory]

theorem arc_compare {f : K → KC} (h : Arc (fun s => f (mon c*s)))
    (hp : ∀ s ∈ delta, Price p (f (mon c*s))) (ht : Price q t) (hq : c < q) :
    Price (p+q-c) (f t - f 0) := by
  have hm : Price (q-c) (t/mon c) := by zprice [ht]
  have e := h.price_sub hp (show High 0 (t/mon c) from hm.high (by price [hq]))
    zero_mem_delta (q := q-c) (by rwa [sub_zero])
  rw [mul_div_cancel₀ _ (mon_pos c).ne', mul_zero] at e
  exact e.mono (by price [])

theorem SmoothPrice.tick (d : Spread D) (hc : 0 ≤ c)
    (h : SmoothPrice D c p F) (ht : High 0 t) :
    SmoothPrice D c (p-up i*c) (tickMark t A i F) := by
  refine ⟨h.arc.tick A i (d ht),?_⟩
  by_cases hz : t = 0
  · exact h.cost.tick A i (d ht) (by rw [hz,inv_zero]; zprice [])
  obtain ⟨q,hq⟩ := exists_exact hz
  rcases le_or_gt q c with e|e
  · exact h.cost.tick A i (d ht) (by zprice [hq,e])
  intro X hX
  cases i <;> simp only [up,tickMark,reduceCtorEq,↓reduceIte,zero_mul,sub_zero]
  · exact h.cost X hX
  · exact h.cost _ (d ht A hX)
  · have l := arc_compare (f := fun t => F (A.move t X)) (h.arc A X hX)
      (fun _ hs => h.cost _ (factor_mem A d hc hX hs)) hq.price e
    rw [Axis.zero, ← neg_sub (F X)] at l
    zprice [hq,l]

theorem SmoothPrice.pay (d : Spread D) (hc : 0 ≤ c)
    (h : SmoothPrice D c p F) (ht : High 0 t) :
    Fixed D (p-wears i j*c) (printMark t A B i j F) :=
  ((h.tick B j d hc ht).tick A i d hc ht).cost.mono (by rw [wears, add_mul, sub_add_eq_sub_sub])

end

/-! ## Desk domains -/

variable {a b : Key} {x y k t : K}

theorem haze_low (h : 1 ≲ₖ[haze] x) : Low 0 x := by
  rw [low_iff_kbound,mon_zero]; exact h.mono haze_le_thin

theorem haze_exact (h : x ≐ₖ[haze] 1) : ExactPrice 0 x :=
  ⟨haze_price h.1,haze_low h.2⟩

theorem haze_strict {p : ℝ} (hx : High p x) (hy : Low p y) : x ≺ₖ[haze] y :=
  ((high_iff_kstrict.mp hx).trans_bound (low_iff_kbound.mp hy)).mono haze_le_thin

structure Clear (a : Key) (x : K) : Prop where
  frm : a.L.frm = 1
  time : a.L.τ ≲ₖ[haze] 1
  radius : a.L.β ≐ₖ[haze] 1
  pos : 0 < a.f x
  freq : a.f x ≐ₖ[haze] 1

theorem clear_ok (h : a.Ok ℓ x) : Clear a x :=
  ⟨h.frm,h.time,h.radius,h.pos,h.freq⟩

namespace Clear

theorem ok (h : Clear a x) (e : IntK (x/ℓ^2)) : a.Ok ℓ x :=
  ⟨h.frm,h.time,h.radius,h.pos,h.freq,e⟩

theorem valid (h : Clear a x) : a.L.Valid := ⟨haze_price h.time,haze_exact h.radius⟩

theorem price_f (h : Clear a x) : ExactPrice 0 (a.f x) := haze_exact h.freq

theorem freq_f (h : Clear a x) : Freq 0 (a.f x) :=
  ⟨h.pos,by rw [neg_zero]; exact h.price_f.price,h.price_f.low⟩

theorem add (h : Clear a x) (ht : High 0 t) : Clear a (x+t) := by
  have e := haze_strict (show High 0 (t/a.L.β) by zprice [ht,h.valid.radius]) h.price_f.low
  have f : a.f (x+t) = a.f x + t/a.L.β := add_div ..
  refine ⟨h.frm,h.time,h.radius,?_,f.symm ▸ e.add_same.trans h.freq⟩
  rw [f]
  rw [add_comm]
  exact neg_lt_iff_pos_add.mp (abs_lt.mp (by rw [← abs_of_pos h.pos]; exact e.lt)).1

theorem sub (h : Clear a x) (ht : High 0 t) : Clear a (x-t) :=
  sub_eq_add_neg x t ▸ h.add ht.neg

theorem pair (hx : Clear a x) (hy : Clear b y) (hs : Spaced a b) :
    a.L.With b.L := by
  refine ⟨hx.frm.trans hy.frm.symm,hs.imp_right (Or.imp_right fun e => ?_)⟩
  exact haze_exact ⟨hx.time.sub hy.time,e⟩

end Clear

/-- Small integral-frequency stride. -/
structure Step (ℓ t : K) : Prop where
  high : High 0 t
  int : IntK (t/ℓ^2)

theorem Step.neg (h : Step ℓ t) : Step ℓ (-t) :=
  ⟨h.high.neg,by rw [neg_div]; exact h.int.neg⟩

theorem Step.add (h : Step ℓ t) (hx : a.Ok ℓ x) : a.Ok ℓ (x+t) :=
  ((clear_ok hx).add h.high).ok (by rw [add_div]; exact hx.wind.add h.int)

theorem Step.sub (h : Step ℓ t) (hx : a.Ok ℓ x) : a.Ok ℓ (x-t) :=
  sub_eq_add_neg x t ▸ h.neg.add hx

private theorem int_low (hx : IntK x) (hne : x ≠ 0) : Low 0 x := by
  refine haze_low (.of_abs_le ?_)
  rw [abs_one]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [abs_of_neg h]
    simpa only [zero_add] using IntK.zero.add_one_le hx.neg (neg_pos.mpr h)
  · rw [abs_of_pos h]
    simpa only [zero_add] using IntK.zero.add_one_le hx h

theorem Step.inv (h : Step ℓ t) (he : ExactPrice r ℓ) : Price (-(2*r)) t⁻¹ := by
  by_cases hz : t = 0
  · rw [hz,inv_zero]; zprice []
  have ht := int_low h.int (div_ne_zero hz (pow_ne_zero _ he.ne_zero))
  zprice [ht,he]

theorem range_step (he : ExactPrice r ℓ) (hr : 0 < r) (h : Range r k) :
    Step ℓ (bump ℓ k) := by
  unfold bump
  refine ⟨by zprice [he,h.2,hr],?_⟩
  simpa only [mul_div_cancel_left₀ _ (pow_ne_zero _ he.ne_zero)] using h.1

variable {p q : Pair} {X : Desk}

def zone (p q : Pair) : Set Desk := {X | Clear p.a X.1 ∧ Clear q.a X.2}

def actual (ℓ : K) (p q : Pair) : Set Desk := {X | p.a.Ok ℓ X.1 ∧ q.a.Ok ℓ X.2}

theorem actual_zone (h : X ∈ actual ℓ p q) : X ∈ zone p q :=
  ⟨clear_ok h.1,clear_ok h.2⟩

theorem spread_zone : Spread (zone p q) := by
  rintro t ht (_|_) X hx
  exacts [⟨hx.1.sub ht,hx.2⟩,⟨hx.1,hx.2.sub ht⟩]

theorem Step.stable (h : Step ℓ t) : Stable (actual ℓ p q) t := by
  rintro (_|_) X hx
  exacts [⟨h.sub hx.1,hx.2⟩,⟨hx.1,h.sub hx.2⟩]

structure Duet (p q : Pair) : Prop where
  spaced : Spaced p.a q.a
  pu : Sideband.Fit p.u
  pv : Sideband.Fit p.v
  qu : Sideband.Fit q.u
  qv : Sideband.Fit q.v

theorem duet (h : Good ℓ p q x y) : Duet p q :=
  ⟨h.spaced,h.pu,h.pv,h.qu,h.qv⟩

theorem actual_good (h : Good ℓ p q x y) : (x,y) ∈ actual ℓ p q :=
  ⟨h.left,h.right⟩

theorem Duet.geometry (h : Duet p q) (hx : X ∈ zone p q) :
    p.a.L.With q.a.L :=
  hx.1.pair hx.2 h.spaced

/-! ## Path helpers -/

structure Dither (c : ℝ) (u : K → K) : Prop where
  arc : Arc u
  step : ∀ t ∈ delta, High c (u t - u 0)

variable {c : ℝ} {u v : K → K}

namespace Dither

theorem const (c : ℝ) (x : K) : Dither c (fun _ => x) :=
  ⟨.const x,fun _ _ => by zprice []⟩

theorem add (h : Dither c u) (g : Dither c v) : Dither c (fun t => u t + v t) :=
  ⟨h.arc.add g.arc,fun t ht => by rw [add_sub_add_comm]; exact (h.step t ht).add (g.step t ht)⟩

theorem sub (h : Dither c u) (g : Dither c v) : Dither c (fun t => u t - v t) :=
  ⟨h.arc.sub g.arc,fun t ht => by rw [sub_sub_sub_comm]; exact (h.step t ht).sub (g.step t ht)⟩

theorem factor (c : ℝ) : Dither c (fun t => mon c*t) :=
  ⟨(Arc.const _).mul .id,fun _ ht => by rw [mul_zero, sub_zero]; exact factor_high ht⟩

theorem axes (c : ℝ) (A : Axis) (X : Desk) :
    Dither c (fun t => (A.move (mon c*t) X).1) ∧ Dither c (fun t => (A.move (mon c*t) X).2) := by
  cases A
  exacts [⟨(const ..).sub (factor _),const ..⟩,⟨const ..,(const ..).sub (factor _)⟩]

theorem freq (h : Dither c u) (g : a.L.Valid) : Dither c (fun t => a.f (u t)) := by
  unfold Key.f
  simp only [div_eq_mul_inv]
  refine ⟨h.arc.mul (.const _),fun t ht => ?_⟩
  rw [← sub_mul]
  zprice [g.radius,h.step t ht]

end Dither

end

open ZoomCalc Pack Hunt Sideband
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}
variable {a : Key} {x : K} {u : State}

abbrev scala (a : Key) (x : K) := (a.bowl x).D 0

namespace Clear

theorem d_pos (h : Clear a x) : 0 < scala a x :=
  K.sqrt_pos.mpr (mul_pos (abs_pos.mpr h.valid.radius.ne_zero) h.pos)

theorem d_exact (h : Clear a x) : ExactPrice 0 (scala a x) := by
  change ExactPrice _ (K.sqrt (|a.L.β| *a.f x))
  zprice +sign [h.valid.radius,h.price_f,h.pos]

theorem d_inv (h : Clear a x) : ExactPrice 0 (scala a x)⁻¹ := by zprice [h.d_exact]

theorem width_exact (h : Clear a x) : ExactPrice 0 (a.width x) := by
  change ExactPrice _ (|a.L.β| / scala a x)
  zprice [h.valid.radius,h.d_exact]

theorem env [QuadTheory] (h : Clear a x) (hu : Sideband.Fit u) :
    Sideband.Fit (a.env u x) :=
  ⟨by simpa only [add_zero] using! band_qDil hu.band (by rw [neg_zero]; exact h.d_inv.price) h.d_inv.low,
   by simpa only [sub_zero] using! price_qDil hu.price h.d_inv.low⟩

end Clear

/-- A cleared scalar quantity for arcs. -/
structure UnitArc (f : K → K) : Prop where
  arc : Arc f
  point : ∀ t ∈ delta, ExactPrice 0 (f t)

namespace UnitArc

variable [ArcTheory] {f : K → K}

theorem inv (h : UnitArc f) : UnitArc (fun t => (f t)⁻¹) :=
  ⟨h.arc.inv (fun t ht => (h.point t ht).price) (h.point _ zero_mem_delta).low,
   fun t ht => by zprice [h.point t ht]⟩

theorem ratio (h : UnitArc f) {t} (ht : t ∈ delta) : High 0 (f t / f 0 - 1) := by
  rw [div_sub_one (h.point _ zero_mem_delta).ne_zero]
  have e := h.arc.high_sub (fun t ht => (h.point t ht).price) ht zero_mem_delta
  zprice [e,h.point _ zero_mem_delta]

end UnitArc

structure LineArc (a : Key) (x : K → K) : Prop where
  clear : ∀ t ∈ delta, Clear a (x t)
  arc : Arc x

namespace LineArc

variable {v : K → K} (h : LineArc a v)
include h

theorem freq : UnitArc (fun t => a.f (v t)) := by
  unfold Key.f
  refine ⟨?_,fun t ht => (h.clear t ht).price_f⟩
  simp only [div_eq_mul_inv]
  exact h.arc.mul (.const _)

variable [Rack]

theorem scala_unit : UnitArc (fun t => scala a (v t)) := by
  have d t (ht : t ∈ delta) : ExactPrice 0 (|a.L.β| *a.f (v t)) := by
    zprice [(h.clear t ht).valid.radius,h.freq.point t ht]
  refine ⟨((Arc.const _).mul h.freq.arc).sqrt (d _ zero_mem_delta).low
    (fun t ht => (d t ht).price.sub (d _ zero_mem_delta).price),fun t ht => (h.clear t ht).d_exact⟩

theorem width : UnitArc (fun t => a.width (v t)) := by
  change UnitArc (fun t => |a.L.β| / scala a (v t))
  refine ⟨?_,fun t ht => (h.clear t ht).width_exact⟩
  simp only [div_eq_mul_inv]
  exact (Arc.const _).mul h.scala_unit.inv.arc

theorem env [QuadTheory] (hu : Sideband.Fit u) : Arc (fun t => a.env u (v t)) :=
  arc_qDil h.scala_unit.inv.arc (.const _) (fun _ _ => hu.band) (by price [])
    (fun _ ht => by rw [zero_add]; exact h.scala_unit.inv.ratio ht)

end LineArc

/-! ## Exact slots and spots -/

structure Note where
  a : Key
  u : State
  x : K

namespace Note

variable {n : Note}

def env (n : Note) := n.a.env n.u n.x
def leaf (n : Note) : Leaf := ⟨n.a.L,n.a.hel,fun _ => n.x,fun _ => n.env⟩

structure ClearTone (n : Note) : Prop where
  clear : Clear n.a n.x
  fit : Sideband.Fit n.u

structure Actual (ℓ : K) (n : Note) : Prop where
  ok : n.a.Ok ℓ n.x
  fit : Sideband.Fit n.u

theorem Actual.tone (h : n.Actual ℓ) : n.ClearTone := ⟨clear_ok h.ok,h.fit⟩

theorem Actual.clear (h : n.Actual ℓ) : Clear n.a n.x := h.tone.clear

variable [QuadTheory]

theorem ClearTone.env (h : n.ClearTone) : Sideband.Fit n.env := h.clear.env h.fit

theorem Actual.mild [Rack] (h : n.Actual ℓ) (l : Spool r m ℓ) :
    n.leaf.Mild r m ℓ := by
  refine ⟨⟨h.clear.valid,.const _,?_,fun _ => ?_,fun _ => h.clear.freq_f.mono l.nonneg⟩,
    Web.const (h.tone.env.band.mono l.nonneg l.nonneg)⟩
  · unfold Wind; change IntK (integralZ circleZ (fun _ => n.x) / ℓ^2)
    rw [circleZ_const]; exact h.ok.wind
  · simp only [leaf, difZ_const]; zprice []

end Note

/-- A note, with a reference frequency `refHz` and a phase on
patch longitude `mode ξ`. For agreement with the note, the phase
must effect the shift from reference to note frequency (`Realized`).
Analytic continuation in reference frequency is useful. Another
trick is allowing independent variation of note frequency to
understand the effect of its `env` dilation. -/
structure Spot where
  n : Note
  refHz : K
  ξ : K

def Note.straight (n : Note) : Spot := ⟨n,n.x,0⟩

namespace Spot

variable (s : Spot)

def post (α : K) : Post :=
  ⟨s.n.a.L,α,s.n.a.f s.refHz⟩

def tile (k : Taper) : Tile :=
  dye (mode s.ξ) (fun z => k z.1 * s.n.env z.2)

def arrow (k : Taper) (α : K) : Arrow :=
  ⟨s.post α,s.n.a.hel,s.tile k⟩

def phase (ℓ α : K) : KC := stamp ℓ (fun _ => s.n.x) α

def weight (k : Taper) (t : K) := mode s.ξ t * k t

theorem row (k : Taper) (t : K) : (fun y => s.tile k (t,y)) = s.weight k t • s.n.env :=
  funext fun _ => (mul_assoc ..).symm

structure Ok (m : ℝ) : Prop where
  clear : Clear s.n.a s.refHz
  tone : s.n.ClearTone
  tilt : Price (-(bigW m)) s.ξ

structure Realized (m : ℝ) (ℓ : K) : Prop extends s.Ok m where
  wind : s.n.Actual ℓ
  own : s.refHz + ℓ*s.ξ = s.n.x

theorem phase_price (ℓ α : K) : Price 0 (s.phase ℓ α) := by unfold phase stamp; zprice []

variable {s} {k : Taper}

namespace Ok

theorem post (h : s.Ok m) (α : K) : (s.post α).Mild 0 := ⟨h.clear.valid,h.clear.freq_f⟩

variable [QuadTheory]

theorem row_band (h : s.Ok m) (k : Taper) (t : K) :
    Band 0 (fun y => s.tile k (t,y)) := by
  rw [row]
  exact h.tone.env.band.const_smul (s.weight k t)

variable (h : s.Ok m) (l : Spool r m ℓ) (hk : Shade m k)
include h l hk

theorem price : Price (-(bigW m)) (s.tile k) := by
  rintro ⟨t,y⟩
  show Price _ (KC.phase _ * (k t * s.n.env y))
  zprice [hk.price t,h.tone.env.price y,l.active]

variable [Rack]

theorem band : Band (bigW m) (s.tile k) := by
  have a : awning m ≤ bigW m := by price [l.active]
  have b : 0 ≤ bigW m := by price [l.active]
  exact (mode_ink h.tilt).dye_band
    ((hk.band.mono a a).tensor (h.tone.env.band.mono b b) (LinearMap.mul K KC))

theorem mild (α : K) : (s.arrow k α).Mild (bigW m) :=
  ⟨(h.post α).mono (by price [l.active]),h.band l hk⟩

theorem paid (α : K) : Paid (bigW m) (s.arrow k α) 1 :=
  ⟨h.mild l hk α,by rw [one_smul]; exact h.price l hk⟩

theorem nice (α : K) : RadNice ((s.arrow k α).signal ℓ) :=
  l.big (h.mild l hk α)

theorem gang {X R : Type} [Reps X R] {α : X → K} (ha : Lifts α) :
    Gang (fun x => (s.arrow k (α x)).signal ℓ) Set.univ :=
  l.big_stage.gang (Q := fun x => s.post (α x)) (g := fun _ => s.tile k)
    (liftsOn_post_iff.mpr ⟨.const _,ha,.const _⟩) (fun _ _ => (h.mild l hk _).1)
    (LiftsOn.id.snd.post (h.band l hk).lifts) (fun _ _ => h.band l hk)

end Ok

theorem Realized.strip_eq [RibbonTheory] [Rack] (h : s.Realized m ℓ) (he : ℓ ≠ 0)
    (k : Taper) (α : K) :
    strip ℓ s.n.leaf k α = s.phase ℓ α • (s.arrow k α).signal ℓ := by
  have e : slide (s.post α) (ℓ*s.ξ) = s.n.leaf.post α :=
    Post.ext rfl rfl (show s.refHz / s.n.a.L.β + ℓ*s.ξ / s.n.a.L.β = s.n.x / s.n.a.L.β by
      rw [← add_div,h.own])
  have f : s.n.leaf.tile ℓ α k = (fun z => k z.1 * s.n.env z.2) := by
    funext z
    simp only [Leaf.tile, Note.leaf, chirp_const he, mul_one]
  apply congrArg (s.phase ℓ α • ·)
  change _ = (s.post α).vector _ _ (dye _ _)
  rw [vector_mode (P := s.post α) h.clear.valid he, e, f]
  rfl

end Spot

variable {n : Note}

theorem Note.ClearTone.straight (h : n.ClearTone) : n.straight.Ok m :=
  ⟨h.clear,h, show Price _ (0 : K) by zprice []⟩

theorem Note.Actual.straight (h : n.Actual ℓ) : n.straight.Realized m ℓ :=
  ⟨h.tone.straight,h,by simp [Note.straight]⟩

/-- Motion on spots. -/
structure Chroma (c : ℝ) (s : K → Spot) : Prop where
  post (α : K) : Post.Move (fun t => (s t).post α) c
  tile (k : Taper) : Arc (fun t => (s t).tile k)
  hel : ∀ t ∈ delta, (s t).n.a.hel = (s 0).n.a.hel

theorem Chroma.mono {c d : ℝ} {s : K → Spot} (h : Chroma c s) (e : d ≤ c) :
    Chroma d s :=
  ⟨fun α => move_mono (h.post α) e,h.tile,h.hel⟩

theorem chroma [Rack] [QuadTheory] {c : ℝ} {v w : K → K}
    (h : Dither c v) (g : LineArc a w) (hu : Sideband.Fit u) (ξ : K) :
    Chroma c (fun t => ⟨⟨a,u,w t⟩,v t,ξ⟩) := by
  refine ⟨fun α => ?_,fun k z => ?_,fun _ _ => rfl⟩
  · have d := h.freq (g.clear _ zero_mem_delta).valid
    change Post.Move (fun t => ⟨a.L,α,a.f (v t)⟩) c
    refine ⟨⟨.const _,.const _,d.arc⟩,?_,?_,?_,?_,d.step⟩ <;>
      intro t _ <;> rw [sub_self] <;> zprice []
  · exact (Arc.const (mode ξ z.1)).mul ((Arc.const _).mul (g.env hu z.2))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
