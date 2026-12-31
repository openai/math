module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score.Ruler.Bright
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Carrier.Volterra

/-!
# Plane kernel: shooting

Given a bank of synthesis problems satisfying the budget (`Calls`),
we construct the path required in Control and hence obtain widths.
`makeSolver` completes the API.

On a tail `z ≥ anchor`, with anchor somewhat before the target can become
nonzero, we solve with zero initial values. The ODE is Lipschitz with
constant majorized by a fixed multiple of `1/z + 1/chi(z)`. Here the
coefficient needs to be a *standard integer*, hence the uniform
bounds in Bright. Although `z` can be very small, the growth is controlled
by a power weight; using Volterra we get price with controlled loss,
lifts, and arc-analyticity on this tail. It's then easy to extend by zero
since solutions are already zero on an overlap of exact-price `r` width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped Matrix

namespace Score.Ruler
open Mono.Carrier
variable [Zoom] {V : Type} [Fintype V] {N : ℕ}
namespace Bank
variable (b : Bank V N)

/-! ## The ODE on the tail -/

def anchor := mon b.r / 2
def late : Set b.Base := {y | b.anchor ≤ y.2}
def tail := b.pad.cut b.late

lemma positive : 0 < b.anchor := half_pos (mon_pos b.r)

lemma anchor_lt : b.anchor < mon b.r := half_lt_self (mon_pos _)

lemma room : mon b.r < b.Z := by linarith [b.calls.ok.1, mon_pos b.r]

lemma low_half {p : ℝ} {x : K} (h : Low p x) : Low p (x / 2) := by
  simpa using h.div (b := 2) (Price.ofNat 2) (by norm_num)

lemma low : Low b.r b.anchor := low_half (ExactPrice.mon _).low

lemma down {y} (h : y ∈ b.tail.s) : y.2 ∈ Icc b.anchor b.Z := ⟨h.2, h.1.2.2⟩

lemma up {x z} (hx : x ∈ b.I.s) (hz : z ∈ Icc b.anchor b.Z) :
    (x, z) ∈ b.tail.s := ⟨⟨hx, b.positive.le.trans hz.1, hz.2⟩, hz.1⟩

lemma depth_pos {y} (h : y ∈ b.tail.s) : 0 < y.2 :=
  b.positive.trans_le h.2

lemma low_depth {y} (h : y ∈ b.tail.s) : Low b.r y.2 := b.low.of_abs_le (by
  rw [abs_of_pos b.positive]; exact (b.down h).1.trans (le_abs_self _))

lemma chi_exact {y} (h : y ∈ b.tail.s) : ExactPrice 0 (chi y.2) :=
  ⟨((chi_bright V N).fringe b).price h.1, b.calls.sep.low.of_abs_le (by
    unfold chi
    rw [abs_of_pos (sub_pos.mpr b.calls.ok.2)]
    exact (sub_le_sub_left h.1.2.2 _).trans (le_abs_self _))⟩

lemma low_sin {y} (h : y ∈ b.tail.s) : Low b.r y.2.sin :=
  (low_half (b.low_depth h)).of_abs_le (by
    have hp := b.depth_pos h
    rw [abs_of_pos (half_pos hp)]
    refine le_trans ?_ ((sin_lower hp (b.site h.1).chi_pos).trans (le_abs_self _))
    have he : (2 : K)⁻¹ ≤ 2 / K.pi := (le_div_iff₀ K.pi_pos).mpr (by linarith [pi_small])
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right he hp.le)

variable [ArcTheory]

lemma locked : b.tail.Locked b.r (fun y => y.2) := by
  apply Pad.locked_of_sub (P := b.tail) (f := fun y => y.2) (fun _ h => h.plot.2.1)
  exact fun _ h => ⟨_, le_rfl, b.low_depth h.zero, fun _ ht =>
    High.price (h.plot.2.2 ht)⟩

variable [ElemTheory]

lemma sine : Fringe b.tail (-b.r) (fun y => y.2.sin⁻¹) := by
  have h : Fringe b.tail 0 (fun y => y.2.sin) := ((sin_bright V N).fringe b).cut
  apply h.inv_locked
  apply Pad.locked_of_sub (fun _ p => h.arc p)
  exact fun g p => ⟨_, le_rfl, b.low_sin p.zero, fun t ht => Price.of_abs_le
    (High.price (p.plot.2.2 ht)) (K.abs_sin_sub_sin_le ..)⟩

lemma length : Fringe b.tail (-b.r) (fun y => Lt y.2) := by
  simpa [tail, Lt, div_eq_mul_inv] using (((chi_bright V N).fringe b).cut.mul b.sine)

lemma scale : Fringe b.tail (-b.r) (fun y => (rate (b.t y) y.2)⁻¹) := by
  have c : Fringe b.tail 0 (fun y => chi y.2) := ((chi_bright V N).fringe b).cut
  have d := c.inv (fun _ h => (b.chi_exact h).low)
  have h := ((shift V N).fringe b).cut.mul (b.sine.mul d)
  simpa [tail, rate, div_eq_mul_inv, mul_comm] using h

def ask (y : b.Base) := Desk.ask (b.T y.1) y.2

lemma fringe_ask : Fringe b.tail (b.p - 4 * b.r) b.ask := by
  have k : Fringe b.tail b.p (Function.uncurry b.T) := b.calls.target.cut
  have h := ((b.length.pow 2).mul (b.sine.pow 2)).smul k
  refine (h.mono (q := b.p - 4 * b.r) (by push_cast; linarith)).congr ?_
  intro y _
  change _ • b.T y.1 y.2 = (Lt y.2 ^ 2 / y.2.sin ^ 2) • b.T y.1 y.2
  rw [div_eq_mul_inv, inv_pow]

section Linear
omit [ArcTheory] [ElemTheory]
variable {X R : Type} [Reps X R]

lemma lift_feed {s : Set X} {L : X → Feed V →ₗ[K] K}
    (h : ∀ j, LiftsOn (fun x => L x (key j)) s)
    {g : X → Feed V} (hg : LiftsOn g s) : LiftsOn (fun x => L x (g x)) s := by
  have e := LiftsOn.sum (s := (Finset.univ : Finset (Ticket V))) (fun j _ => (hg.coord.apply j).mul (h j))
  simpa only [key_expand] using e

lemma arc_feed {L : K → Feed V →ₗ[K] K}
    (h : ∀ j, Arc (fun x => L x (key j)))
    {g : K → Feed V} (hg : Arc g) : Arc (fun x => L x (g x)) := by
  suffices Arc (fun x => ∑ j : Ticket V, Cart.coord (g x) j * L x (key j)) by
    simpa only [key_expand]
  apply Arc.sum
  intro j _
  exact ((Cart.arc_coord (f := g)).mpr hg).apply j |>.mul (h j)

lemma fringe_feed {P : Pad X} {L : X → Feed V →ₗ[K] K} {q : ℝ}
    (h : ∀ j, Fringe P 0 (fun x => L x (key j)))
    {g : X → Feed V} (hg : Fringe P q g) : Fringe P q (fun x => L x (g x)) := by
  suffices Fringe P (q + 0) (fun x => ∑ j : Ticket V, Cart.coord (g x) j * L x (key j)) by
    simpa only [key_expand, add_zero]
  exact Fringe.sum (fun j _ => (hg.coord.apply j).mul (h j))

end Linear

def field (x : b.X) := (b.d x).field (b.T x)
def next (y : b.Base) := (b.d y.1).step y.2

variable [IntegrationTheory] [GenericTheory]

lemma fringe_next (i j) :
    Fringe b.tail 0 (fun y => b.next y i (key j)) := ((step_bright V N i j).fringe b).cut

lemma lift_field {X R : Type} [Reps X R] {s : Set X} {f : X → b.Base} {g : X → State V}
    (hf : LiftsOn f s) (m : MapsTo f s b.tail.s) (hg : LiftsOn g s) :
    LiftsOn (fun x => b.field (f x).1 (f x).2 (g x)) s := by
  apply LiftsOn.pi
  intro i
  exact (b.scale.lift.comp hf m).mul (lift_feed (L := fun x => b.next (f x) i)
    (fun j => (b.fringe_next i j).lift.comp hf m)
    ((b.fringe_ask.lift.comp hf m).pair hg))

lemma arc_field {g} (h : b.tail.Path g) {x} (a : Arc x) :
    Arc (fun u => b.field (g u).1 (g u).2 (x u)) := by
  apply arc_pi_iff.mpr
  intro i
  exact (b.scale.arc h).mul (arc_feed (L := fun u => b.next (g u) i)
    (fun j => (b.fringe_next i j).arc h) ((b.fringe_ask.arc h).pair a))

lemma fringe_source : Fringe b.tail (b.p - 5 * b.r) (fun y => b.field y.1 y.2 0) := by
  apply Fringe.pi
  intro i
  have t := fringe_feed (L := fun y => b.next y i) (b.fringe_next i)
    (b.fringe_ask.pair Fringe.zero)
  exact (b.scale.mul t).mono (by linarith)

/-! ## Volterra estimate on the tail -/

section
omit [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

lemma top_price : Price 0 (K.pi / 2) :=
  (Price.ofNat 2).of_abs_le (by
    rw [abs_of_pos (half_pos K.pi_pos)]
    exact le_trans (by linarith [pi_small]) (le_abs_self _))

lemma swing {g} (h : b.tail.Path g) {u} (hu : u ∈ Icc (0 : K) 1) :
    b.tail.Path (fun t => ((g t).1, b.anchor + u * ((g t).2 - b.anchor))) := by
  have p : Price 0 u := Price.one.of_abs_le (by rw [abs_of_nonneg hu.1, abs_one]; exact hu.2)
  constructor
  · refine ⟨h.plot.1, (Arc.const _).add ((Arc.const _).mul (h.plot.2.1.sub (.const _))), ?_⟩
    intro t ht
    change High b.r (b.anchor + u * ((g t).2 - b.anchor) - (b.anchor + u * ((g 0).2 - b.anchor)))
    rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right]
    have a : High b.r ((g t).2 - (g 0).2) := h.plot.2.2 ht
    simpa using p.mul_high a
  · intro t ht
    have k := b.down (h.maps ht)
    have a := sub_nonneg.mpr k.1
    exact b.up (h.maps ht).1.1 ⟨le_add_of_nonneg_right (mul_nonneg hu.1 a),
      by linarith [mul_le_mul_of_nonneg_right hu.2 a, k.2]⟩
end

def Bounded (n : ℕ) := ∀ y ∈ b.pad.s, ∀ i j, |b.next y i (key j)| ≤ n

def w (n) := Mono.Carrier.weight b.anchor (K.pi / 2) (bill V N n) (bill V N n)

variable {n : ℕ}
local notation "cost₀" => cost (K.pi / 2) (bill V N n) (bill V N n)

lemma whistle (k : b.Bounded n) {x} (hx : x ∈ b.I.s) :
    Whistle (b.field x) (b.w n) cost₀ b.anchor b.Z := by
  apply whistle_power _ _ b.positive (b.anchor_lt.trans b.room).le b.calls.ok.2 top_price
  · exact b.lift_field ((LiftsOn.const x).pair LiftsOn.id.fst)
      (fun _ h => b.up hx h.1) LiftsOn.id.snd
  · intro t ht
    have h := b.up hx ht
    exact (b.d x).field_lip (b.T x) (b.site h.1) (b.depth_pos h)
      ((b.need hx).bound.D t h.1.2) n (k (x, t) h.1)

lemma horn (k : b.Bounded n) {y} (h : y ∈ b.tail.s) :
    Whistle (b.field y.1) (b.w n) cost₀ b.anchor y.2 :=
  (b.whistle k h.1.1).shorter (b.down h)

lemma price_source {y} (h : y ∈ b.tail.s) :
    ∀ t ∈ Icc b.anchor y.2, Price (b.p - 5 * b.r) (b.field y.1 t 0) :=
  fun t ht => b.fringe_source.price (x := (y.1, t)) (b.up h.1.1 ⟨ht.1, ht.2.trans (b.down h).2⟩)

omit [ElemTheory] [IntegrationTheory] [GenericTheory] in
lemma w_arc (n) {g} (h : b.tail.Path g) :
    Arc (fun t => b.w n (g t).2) ∧ Arc (fun t => (b.w n (g t).2)⁻¹) := by
  obtain ⟨_, _, e⟩ := b.locked h
  exact arc_weight _ _ h.plot.2.1 e (fun _ ht => b.chi_exact (h.maps ht)) _

variable [SolveTheory]

def part (y : b.Base) := Whistle.endpt (b.field y.1) b.anchor y.2

lemma lift_part (k : b.Bounded n) : LiftsOn b.part b.tail.s := by
  apply Whistle.lifts_endpt (F := fun y : b.Base => b.field y.1)
    (LiftsOn.const b.anchor) LiftsOn.id.snd (fun _ h => ⟨_, _, b.horn k h⟩)
  exact b.lift_field (LiftsOn.id.fst.fst.pair LiftsOn.id.snd.fst) (fun _ h =>
    b.up h.1.1.1 ⟨h.2.1, h.2.2.trans (b.down h.1).2⟩) LiftsOn.id.snd.snd

def price (n) := b.p - 5 * b.r + -(bill V N n * b.r)

lemma price_part (k : b.Bounded n) {y} (h : y ∈ b.tail.s) : Price (b.price n) (b.part y) :=
  (b.horn k h).price_endpt (q := -(bill V N n * b.r)) (b.price_source h)
    (price_weight (bill V N n) (bill V N n) b.low
      (((depth V N).fringe b).price (x := y) h.1) (b.chi_exact h).low)

lemma arc_part (k : b.Bounded n) {g} (h : b.tail.Path g) : Arc (fun t => b.part (g t)) := by
  apply Whistle.arc_endpt (p := b.p - 5 * b.r) (F := fun t => b.field (g t).1)
    (w := fun _ => b.w n) (L := fun _ => cost₀)
    (a := fun _ => b.anchor) (b := fun t => (g t).2)
  · exact fun t ht => b.horn k (y := g t) (h.maps ht)
  · exact h.plot.2.1.sub (Arc.const _)
  · exact fun t ht => b.price_source (y := g t) (h.maps ht)
  · intro u hu
    have l := b.w_arc n (b.swing h hu)
    exact l
  · intro u hu z hz
    have l := b.arc_field (b.swing h hu) hz
    exact l

/-! ## Extend to the strip -/

def state (y : b.Base) := if b.anchor ≤ y.2 then b.part y else 0

def line (x : b.X) (z : K) := b.state (x, z)

lemma fringe_part (k : b.Bounded n) : Fringe b.tail (b.price n) b.part :=
  ⟨b.lift_part k, b.price_part k, b.arc_part k⟩

section
omit [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory]

omit [SolveTheory] in
lemma state_eq {y} (h : y ∈ b.tail.s) : b.state y = b.part y := ite_eq_left h.2

lemma quiet {x} {s : Set K} (h : ∀ t ∈ s, b.T x t = 0) :
    SolvesZ (b.field x) (fun _ => 0) s := by
  have e (t) (ht : t ∈ s) : b.field x t 0 = 0 := (b.d x).field_zero _ (h t ht)
  apply SolvesZ.of_hasDifZ (.const 0)
    ((LiftsOn.const 0).congr (fun t ht => (e t ht).symm))
  intro t ht
  rw [e t ht.mem]
  exact HasDifZ.const _
end

variable (k : b.Bounded n)
include k

lemma silent {x} (hx : x ∈ b.I.s) {z} (hz : z ∈ Icc 0 b.Z) (h : ∀ t ∈ Icc b.anchor z, b.T x t = 0) :
    b.line x z = 0 := by
  unfold line state
  split
  next p =>
    have m := (b.whistle k hx).shorter (t := z) ⟨p, hz.2⟩
    exact m.endpt_eq (b.quiet h) rfl m.right
  next => rfl

lemma early {x} (hx : x ∈ b.I.s) {z} (hz : z ∈ Icc 0 b.Z) (he : z ≤ mon b.r) :
    b.line x z = 0 :=
  b.silent k hx hz (fun _ ht => (b.need hx).early _
    ⟨b.positive.le.trans ht.1, ht.2.trans hz.2⟩ (ht.2.trans he))

lemma has {x} (hx : x ∈ b.I.s) {z} (hz : z ∈ Ioo 0 b.Z) :
    HasDifZ (b.line x) z 1 (b.field x z (b.line x z)) := by
  have near {a c : K} (l : a < z) (r : z < c) : NearZ z (Icc a c) := by
    have hp := lt_min (sub_pos.mpr l) (sub_pos.mpr r)
    obtain ⟨p, h⟩ := exists_low hp.ne'
    refine ⟨p, fun y hy => ?_⟩
    have e := (mem_disc.mp hy).abs_lt h
    rw [abs_of_pos hp, lt_min_iff, abs_lt, abs_lt] at e
    exact ⟨by linarith [e.1.1], by linarith [e.2.2]⟩
  rcases lt_or_ge b.anchor z with h | h
  · have s : SolvesZ (b.field x) (b.line x) (Icc b.anchor b.Z) :=
      (b.whistle k hx).solves.congr (fun _ ht => (b.state_eq (b.up hx ht)).symm)
    exact s.hasDifZ (near h hz.2)
  · have e : Icc (0 : K) (mon b.r) ⊆ Icc 0 b.Z := Icc_subset_Icc_right b.room.le
    have s : SolvesZ (b.field x) (b.line x) (Icc 0 (mon b.r)) :=
      (b.quiet (s := Icc 0 (mon b.r)) (fun _ ht => (b.need hx).early _ (e ht) ht.2)).congr
        (fun _ ht => (b.early k hx (e ht) ht.2).symm)
    exact s.hasDifZ (near hz.1 (h.trans_lt b.anchor_lt))

section
omit k [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [SolveTheory]

lemma split {g} (h : b.pad.Path g) :
    b.tail.Path g ∨ ∀ t ∈ delta, (g t).2 ≤ mon b.r := by
  by_cases e : ∀ t ∈ delta, b.anchor ≤ (g t).2
  · exact Or.inl ⟨h.plot, fun _ ht => ⟨h.maps ht, e _ ht⟩⟩
  push Not at e
  obtain ⟨u, hu, eu⟩ := e
  refine Or.inr (fun t ht => ?_)
  have p (v) (hv : v ∈ delta) : High b.r ((g v).2 - (g 0).2) := h.plot.2.2 hv
  have a := ((p _ ht).sub (p _ hu)).abs_lt b.low
  rw [abs_of_pos b.positive, abs_lt] at a
  unfold anchor at a eu
  linarith [a.2]

lemma extend {Y R : Type} [Prices Y] [Arcs Y] [Reps Y R] {q : ℝ}
    {f : b.Base → Y} (h : Fringe b.tail q f)
    (c : Y) (e : ∀ y ∈ b.pad.s, y.2 ≤ mon b.r → f y = c) : Fringe b.pad q f := by
  let u (y : b.Base) := (y.1, max b.anchor y.2)
  have m : MapsTo u b.pad.s b.tail.s := fun _ hy =>
    b.up hy.1 ⟨le_max_left .., max_le (b.anchor_lt.trans b.room).le hy.2.2⟩
  have eq : EqOn (fun y => f (u y)) f b.pad.s := by
    intro y hy
    rcases le_total b.anchor y.2 with p | p
    · simp only [u, max_eq_right p, Prod.mk.eta]
    · have t := b.anchor_lt.le
      exact (e _ (m hy).1 (max_le t (p.trans t))).trans (e _ hy (p.trans t)).symm
  constructor
  · exact (h.lift.comp (LiftsOn.id.fst.pair ((LiftsOn.const _).max LiftsOn.id.snd)) m).congr eq
  · intro y hy
    rw [← eq hy]
    exact h.price (m hy)
  · intro g hg
    rcases b.split hg with p | p
    · exact h.arc p
    · exact (Arc.const c).congr (fun t ht => (e _ (hg.maps ht) (p t ht)).symm)
end

lemma fringe_state : Fringe b.pad (b.price n) b.state :=
  b.extend ((b.fringe_part k).congr (fun _ h => (b.state_eq h).symm))
    0 (fun _ h => b.early k h.1 h.2)

def widths (x : b.X) := Desk.f₀ (b.line x)
def slopes (x : b.X) := (b.d x).f₁ (b.T x) (b.line x)

lemma fringe_slopes : Fringe b.pad (-b.r + b.price n) (Function.uncurry b.slopes) := by
  apply b.extend _ 0
  · intro y h e
    exact ((b.d y.1).widths_zero (b.T y.1) ((b.need h.1).early _ h.2 e)
      (b.early k h.1 h.2 e)).2
  · apply Fringe.pi
    intro i
    have p : b.price n ≤ b.p - 4 * b.r := by
      have a := b.calls.width.1
      unfold price
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (bill V N n)) a.le]
    have l := fringe_feed (P := b.tail) (L := fun y => (b.d y.1).knob y.2 i)
      (fun j => ((knob_bright V N i j).fringe b).cut)
      ((b.fringe_ask.mono p).pair (b.fringe_state k).cut)
    exact b.length.mul l

lemma fringe_widths : Fringe b.pad (-b.r + b.price n) (Function.uncurry b.widths) := by
  apply Fringe.pi
  intro i
  exact ((b.fringe_state k).apply (i, 0)).mono (by linarith [b.calls.width.1])

lemma path {x} (hx : x ∈ b.I.s) :
    (b.d x).Path (b.T x) b.Z (mon b.r) (b.line x) where
  early _ hz := b.early k hx hz
  silent f _ hz := b.silent k hx hz (fun _ h =>
    f _ ⟨b.positive.le.trans h.1, h.2.trans hz.2⟩)
  lift := (b.fringe_state k).lift.comp ((LiftsOn.const x).pair .id)
    (fun _ h => ⟨hx, h⟩)
  lift₁ := (b.fringe_slopes k).lift.comp ((LiftsOn.const x).pair .id)
    (fun _ h => ⟨hx, h⟩)
  has _ := b.has k hx

attribute [local instance] makeKernelData

lemma fill {x} (hx : x ∈ b.I.s) :
    Fill b.Z (mon b.r) (b.d x).t (b.d x).sl (b.T x) (b.widths x) (b.slopes x) :=
  Desk.path_fill (b.need hx) (b.path k hx) (mon_pos _).le

end Bank
end Score.Ruler

open Score.Ruler
attribute [local instance] makeKernelData

theorem makeSolver [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [SolveTheory] :
    @Solver makeKernelData where
  solve := by
    intro V _ N
    obtain ⟨n, h⟩ := step_uniform V N
    refine ⟨6 + bill V N n, by positivity, ?_⟩
    intro _ X R _ I r p Z t sl T c
    let b : Bank V N :=
      { X := X, R := R, I := I, r := r, p := p, Z := Z, d := fun x => ⟨t x, sl x⟩, T := T, calls := c }
    have k : b.Bounded n := h b
    have e : p - (6 + (bill V N n : ℝ)) * r = -b.r + b.price n := by
      change _ = -r + (p - 5 * r + -(bill V N n * r))
      ring
    rw [e]
    exact ⟨b.widths, b.slopes, b.fringe_widths k, b.fringe_slopes k, fun _ hx => b.fill k hx⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Cubic.Plane.makeSolver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane
