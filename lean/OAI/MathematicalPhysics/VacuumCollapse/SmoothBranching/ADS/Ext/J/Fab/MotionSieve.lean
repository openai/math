module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJFabShop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Motion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice

/-!
# Quadratic motions and sieving

Two parts:

* Constraint restoration and tangential plank avoidance (`Fab.Motion`,
  `Panel.Good.force`).
* Application: sieve for quadratic resonances (`Fab.Gap`,
  `Library.Valid.ledger`).

# I. Restoring constraints

For the simultaneous choices (ADS, `jfabric`) we perturb carrier charges, or
equivalently triples of coefficients of quadratic polynomials
`q X² - 2 b X + b²/q`. Some constraints are linear: whole triples add to
prescribed totals on demand words. Others go with particular carriers (the
cone condition) or pairs of carriers (bond discrepancy). In both cases
the constraint is on a *critical value*, so linearizes to evaluation.

**Main result:** `Panel.Good.force`. Move the chart to arrange many gaps:
whenever a tangent can make the linear part of an affine test respond
well, that test actually clears the indicated bar at the new chart (and
nearby). At the same time we must maintain a ledger and lift our move.

`Ready` is the input hardware condition; among other things it ensures
bond difference pitches separated from the leg pitches. `Staged` adds
conditions for the ledger.

* Linearized solver (`Plan.restore`). It projects onto the tangent space (or
  solves inhomogeneously): enforce slot constraints (evaluations), then use
  the rig in two rounds to eliminate the demand debt.
* Its regularity: every output coordinate depends on only finitely many inputs.
  It has price bounds; moreover it respects liftability.
* Elimination can be anchored: without bond constraints, we can arrange to
  preserve prescribed polynomial values at an anchor pitch.
* Hence test tangents `Ready.signal`. With bond constraints, `Ready.pin`:
  one-wave perturbation pinning another wave still. These are for triggering
  responses only; no liftability required.
* `Ready.correct`: for actual moves, restore nonlinear constraints to second
  order and beyond by feeding back a quadratic term in the slot constraints
  (fixed point).
* Simultaneous move. Precompose each linear response with the projection.
  Its range is then the range on tangent vectors. Thanks to finitarity we
  can apply the plank lemma in the form `dodge`: a tangent with a large
  response serves as the witness. Thus all such tests can be forced away
  from zero simultaneously—first to first order, then at an actual chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped DPrice ZoomCalc.ZRead KArith

section
namespace Motion

open ZoomCalc
variable [Zoom]

/-! ## Row calculus -/

variable {J X : Type} [AddCommGroup X] [Module K X]

section
variable {I Y Z : Type} [AddCommGroup Y] [AddCommGroup Z] [Module K Y] [Module K Z]

/-- One row of a linear, row-finite operator. -/
structure Row (f : (J → X) → Y) : Prop where
  linear : IsLinearMap K f
  fin : Finitary f

namespace Row

theorem comp {f : (I → Y) → Z} {g : (J → X) → I → Y}
    (h : Row f) (k : ∀ i, Row (fun x => g x i)) : Row (fun x => f (g x)) :=
  ⟨⟨fun _ _ => (congrArg f (funext fun i => (k i).linear.map_add ..)).trans
      (h.linear.map_add ..),
    fun _ _ => (congrArg f (funext fun i => (k i).linear.map_smul ..)).trans
      (h.linear.map_smul ..)⟩, h.fin.comp (fun i => (k i).fin)⟩

theorem eval (i : J) : Row (fun x : J → X => x i) :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, .eval i⟩

variable {f g : (J → X) → Y}

theorem zero : Row (fun _ : J → X => (0 : Y)) :=
  ⟨⟨fun _ _ => (zero_add _).symm, fun _ _ => (smul_zero _).symm⟩, .const _⟩

theorem map (h : Row f) (F : Y →ₗ[K] Z) : Row (fun x => F (f x)) :=
  ⟨(F.comp h.linear.mk').isLinear, h.fin.map F⟩

theorem add (h : Row f) (k : Row g) : Row (fun x => f x + g x) :=
  ⟨(h.linear.mk' + k.linear.mk').isLinear, h.fin.add k.fin⟩

theorem sub (h : Row f) (k : Row g) : Row (fun x => f x - g x) :=
  ⟨(h.linear.mk' - k.linear.mk').isLinear, (h.fin.prod k.fin).map (fun p => p.1 - p.2)⟩

theorem pair {g : (J → X) → Z} (h : Row f) (k : Row g) :
    Row (fun x => (f x, g x)) :=
  ⟨(h.linear.mk'.prod k.linear.mk').isLinear, h.fin.prod k.fin⟩

theorem fst {u : (J → X) → Y × Z} (h : Row u) : Row (fun x => (u x).1) :=
  h.map (.fst ..)

theorem snd {u : (J → X) → Y × Z} (h : Row u) : Row (fun x => (u x).2) :=
  h.map (.snd ..)

variable {u : (J → X) → K}

theorem smul (h : Row u) (y : Y) : Row (fun x => u x • y) :=
  h.map (LinearMap.toSpanSingleton K Y y)

theorem mul (h : Row u) (c : K) : Row (fun x => c * u x) :=
  h.map (c • LinearMap.id)

theorem div (h : Row u) (c : K) : Row (fun x => u x / c) := by
  simp only [div_eq_mul_inv]
  exact h.smul _

theorem dot (w : Word J) : Row (fun x : J → X => w.dot x) :=
  ⟨⟨w.dot_add, fun c x =>
      (w.map_dot ⟨⟨fun z => c • z, smul_zero c⟩, smul_add c⟩ x).symm⟩,
    w.support, fun _ _ => w.dot_congr⟩

theorem scale [Prices X] [Prices Y] [PriceSMul K X] [PriceSMul K Y]
    {p q : ℝ} {x : J → X} (h : Row f)
    (b : ∀ x, (∀ j, Price 0 (x j)) → Price (-q) (f x))
    (hx : ∀ j, Price p (x j)) : Price (p-q) (f x) := by
  have r := b (mon (-p) • x) fun j =>
    neg_add_cancel p ▸ (Price.mon (-p)).smul (hx j)
  rw [h.linear.map_smul, mon_neg] at r
  have hp := (Price.mon p).smul r
  rwa [smul_inv_smul₀ (mon_pos p).ne', ←sub_eq_add_neg] at hp

end Row

theorem price_dot [Prices X] [PriceGroup X] [PriceSMul K X]
    {p : ℝ} {x : J → X} (w : Word J) (hx : ∀ j, Price p (x j)) :
    Price p (w.dot x) := by
  rw [Word.dot_def]
  apply Price.sum
  intro j _
  simpa only [zero_add, Int.cast_smul_eq_zsmul] using (Price.intCast (w j) : Price 0 (w j : K)).smul (hx j)

end

/-! ## Quadratics -/

/-- Coefficients `((b, q), v)` of `q X² - 2 b X + v`. -/
abbrev Tri := Coord × K

def val (z : K) : Tri →ₗ[K] K where
  toFun p := p.2 - 2*z*p.1.b + z^2*p.1.q
  map_add' x y := by
    simp only [Coord.b, Coord.q, Prod.snd_add, Prod.fst_add]
    karith
  map_smul' c x := by
    change c*x.2 - 2*z*(c*x.1.b) + z^2*(c*x.1.q) = c*(_ - _ + _)
    karith

theorem val_eq (z : K) (p : Tri) :
    val z p = p.2 - 2*z*p.1.b + z^2*p.1.q := rfl

theorem val_dot (w : Word J) (p : J → Tri) (z : K) :
    val z (w.dot p) = w.dot (fun i => val z (p i)) :=
  w.map_dot (val z).toAddMonoidHom _

theorem lifts_val : Lifts (fun p : K × Tri => val p.1 p.2) := by
  simp only [val_eq]
  zread

def root (a : K) : Tri := ((-1/2, 0), -a)
def two (a b : K) : Tri := (((a+b)/2, 1), a*b)

theorem val_root (a x : K) : val x (root a) = x-a := by
  simp only [root, val_eq, Coord.q, Coord.b]
  karith

theorem val_two (a b x : K) : val x (two a b) = (x-a)*(x-b) := by
  simp only [two, val_eq, Coord.q, Coord.b]
  karith

/-! ## Constraints -/

variable {m : Shop} {x : m.Chart} {t : Bool}
abbrev Rack (m : Shop) := m.Wave → Tri
abbrev RHS (m : Shop) := m.Wave → K × K

def daughter (x : m.Chart) (i : m.Wave) : K :=
  (x i - x (m.bond i)).pitch

/-- Linearized carrier and bond constraints. `t` true for strict (bond
constraints active). The second component of `e` applies only to second
ends of bonds, oriented second minus first. -/
structure Slots (x : m.Chart) (t : Bool) (d : Rack m) (e : RHS m) : Prop where
  single (i) : val (x i).pitch (d i) = (e i).1
  bond (i) : t = true → m.first i = false →
    val (daughter x i) (d i - d (m.bond i)) = (e i).2

structure Tangent (x : m.Chart) (t : Bool) (d : Rack m) : Prop extends Slots x t d 0 where
  zero : m.rig.readout d = 0

theorem Slots.minus {d f : Rack m} {e : RHS m} (h : Slots x t d e) (k : Slots x t f 0) :
    Slots x t (d-f) e := by
  constructor
  · intro i
    rw [Pi.sub_apply, map_sub, h.single, k.single]
    exact sub_zero _
  · intro i ht hi
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, map_sub, h.bond i ht hi, k.bond i ht hi]
    exact sub_zero _

variable [Request] [Design] [Forecast] {s : Stage}

structure Ready (s : Stage) (x : m.Chart) : Prop extends m.Usable s, m.Bench s x where
  fastened : m.Fastened s x
  κ : Low 0 s.κ
  c : Price 0 s.c

/-- Anchor can be anywhere up to this cost. -/
abbrev rangeCost (s : Stage) := s.ny (s.v 230.44)

/-- Loss allowance to restore. -/
abbrev fee (s : Stage) := s.ny (s.v 230.452)

namespace Ready

variable (h : Ready s x)
include h

private theorem low_first (i) (hi : m.first i = true) :
    Low 0 ((x i).offset (x (m.bond i))) := by
  have a := h.fastened i hi
  have b : Price (s.fy s.e) (m.setpoint s i) := by
    unfold Shop.setpoint Params.pole
    split <;> dprice s.weight_pos []
  unfold Shop.poleGap at a
  have p : Low 0 (s.c * (x i).offset (x (m.bond i))) := by
    dprice s.weight_pos [a, b, h.κ]
  zprice [p, h.c]

theorem low_pair (i) : Low ((0 + 3*s.pitchR)/2)
    ((x (m.bond i)).pitch - (x i).pitch) := by
  by_cases hi : m.first i = true
  · exact (h.pair i).low_pitch (h.low_first i hi)
  have lo := (h.pair _).low_pitch (h.low_first (m.bond i) (by simp [h.second, hi]))
  rw [h.inv] at lo
  dprice s.weight_pos [lo]

theorem daughter_bond (i) : daughter x (m.bond i) = daughter x i := by
  unfold daughter
  rw [h.inv, ← neg_sub, Coord.pitch_neg]

theorem daughter_sub (i) :
    daughter x i - (x i).pitch =
     -((x (m.bond i)).pitch - (x i).pitch) * (x (m.bond i)).q /
      ((x i).q - (x (m.bond i)).q) := by
  have a := h.pair i
  have t := Coord.pitch_mul a.symm.diff.ne
  change daughter x i * (_ - _) = _ - _ at t
  rw [eq_div_iff a.symm.low.ne_zero]
  karith [t, Coord.pitch_mul a.fst.ne, Coord.pitch_mul a.snd.ne]

theorem low (i) : Low (4*s.pitchR) (daughter x i - (x i).pitch) := by
  have a := h.pair i
  rw [h.daughter_sub]
  dprice s.weight_pos [h.low_pair i, a.fst.price, a.snd.price, a.snd.low, a.low]

theorem price (i) : Price (-2*s.pitchR) (daughter x i) :=
  (h.pair i).symm.diff.pitch_price

theorem lifts_pitch : Lifts (fun i => (x i).pitch) :=
  Coord.lifts_pitch.comp h.lifts fun _ _ => (h.leg _).ne

theorem lifts_daughter : Lifts (daughter x) := by
  unfold daughter
  zread [Coord.lifts_pitch, h.lifts, h.bond_lifts]
  exact fun _ _ => (h.pair _).symm.diff.ne

end Ready

namespace Restore

variable {d : Rack m} {e : RHS m}

/-! ## Polishing: enforce slot constraints

`glaze` enforces the singleton constraints by changing constant coefficients.
`sand` then enforces the bond constraints if active: add a multiple of
`X - pitch` to the second leg polynomial. -/

def glaze (x : m.Chart) (d : Rack m) (e : RHS m) : Rack m :=
  fun i => ((d i).1, (d i).2 + ((e i).1 - val (x i).pitch (d i)))

def sand (x : m.Chart) (t : Bool) (d : Rack m) (e : RHS m) : Rack m :=
  fun i => if t = true ∧ m.first i = false then
    d i + (((e i).2 - val (daughter x i) (d i - d (m.bond i))) /
      (daughter x i - (x i).pitch)) • root (x i).pitch
    else d i

def polish (x : m.Chart) (t : Bool) (d : Rack m) (e : RHS m) : Rack m :=
  sand x t (glaze x d e) e

omit [Request] [Design] [Forecast] in
theorem sand_single (i) :
    val (x i).pitch (sand x t d e i) = val (x i).pitch (d i) := by
  simp only [sand]
  split
  · rw [map_add, map_smul, val_root, sub_self, smul_zero, add_zero]
  · rfl

theorem sand_slots (h : Ready s x) (g : ∀ i, val (x i).pitch (d i) = (e i).1) :
    Slots x t (sand x t d e) e := by
  refine ⟨fun i => (sand_single i).trans (g i), ?_⟩
  intro i ht hi
  simp only [sand, ite_eq_left (And.intro ht hi)]
  rw [ite_eq_right (by simp [h.second, hi]), add_sub_right_comm, map_add, map_smul, val_root,
    smul_eq_mul, div_mul_cancel₀ _ (h.low i).ne_zero]
  exact add_sub_cancel _ _

theorem polish_slots (h : Ready s x) : Slots x t (polish x t d e) e := by
  apply sand_slots h
  intro i
  simp only [val_eq, glaze]
  karith

omit [Request] [Design] [Forecast] in
theorem polish_eq (g : Slots x t d e) : polish x t d e = d := by
  have a : glaze x d e = d := funext fun i => by
    simp only [glaze, g.single, sub_self, add_zero, Prod.mk.eta]
  funext i
  rw [polish, a, sand]
  split
  · rename_i h
    rw [g.bond i h.1 h.2, sub_self, zero_div, zero_smul, add_zero]
  · rfl

section
omit [Request] [Design] [Forecast]
variable {D : (J → X) → Rack m} {E : (J → X) → RHS m}

theorem sand_empty {i} (hi : d i = 0) (hj : d (m.bond i) = 0) :
    sand x t d 0 i = 0 := by
  simp [sand, hi, hj]

theorem row_sand (hd : ∀ i, Row (fun p => D p i)) (he : ∀ i, Row (fun p => E p i)) (i) :
    Row (fun p => sand x t (D p) (E p) i) := by
  by_cases h : t = true ∧ m.first i = false
  · simp only [sand, ite_eq_left h]
    exact (hd i).add ((((he i).snd.sub (((hd i).sub (hd _)).map _)).div _).smul _)
  · simp only [sand, ite_eq_right h]
    exact hd i

theorem row_polish (hd : ∀ i, Row (fun p => D p i)) (he : ∀ i, Row (fun p => E p i)) (i) :
    Row (fun p => polish x t (D p) (E p) i) := by
  unfold polish
  refine row_sand ?_ he i
  exact fun j => (hd j).fst.pair ((hd j).snd.add ((he j).fst.sub ((hd j).map _)))

end

variable {A B : Type} [Reps A B]

section
variable {D : A → Rack m} {E : A → RHS m}

theorem lifts_sand (h : Ready s x)
    (hd : Lifts (fun p : A × _ => D p.1 p.2)) (he : Lifts (fun p : A × _ => E p.1 p.2)) :
    Lifts (fun p : A × _ => sand x t (D p.1) (E p.1) p.2) := by
  unfold sand root
  refine LiftsOn.if_then_else (.and (.const _) (.eq
    (h.first_lifts.comp (.snd .id) (Set.mapsTo_univ ..)) (.const _))) ?_ hd
  zread [hd, he, lifts_val, h.lifts_pitch, h.lifts_daughter, h.bond_lifts]
  exact fun _ _ => (h.low _).ne_zero

theorem lifts_polish (h : Ready s x)
    (hd : Lifts (fun p : A × _ => D p.1 p.2)) (he : Lifts (fun p : A × _ => E p.1 p.2)) :
    Lifts (fun p : A × _ => polish x t (D p.1) (E p.1) p.2) := by
  unfold polish
  refine lifts_sand (D := fun p => glaze x (D p) (E p)) (E := E) h ?_ he
  unfold glaze
  zread [hd, hd.fst.fst, hd.fst.snd, he, lifts_val, h.lifts_pitch]

end

theorem price_sand (h : Ready s x)
    (hd : ∀ i, Price (-4*rangeCost s) (d i)) (he : ∀ i, Price 0 (e i)) (i) :
    Price (-(5*rangeCost s)) (sand x t d e i) := by
  unfold sand
  split
  · rw [val_eq]
    unfold root
    dprice s.weight_pos [hd i, hd (m.bond i), he i, h.low i, h.price i, (h.leg i).pitch_price]
  · dprice s.weight_pos [hd i]

theorem price_polish (h : Ready s x)
    (hd : ∀ i, Price 0 (d i)) (he : ∀ i, Price 0 (e i)) (i) :
    Price (-(5*rangeCost s)) (polish x t d e i) := by
  refine price_sand h (fun j => ?_) he i
  simp only [glaze, val_eq]
  dprice s.weight_pos [hd j, he j, (h.leg j).pitch_price]

/-! ## Splitting a quadratic -/

/-- Anchored split. To expand around `z`, write `p = p(z) + (X-z) q`. The
first piece should vanish at `a` but match `p` at `b`; take
`(X-a)/(b-a) * (p(z) + (X-z) q(b))`. This ensures that vanishing at
`z` carries through, even in coincidence cases. -/
def splitAt (a b z : K) (p : Tri) : Tri :=
  (val z p / (b-a)) • root a +
    (((b+z)*p.1.q - 2*p.1.b)/(b-a)) • two a z

section
omit [Request] [Design] [Forecast]
variable (a b z : K) (p : Tri)

theorem left : val a (splitAt a b z p) = 0 := by
  simp [splitAt, val_root, val_two]

theorem right (h : b-a ≠ 0) : val b (p - splitAt a b z p) = 0 := by
  rw [map_sub, splitAt, map_add, map_smul, map_smul, val_root, val_two,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ h, div_mul_cancel₀ _ h, val_eq, val_eq]
  karith

theorem anchor (hp : val z p = 0) : val z (splitAt a b z p) = 0 := by
  simp [splitAt, hp, val_two]

theorem split_zero : splitAt a b z 0 = 0 := by
  simp [splitAt, Coord.q, Coord.b]

theorem row_split {P : (J → X) → Tri} (h : Row P) :
    Row (fun r => splitAt a b z (P r)) :=
  (((h.map _).div _).smul _).add
    ((((h.fst.snd.mul _).sub (h.fst.fst.mul _)).div _).smul _)

theorem lifts_split {u v : A → K} {w : A → Tri} (hu : Lifts u) (hv : Lifts v)
    (hw : Lifts w) (hn : ∀ i, v i - u i ≠ 0) :
    Lifts (fun i => splitAt (u i) (v i) z (w i)) := by
  unfold splitAt root two Coord.q Coord.b
  zread [hu, hv, hw, hw.fst.fst, hw.fst.snd, lifts_val]
  all_goals first | exact two_ne_zero | exact fun _ _ => hn _

end

theorem price_split {a b z : K} {p : Tri}
    (ha : Price (-2*s.pitchR) a) (hb : Price (-2*s.pitchR) b) (h : Low 0 (b-a))
    (hz : Price (-rangeCost s) z) (hp : Price 0 p) :
    Price (-4*rangeCost s) (splitAt a b z p) := by
  simp only [splitAt, root, two, val_eq]
  dprice s.weight_pos [ha, hb, h, hz, hp]

end Restore

/-! ## Paying the debt

One round of restoration. For each bay of this round, we want to pay
the demand debt (a whole quadratic). Split it over two tuner legs;
the tuner pitches are separated, so we can arrange that at each the
payment polynomial vanishes at the pitch. Make corresponding payments
on their mates as needed for active bond constraints.

By settlement (triangular rig), this has the desired effect: settling
early bays (possibly changing the late debts), or settling late ones
(without affecting early debts). -/

open Restore

/-- Restoration parameters: two knobs (use the corresponding tuners in
every bay) and the anchor for splitting. -/
structure Plan (s : Stage) (x : m.Chart) where
  ready : Ready s x
  a : m.rig.Knob
  b : m.rig.Knob
  ne : b ≠ a
  z : K
  cost : Price (-rangeCost s) z

namespace Plan

variable (p : Plan s x) (t) (r : Bool) (d : Rack m)

/-- Each debt in a bay of the current round is split over tuners A, B. -/
def part (j : m.rig.Bay) : Tri :=
  splitAt (x (m.rig.tuner j p.a)).pitch (x (m.rig.tuner j p.b)).pitch
    p.z (m.rig.readout d j)

def give (j : m.rig.Bay) (k : m.rig.Knob) : Tri :=
  if m.rig.early j = r then
    (if k = p.a then p.part d j else 0) +
    (if k = p.b then m.rig.readout d j - p.part d j else 0)
  else 0

def send : Rack m := m.rig.paint (p.give r d)

/-- Sand on the private mates; this doesn't affect the readout. -/
def pay : Rack m := sand x t (p.send r d) 0

def settle : Rack m := d - p.pay t r d

theorem on_tuner (j k) : p.send r d (m.rig.tuner j k) = p.give r d j k :=
  p.ready.rig.paint_tuner ..

theorem off {i} (hi : i ∉ Set.range (Function.uncurry m.rig.tuner)) :
    p.send r d i = 0 := m.rig.paint_out _ hi

theorem pitch_gap (j) : Low 0
    ((x (m.rig.tuner j p.b)).pitch - (x (m.rig.tuner j p.a)).pitch) :=
  (p.ready.spaced j _ _ p.ne).low

theorem pay_slots : Slots x t (p.pay t r d) 0 := by
  apply sand_slots p.ready
  intro i
  change _ = 0
  by_cases hi : i ∈ Set.range (Function.uncurry m.rig.tuner)
  · obtain ⟨⟨j, k⟩, hi⟩ := hi
    change m.rig.tuner j k = i at hi
    subst i
    rw [p.on_tuner, give]
    split
    · rw [map_add]
      refine (congrArg₂ (·+·) ?_ ?_).trans (zero_add _)
      · split
        · subst k; exact left ..
        · exact map_zero _
      · split
        · subst k; exact right _ _ _ _ (p.pitch_gap _).ne_zero
        · exact map_zero _
    · exact map_zero _
  · rw [p.off _ _ hi, map_zero]

variable {t d}

theorem settle_slots {e} (h : Slots x t d e) : Slots x t (p.settle t r d) e :=
  h.minus (p.pay_slots ..)

variable (t d)

theorem readout_pay : m.rig.readout (p.pay t r d) = m.rig.readout (p.send r d) := by
  funext j
  apply Word.dot_congr
  intro i hi
  by_cases hm : m.first i = false
  · have hz : p.send r d i = 0 := by
      apply p.off
      rintro ⟨⟨_, _⟩, rfl⟩
      exact Bool.false_ne_true (hm.symm.trans (p.ready.tuner_first _ _))
    refine (sand_empty hz (p.off _ _ ?_)).trans hz.symm
    rintro ⟨⟨k, l⟩, hk⟩
    change m.rig.tuner k l = _ at hk
    have e := p.ready.idle j k l
    rw [hk, p.ready.inv] at e
    exact Finsupp.mem_support_iff.mp hi e
  · simp [pay, sand, hm]

theorem total (j) : ∑ k, p.give r d j k =
    if m.rig.early j = r then m.rig.readout d j else 0 := by
  by_cases h : m.rig.early j = r <;> simp [give, h, Finset.sum_add_distrib]

theorem readout_settle (j) (hj : m.rig.early j = true ∨ r = false) :
    m.rig.readout (p.settle t r d) j =
      if m.rig.early j = r then 0 else m.rig.readout d j := by
  rw [settle, Rig.readout_sub, p.readout_pay, Pi.sub_apply, send,
    p.ready.rig.settlement_paint _ _ _ hj, p.total]
  · split <;> simp
  · intro i hi k
    rw [give, ite_eq_right hi]

variable {d}

theorem settle_eq (h : m.rig.readout d = 0) : p.settle t r d = d := by
  have o (i) : p.send r d i = 0 := by
    by_cases hi : i ∈ Set.range (Function.uncurry m.rig.tuner)
    · obtain ⟨⟨j, k⟩, rfl⟩ := hi
      change p.send _ _ (m.rig.tuner _ _) = _
      simp [p.on_tuner, give, part, h, split_zero]
    · exact p.off _ _ hi
  have : p.pay t r d = 0 := funext fun _ => sand_empty (o _) (o _)
  rw [settle, this, sub_zero]

/-! ### Regularity -/

theorem row_settle (i) : Row (fun d => p.settle t r d i) := by
  apply Row.sub (.eval _)
  unfold pay
  apply row_sand _ (fun _ => Row.zero)
  intro u
  by_cases hi : u ∈ Set.range (Function.uncurry m.rig.tuner)
  · obtain ⟨⟨j, k⟩, rfl⟩ := hi
    have debt : Row (fun d : Rack m => m.rig.readout d j) := .dot _
    have pc : Row (fun d => p.part d j) := row_split _ _ _ debt
    simp only [Function.uncurry_apply_pair, p.on_tuner, give]
    split_ifs
    · exact pc.add (debt.sub pc)
    · exact pc.add .zero
    · exact Row.zero.add (debt.sub pc)
    · exact Row.zero.add .zero
    · exact Row.zero
  · simp only [p.off _ _ hi]
    exact Row.zero

theorem price_send (hd : ∀ i, Price 0 (d i)) (i) :
    Price (-4*rangeCost s) (p.send r d i) := by
  by_cases hi : i ∈ Set.range (Function.uncurry m.rig.tuner)
  · obtain ⟨⟨j, k⟩, rfl⟩ := hi
    have debt : Price 0 (m.rig.readout d j) := price_dot _ hd
    have pc : Price (-4*rangeCost s) (p.part d j) :=
      price_split (p.ready.leg _).pitch_price (p.ready.leg _).pitch_price
        (p.pitch_gap _) p.cost debt
    rw [Function.uncurry_apply_pair, p.on_tuner, give]
    split
    · apply Price.add
      · split
        · exact pc
        · exact Price.zero
      · split
        · dprice s.weight_pos [pc, debt]
        · exact Price.zero
    · exact Price.zero
  · rw [p.off _ _ hi]
    exact Price.zero

theorem price_settle {q : ℝ} (hd : ∀ i, Price q (d i)) (i) :
    Price (q - 5 * rangeCost s) (p.settle t r d i) := by
  refine (p.row_settle t _ _).scale ?_ hd
  intro f hf
  exact ((hf i).mono (by eprice [s.weight_pos])).sub
    (price_sand p.ready (p.price_send _ hf) (fun _ => Price.zero) _)

variable {A B : Type} [Reps A B] {D : A → Rack m}

theorem lifts_give {j : A → m.rig.Bay} {k : A → m.rig.Knob}
    (hd : Lifts (fun u : A × _ => D u.1 u.2)) (hj : Lifts j) (hk : Lifts k) :
    Lifts (fun u => p.give r (D u) (j u) (k u)) := by
  have lb : Lifts (fun u => m.rig.readout (D u) (j u)) :=
    (p.ready.rig.demand_lifts.comp hj (Set.mapsTo_univ ..)).word_dot (f := D)
      (hd.mono (Set.subset_univ _))
  have la n : Lifts (fun u => (x (m.rig.tuner (j u) n)).pitch) :=
    p.ready.lifts_pitch.comp (p.ready.rig.tuner_lifts.comp (hj.pair (.const n))
      (Set.mapsTo_univ ..)) (Set.mapsTo_univ ..)
  have pc : Lifts (fun u => p.part (D u) (j u)) :=
    lifts_split _ (la _) (la _) lb (fun _ => (p.pitch_gap _).ne_zero)
  unfold give
  exact ((p.ready.rig.early_lifts.comp hj (Set.mapsTo_univ ..)).eq (.const _)).if_then_else
    (((hk.eq (.const _)).if_then_else pc (.const _)).add
      ((hk.eq (.const _)).if_then_else (lb.sub pc) (.const _))) (.const _)

theorem lifts_send (hd : Lifts (fun u : A × _ => D u.1 u.2)) :
    Lifts (fun u : A × _ => p.send r (D u.1) u.2) := by
  unfold send Rig.paint
  refine LiftsOn.extension (g := fun u : A × m.Wave => Function.uncurry (p.give r (D u.1)))
    (h := fun _ => 0) (x := Prod.snd) p.ready.rig.tuner_lifts p.ready.rig.injective
    ?_ (.const _) (.snd .id)
  let C := (A × m.Wave) × (m.rig.Bay × m.rig.Knob)
  exact (p.lifts_give (D := fun u : C => D u.1.1) (j := fun u => u.2.1) (k := fun u => u.2.2) r
    (hd.comp (.pair (.fst (.fst (.fst .id))) (.snd .id)) (Set.mapsTo_univ ..))
    (.fst (.snd .id)) (.snd (.snd .id))).mono (Set.subset_univ _)

theorem lifts_settle (hd : Lifts (fun u : A × _ => D u.1 u.2)) :
    Lifts (fun u : A × _ => p.settle t r (D u.1) u.2) :=
  hd.sub (lifts_sand (t := t) (D := fun a => p.send r (D a)) (E := 0)
    p.ready (p.lifts_send _ hd) (.const _))

/-! ## Restoration -/

/-- Restore demand constraints and linearized slot constraints.
A projection for the homogeneous system plus a solution operator for
inhomogeneous slots. -/
def restore (d : Rack m) (e : RHS m) : Rack m :=
  p.settle t false (p.settle t true (polish x t d e))

theorem slots (d e) : Slots x t (p.restore t d e) e :=
  p.settle_slots _ (p.settle_slots _ (polish_slots p.ready))

theorem balance (d e) : m.rig.readout (p.restore t d e) = 0 := by
  funext j
  rw [restore, p.readout_settle _ _ _ _ (.inr rfl)]
  cases hj : m.rig.early j
  · rfl
  · rw [p.readout_settle _ _ _ _ (.inl hj), hj]
    rfl

theorem tangent (d) : Tangent x t (p.restore t d 0) :=
  ⟨p.slots .., p.balance ..⟩

theorem projection {t} (h : Tangent x t d) : p.restore t d 0 = d := by
  rw [restore, polish_eq h.toSlots, p.settle_eq _ _ h.zero, p.settle_eq _ _ h.zero]

theorem row {D : (J → X) → Rack m} {E : (J → X) → RHS m}
    (hd : ∀ i, Row (fun a => D a i)) (he : ∀ i, Row (fun a => E a i)) (i) :
    Row (fun a => p.restore t (D a) (E a) i) := by
  unfold restore
  exact (p.row_settle t _ _).comp (fun j => (p.row_settle t _ _).comp (row_polish hd he))

theorem lifts {E : A → RHS m}
    (hd : Lifts (fun u : A × _ => D u.1 u.2)) (he : Lifts (fun u : A × _ => E u.1 u.2)) :
    Lifts (fun u : A × _ => p.restore t (D u.1) (E u.1) u.2) :=
  p.lifts_settle t false (D := fun a => p.settle t true (polish x t (D a) (E a)))
    (p.lifts_settle t true (D := fun a => polish x t (D a) (E a))
      (lifts_polish (D := D) (E := E) p.ready hd he))
theorem pair_row (i) :
    Row (fun w : m.Wave → Tri × (K × K) =>
      p.restore t (fun j => Prod.fst (w j)) (fun j => Prod.snd (w j)) i) :=
  p.row t (D := fun w j => Prod.fst (w j)) (E := fun w j => Prod.snd (w j))
    (fun j => (Row.eval j).fst) (fun j => (Row.eval j).snd) i

theorem price {q : ℝ} {e} (hd : ∀ i, Price q (d i)) (he : ∀ i, Price q (e i)) (i) :
    Price (q - fee s) (p.restore t d e i) := by
  refine (p.pair_row t i).scale (x := fun j => (d j, e j)) ?_ fun j => (hd j).pair (he j)
  intro w hw
  exact (p.price_settle t false (p.price_settle t true
    (price_polish p.ready (fun j => (hw j).fst) (fun j => (hw j).snd))) i).mono
    (by eprice [s.weight_pos])

theorem sub (d f e g) :
    p.restore t (d-f) (e-g) = p.restore t d e - p.restore t f g :=
  funext fun i => (p.pair_row t i).linear.map_sub (fun j => (d j, e j)) (fun j => (f j, g j))

/-! ## Anchored and pinned restoration -/

theorem anchor_settle {v : m.Wave → K} (hv : m.rig.readout v = 0)
    (h : ∀ i, val p.z (d i) = v i) (i) :
    val p.z (p.settle false r d i) = v i := by
  have debt j : val p.z (m.rig.readout d j) = 0 := by
    rw [Rig.readout, val_dot, funext h]
    exact congrFun hv j
  rw [settle, Pi.sub_apply, map_sub, h, pay, sand, ite_eq_right (by simp)]
  suffices val p.z (p.send r d i) = 0 by rw [this, sub_zero]
  by_cases hi : i ∈ Set.range (Function.uncurry m.rig.tuner)
  · obtain ⟨⟨j, k⟩, rfl⟩ := hi
    have hp : val p.z (p.part d j) = 0 := anchor _ _ _ _ (debt _)
    rw [Function.uncurry_apply_pair, p.on_tuner, give]
    split_ifs <;> simp [debt, hp]
  · rw [p.off _ _ hi, map_zero]

theorem anchored {v : m.Wave → K} (hv : m.rig.readout v = 0)
    (hd : Slots x false d 0) (h : ∀ i, val p.z (d i) = v i) (i) :
    val p.z (p.restore false d 0 i) = v i := by
  rw [restore, polish_eq hd]
  exact p.anchor_settle _ hv (p.anchor_settle _ hv h) i

def forbidden (i : m.Wave) : m.rig.Knob :=
  m.rig.paint (fun _ k => k) (if m.first i then i else m.bond i)

def Avoids (i : m.Wave) : Prop := forbidden i ≠ p.a ∧ forbidden i ≠ p.b

theorem avoids_bond {i} (h : p.Avoids i) : p.Avoids (m.bond i) := by
  have e : forbidden (m.bond i) = forbidden i := by
    simp only [forbidden, p.ready.second, p.ready.inv i]
    cases m.first i <;> rfl
  rw [Avoids, e]
  exact h

theorem send_off {i} (h : p.Avoids i) : p.send r d i = 0 := by
  by_cases hi : i ∈ Set.range (Function.uncurry m.rig.tuner)
  · obtain ⟨⟨j, k⟩, rfl⟩ := hi
    rw [Avoids, Function.uncurry_apply_pair, forbidden, ite_eq_left (p.ready.tuner_first ..),
      p.ready.rig.paint_tuner] at h
    rw [Function.uncurry_apply_pair, p.on_tuner, give, ite_eq_right h.1, ite_eq_right h.2]
    simp
  · exact p.off _ _ hi

theorem settle_off {i} (h : p.Avoids i) : p.settle t r d i = d i := by
  rw [settle, Pi.sub_apply, pay, sand_empty (p.send_off _ h) (p.send_off _ (p.avoids_bond h)),
    sub_zero]

theorem pinned {t i} (hd : Slots x t d 0) (h : p.Avoids i) : p.restore t d 0 i = d i := by
  rw [restore, polish_eq hd, p.settle_off _ _ h, p.settle_off _ _ h]

end Plan

namespace Ready

variable (h : Ready s x)

def plan {z : K} (hz : Price (-rangeCost s) z) : Plan s x :=
  ⟨h, 0, ⟨1, by have := h.spares; omega⟩, fun e => Nat.one_ne_zero (congrArg Fin.val e), z, hz⟩

include h

theorem avoiding (i j : m.Wave) : ∃ p : Plan s x, p.Avoids i ∧ p.Avoids j := by
  let t : Finset m.rig.Knob := {Plan.forbidden i, Plan.forbidden j}
  have nt : t.card ≤ 2 := by
    exact (Finset.card_insert_le ..).trans (by simp)
  have : 1 < tᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := h.spares
    omega
  obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp this
  simp [t] at ha hb
  exact ⟨⟨h, a, b, ne.symm, 0, .zero⟩, ⟨Ne.symm ha.1, Ne.symm hb.1⟩, Ne.symm ha.2, Ne.symm hb.2⟩

/-! ## Test tangents -/

/-- Without bond constraints we can prescribe individual values at
`z`, respecting the linear demands. We allow any values of price zero
except at near-singular carriers (where we require zero).
No liftability required. -/
theorem signal {z : K} (hz : Price (-rangeCost s) z)
    {v : m.Wave → K} (hv : m.rig.readout v = 0) (hv' : ∀ i, Price 0 (v i))
    (away : ∀ i, v i ≠ 0 → Low (s.ny (s.v 230.47)) (z - (x i).pitch)) :
    ∃ d : Rack m, Tangent x false d ∧
      (∀ i, Price (-(s.ny (s.v 230.475))) (d i)) ∧ ∀ i, val z (d i) = v i := by
  let d i := (v i / (z - (x i).pitch)) • root (x i).pitch
  have hd : Slots x false d 0 := by
    constructor
    · intro i
      dsimp only [d]
      rw [map_smul, val_root, sub_self, smul_zero]
      rfl
    · simp
  have sig (i) : val z (d i) = v i := by
    dsimp only [d]
    rw [map_smul, val_root, smul_eq_mul]
    by_cases hi : v i = 0
    · simp [hi]
    · exact div_mul_cancel₀ _ (away i hi).ne_zero
  have bound i : Price (-2*s.ny (s.v 230.47)) (d i) := by
    dsimp only [d]
    by_cases hi : v i = 0
    · rw [hi, zero_div, zero_smul]; exact Price.zero
    · unfold root
      dprice s.weight_pos [hv' i, away i hi, (h.leg i).pitch_price]
  let p := h.plan hz
  exact ⟨_, p.tangent false d, fun i =>
    (p.price (e := 0) false bound (fun _ => Price.zero) i).mono (by eprice [s.weight_pos]),
    p.anchored hv hd sig⟩

open scoped Classical

theorem bond_ne (i : m.Wave) : m.bond i ≠ i := by
  intro e
  have hn := h.second i
  rw [e] at hn
  cases m.first i <;> simp_all

/-- Pin a wave still (`j`), probe another (`i`). With bond constraints,
if `j` is `i`'s mate the probe must vanish at the difference pitch.
Otherwise we can move the mate accordingly. -/
theorem pin {i j : m.Wave} (hij : i ≠ j) {g : Tri} (hg : val (x i).pitch g = 0)
    (he : j = m.bond i → val (daughter x i) g = 0)
    (hp : Price (-10*s.pitchR) g) :
    ∃ d : Rack m, Tangent x true d ∧ (∀ u, Price (-2*fee s) (d u)) ∧
      d i = g ∧ d j = 0 := by
  let k := m.bond i
  let f := (val (daughter x k) g / (daughter x k - (x k).pitch)) • root (x k).pitch
  let d (u : m.Wave) := if u = i then g else if u = k then f else 0
  have di : d i = g := ite_eq_left rfl
  have dk : d k = f := by simp [d, k, h.bond_ne]
  have match_k : val (daughter x k) f = val (daughter x k) g := by
    dsimp only [f]
    rw [map_smul, val_root, smul_eq_mul, div_mul_cancel₀ _ (h.low k).ne_zero]
  have yf : daughter x k = daughter x i := h.daughter_bond _
  have hd : Slots x true d 0 := by
    constructor
    · intro u; change _ = 0
      dsimp only [d]
      split_ifs
      · subst u; exact hg
      · subst u; simp [f, val_root]
      · exact map_zero _
    · intro u _ _
      change _ = 0
      rw [map_sub, sub_eq_zero]
      by_cases hui : u = i
      · subst u; rw [di, dk, ←yf, match_k]
      by_cases huk : u = k
      · subst u; rw [dk, match_k, show m.bond k = i from h.inv i, di]
      have hi : m.bond u ≠ i := fun e => huk ((h.inv u).symm.trans (congrArg m.bond e))
      have hk : m.bond u ≠ k := fun e => hui (h.inv.injective e)
      simp [d, hui, huk, hi, hk]
  have dj : d j = 0 := by
    by_cases e : j = k
    · rw [e, dk]
      simp [f, yf, he e]
    · simp [d, hij.symm, e]
  have bound u : Price (-fee s) (d u) := by
    dsimp only [d]
    split_ifs
    · dprice s.weight_pos [hp]
    · simp only [f, val_eq, root]
      dprice s.weight_pos [hp, h.price k, h.low k, (h.leg k).pitch_price]
    · exact Price.zero
  obtain ⟨p, hi, hj⟩ := h.avoiding i j
  exact ⟨_, p.tangent true d,
    fun u => (p.price (e := 0) true bound (fun _ => Price.zero) u).mono (by eprice [s.weight_pos]),
    (p.pinned hd hi).trans di, (p.pinned hd hj).trans dj⟩

theorem pin_root {i j : m.Wave} (hij : i ≠ j) (hne : j ≠ m.bond i) :
    ∃ d : Rack m, Tangent x true d ∧ (∀ u, Price (-2*fee s) (d u)) ∧
      d i = root (x i).pitch ∧ d j = 0 := by
  apply h.pin hij (by rw [val_root, sub_self]) (fun e => (hne e).elim)
  unfold root
  dprice s.weight_pos [(h.leg i).pitch_price]

theorem pin_two {i j : m.Wave} (hij : i ≠ j) :
    ∃ d : Rack m, Tangent x true d ∧ (∀ u, Price (-2*fee s) (d u)) ∧
      d i = two (x i).pitch (daughter x i) ∧ d j = 0 := by
  apply h.pin hij (by simp [val_two]) (fun _ => by simp [val_two])
  unfold two
  dprice s.weight_pos [(h.leg i).pitch_price, h.price i]

end Ready

end Motion
end

section
namespace Motion

open ZoomCalc
variable [Zoom] {m : Shop} {x y : m.Chart} {t : Bool}

def rack (x : m.Chart) : Rack m := fun i => (x i, (x i).cone)

/-! ## Nonlinear restoration

Each slot represents a cone equation, up to a prescribed offset. We want
the displacement in the third coordinate to agree with actual change of the
cone function. This condition is exact if we give the linearized constraint a
quadratic right hand side (determinant over old charge, up to sign).
-/

def quad (c : Coord) (d : Tri) : K :=
  (d.1.b^2 - d.1.q * d.2) / c.q

theorem quad_exact {c c' : Coord} {d : Tri} (h : c.q ≠ 0) (h' : c'.q ≠ 0)
    (he : c' = c + d.1) (hd : val c.pitch d = quad c d) :
    d.2 = c'.cone - c.cone := by
  rw [quad, val_eq, eq_div_iff h] at hd
  rw [eq_sub_iff_add_eq, Coord.cone_eq c, Coord.cone, eq_div_iff h', he]
  change (_ + _) * (_ + _) = (_ + _) ^ 2
  have hc := Coord.pitch_mul h
  karith [hd, hc * (c.b + 2*d.1.b - c.pitch*d.1.q)]

def rebate (x : m.Chart) (d : Rack m) : RHS m := fun i =>
  (quad (x i) (d i), quad (x i - x (m.bond i)) (d i - d (m.bond i)))

theorem rebate_zero : rebate x 0 = 0 := by
  ext <;> simp [rebate, quad, Coord.b, Coord.q]
theorem quad_lip {u p r : ℝ} {c : Coord} {d f : Tri} (hc : Low r c.q)
    (hd : Price u d) (hf : Price u f) (he : Price p (d-f)) :
    Price (p + u - r) (quad c d - quad c f) := by
  rw [quad, quad, ←sub_div]
  refine Price.div ?_ hc
  have eq : d.1.b^2 - d.1.q*d.2 - (f.1.b^2 - f.1.q*f.2) =
      (d.1.b - f.1.b) * (d.1.b + f.1.b) -
        ((d.1.q - f.1.q)*d.2 + (d.2-f.2)*f.1.q) := by karith
  rw [eq]
  exact (he.fst.fst.mul (hd.fst.fst.add hf.fst.fst)).sub
    ((he.fst.snd.mul hd.snd).add (he.snd.mul hf.fst.snd))

theorem lifts_quad {A B : Type} [Reps A B] {c : A → Coord} {d : A → Tri}
    (hc : Lifts c) (hd : Lifts d) (hn : ∀ i, (c i).q ≠ 0) :
    Lifts (fun i => quad (c i) (d i)) :=
  ((hd.fst.fst.pow 2).sub (hd.fst.snd.mul hd.snd)).div hc.snd (fun _ _ => hn _)

variable [Request] [Design] [Forecast] {s : Stage} {u h : ℝ}

namespace Ready
variable (r : Ready s x)
include r

theorem lifts_rack : Lifts (rack x) :=
  r.lifts.pair (Coord.lifts_cone.comp r.lifts (fun _ _ => (r.leg _).ne))

theorem lifts_rebate {d : Rack m} (hd : Lifts d) : Lifts (rebate x d) :=
  (lifts_quad r.lifts hd (fun _ => (r.leg _).ne)).pair
    (lifts_quad (r.lifts.sub (r.lifts.comp r.bond_lifts (Set.mapsTo_univ ..)))
      (hd.sub (hd.comp r.bond_lifts (Set.mapsTo_univ ..)))
      (fun _ => (r.pair _).symm.diff.ne))

theorem rebate_lip {d f : Rack m} {p : ℝ}
    (hd : Price u d) (hf : Price u f) (he : Price p (d-f)) :
    Price (p + u - s.pitchR) (rebate x d - rebate x f) := fun i => by
  have diff : Price p ((d i - d (m.bond i)) - (f i - f (m.bond i))) := by
    rw [sub_sub_sub_comm]
    exact (he i).sub (he _)
  exact (quad_lip (r.leg _).low (hd i) (hf i) (he i)).pair
    (quad_lip (r.pair i).symm.diff.low ((hd _).sub (hd _)) ((hf _).sub (hf _)) diff)

end Ready

/-- Radius (`u`) and fee unit (`h`) for a move. -/
structure Budget (s : Stage) (t : Bool) (u h : ℝ) : Prop where
  small : room s ≤ u
  loose : t = false → s.fy (3.1*s.e) ≤ u
  slack : 100*h ≤ u
  pays : 2 * fee s ≤ h

namespace Budget

theorem pos (b : Budget s t u h) : 0 < h :=
  lt_of_lt_of_le (by eprice [s.weight_pos]) b.pays

theorem gain (b : Budget s t u h) : 20*h + fee s + s.pitchR ≤ u := by
  have : s.pitchR ≤ fee s := by eprice [s.weight_pos]
  linarith [b.pays, b.pos, b.slack]

end Budget

theorem Plan.lifts_simple (p : Plan s x) (t : Bool) {d e} (hd : Lifts d) (he : Lifts e) :
    Lifts (p.restore t d e) :=
  (p.lifts t (D := fun _ : Unit => d) (E := fun _ => e)
    (hd.comp (.snd .id) (Set.mapsTo_univ ..))
    (he.comp (.snd .id) (Set.mapsTo_univ ..))).comp (f := fun i => ((), i))
      (.pair (.const ()) .id) (Set.mapsTo_univ ..)

/-- Nonlinear realization in triples. -/
theorem Ready.correct (r : Ready s x) (b : Budget s t u h)
    {d} (hd : Tangent x t d) (pd : Price u d) (ld : Lifts d) :
    ∃ g, Slots x t g (rebate x g) ∧ m.rig.readout g = 0 ∧
      Price u g ∧ Price (u + 20*h) (g - d) ∧ Lifts g := by
  let p := r.plan (z := 0) Price.zero
  let F (g) := p.restore t d (rebate x g)
  have origin : F 0 = d := by simp only [F, rebate_zero, p.projection hd]
  let A := {g : Rack m | Price u g}
  have lip : PriceLip (20*h) F A := by
    intro g hg f hf q he
    have c := r.rebate_lip hg hf he
    simp only [F, ←p.sub, sub_self]
    exact Price.mono (p.price t (fun _ => Price.zero) c) (by linarith [b.gain])
  have basin : BasinZ F A := by
    have eq : A = {g | Price u (g - 0)} := by simp only [A, sub_zero]
    rw [eq] at lip ⊢
    apply BasinZ.of_price_sub lip (by linarith [b.pos])
    rwa [origin, sub_zero]
  have z : 0 ∈ A := (Price.zero : Price u (0 : Rack m))
  obtain ⟨g, hg, fg, cvg⟩ := basin.convs_exists z
  refine ⟨g, ?_, ?_, hg, ?_, ?_⟩
  · exact show Slots x t g (rebate x g) from
      (congrArg (fun f => Slots x t f (rebate x g)) fg).mp (p.slots ..)
  · rw [←fg]
    exact p.balance ..
  · have pg : Price u (g-0) := by rw [sub_zero]; exact hg
    simpa only [fg, origin] using lip g hg 0 z u pg
  · have iter n : Lifts (F^[n] 0) := by
      induction n with
      | zero => exact LiftsOn.const 0
      | succ _ ih =>
        rw [Function.iterate_succ_apply']
        exact p.lifts_simple t ld (r.lifts_rebate ih)
    apply LiftsOn.limit
    intro q
    obtain ⟨n, hn⟩ := (cvg q).exists
    exact ⟨_, iter n, fun i _ => hn i⟩

/-! ## Actual chart moves -/

/-- Invariants between moves. -/
structure Staged (s : Stage) (x : m.Chart) : Prop extends Ready s x where
  q_pos (i) : 0 < (x i).q
  paid : m.Paid s x

theorem Staged.ledger (r : Staged s y) (he : Price (room s) (rack y - rack x)) :
    m.Ledger s x y :=
  ⟨r.lifts, fun i => (he i).fst, r.paid, r.fastened⟩

omit [Request] [Design] [Forecast] in
theorem preserved (hg : m.rig.readout (rack y - rack x) = 0) : m.Preserved x y := by
  rw [Rig.readout_sub, sub_eq_zero] at hg
  have map {A : Type} [AddCommGroup A] (F : Tri →+ A) :
      m.rig.readout (fun i => F (rack y i)) = m.rig.readout (fun i => F (rack x i)) := by
    funext j
    rw [Rig.readout, Rig.readout, ←Word.map_dot, ←Word.map_dot]
    exact congrArg F (congrFun hg j)
  exact ⟨map (.fst ..), map (.snd ..)⟩

theorem pole_eq (r : Ready s x) (by' : m.Bench s y)
    (hg : Slots x true (rack y - rack x) (rebate x (rack y - rack x))) (i)
    (hi : m.first i = true) :
    m.poleGap s y i = m.poleGap s x i := by
  have h := hg.bond (m.bond i) rfl (by rw [r.second, hi]; rfl)
  simp only [daughter, rebate, r.inv i] at h
  have e := quad_exact (r.pair i).diff.ne (by'.pair i).diff.ne (by
    change _ = _ + ((y _ - x _) - (y _ - x _))
    abel) h
  change ((y _).cone - (x _).cone) - ((y _).cone - (x _).cone) = _ at e
  unfold Shop.poleGap Coord.offset
  karith [e * s.c]

theorem Staged.realize (r : Staged s x) (b : Budget s t u h)
    {d} (hd : Tangent x t d) (pd : Price u d) (ld : Lifts d) :
    ∃ y, Staged s y ∧ Price u (rack y - rack x) ∧
      Price (u+20*h) (rack y - rack x - d) := by
  obtain ⟨g, sg, bg, pg, err, lg⟩ := r.correct b hd pd ld
  let y : m.Chart := fun i => x i + (g i).1
  have dy i : y i - x i = (g i).1 := add_sub_cancel_left ..
  have move i : Price u (y i - x i) := (dy i).symm ▸ (pg i).fst
  have near : m.Nearby s y x := fun i => (move i).mono b.small
  have bn := r.toBench.move (r.lifts.add lg.fst) near
  have eq : rack y - rack x = g :=
    funext fun i => Prod.ext (dy i)
      (quad_exact (d := g i) (r.leg i).ne (bn.leg i).ne rfl (sg.single i)).symm
  rw [←eq] at sg bg pg err
  have yp i : 0 < (y i).q := by
    have ht : High s.pitchR ((y i).q - (x i).q) :=
      (near i).snd.high (by eprice [s.weight_pos])
    have e := ht.abs_lt (r.leg i).low
    rw [abs_of_pos (r.q_pos i), abs_lt] at e
    simpa using lt_sub_iff_add_lt.mp e.1
  have fast : m.Fastened s y := by
    cases t with
    | false =>
      exact r.fastened.move r.c r.toBench bn (fun i => (move i).mono (b.loose rfl))
    | true =>
      intro i hi
      rw [pole_eq r.toReady bn sg i hi]
      exact r.fastened i hi
  exact ⟨y, ⟨⟨r.toUsable, bn, fast, r.κ, r.c⟩, yp, r.paid.move (preserved bg) r.q_pos yp⟩, pg, err⟩

/-! ## Transport

Between nearby charts we can also transport tangent vectors, restoring the
small error in the slot conditions. So witnesses that trigger tests may be
taken in the original tangent space, or at the *endpoint*.
-/

omit [Request] [Design] [Forecast] in
theorem val_diff (p : Tri) (z w : K) :
    val z p - val w p = (z-w)*((z+w)*p.1.q - 2*p.1.b) := by
  rw [val_eq, val_eq]
  karith

private theorem val_diff_price (b : Budget s t u h) {c e : Coord} {p : Tri}
    (hc : c.Bounded s.pitchR) (he : Price u (e-c)) (hp : Price (-h) p) :
    Price (3*h) (val c.pitch p - val e.pitch p) := by
  have lt : s.pitchR < u := lt_of_lt_of_le (by eprice [s.weight_pos]) b.small
  have he' := hc.near lt he
  have le : s.pitchR ≤ h :=
    le_trans (by eprice [s.weight_pos]) b.pays
  rw [val_diff]
  zprice [hc.pitch_lip he' he.sub_symm, hc.pitch_price, he'.pitch_price, hp, le, b.pos, b.slack]

theorem Ready.transport (r : Ready s x) (b : Budget s t u h)
    (hy : Price u (rack y - rack x)) {d} (hd : Tangent y t d) (pd : Price (-h) d) :
    ∃ f, Tangent x t f ∧ Price (-h) f ∧ Price (2*h) (d - f) := by
  let e : RHS m := fun i =>
    (val (x i).pitch (d i) - val (y i).pitch (d i),
     val (daughter x i) (d i - d (m.bond i)) - val (daughter y i) (d i - d (m.bond i)))
  have c i : Price u (y i - x i) := (hy i).fst
  have pe : Price (3*h) e := by
    intro i
    exact (val_diff_price b (r.leg i) (c i) (pd i)).pair
      (val_diff_price b (r.pair i).symm.diff
        (by rw [sub_sub_sub_comm]; exact (c i).sub (c _)) ((pd i).sub (pd _)))
  let p := r.plan (z := 0) Price.zero
  let g := p.restore t 0 e
  have pg : Price (2*h) g :=
    Price.mono (p.price t (fun _ => Price.zero) pe) (by linarith [b.pays, b.pos])
  have sg : Slots x t g e := p.slots ..
  refine ⟨d - g, ⟨⟨?_, ?_⟩, ?_⟩, pd.sub (pg.mono (by linarith [b.pos])), by rwa [sub_sub_cancel]⟩
  · intro i
    rw [Pi.sub_apply, map_sub, sg.single]
    exact (sub_sub_cancel _ _).trans (hd.single i)
  · intro i ht hi
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, map_sub, sg.bond i ht hi]
    exact (sub_sub_cancel _ _).trans (hd.bond i ht hi)
  · rw [Rig.readout_sub, hd.zero, p.balance, sub_self]

/-! ## Tangential plank avoidance -/

/-- Tablet of affine tests on triples, specified by constants and linear parts. -/
structure Panel (m : Shop) where
  I : Tablet
  const : I → K
  test : I → Rack m → K

namespace Panel

variable (P : Panel m)

structure Good (h : ℝ) : Prop where
  count : Price (-h) (tabCard P.I)
  lifts_const : Lifts P.const
  lifts_test {A B : Type} [Reps A B] {i : A → P.I} {D : A → Rack m} :
    Lifts i → Lifts (fun p : A × _ => D p.1 p.2) →
    Lifts (fun a => P.test (i a) (D a))
  row (i) : Row (P.test i)
  cost (i d) : (∀ j, Price 0 (d j)) → Price (-(h/2)) (P.test i d)

/-- A move of price `u`, passing the tests of the panel. The non-smallness
conclusion for a test applies if it has a witness tangent which would
make it respond sufficiently. -/
structure Pass (t : Bool) (u h : ℝ) (x y : m.Chart) : Prop where
  close : Price u (rack y - rack x)
  low (i) {w d} : Price u (rack w - rack x) → Tangent w t d → (∀ j, Price (-h) (d j)) → Low h (P.test i d) →
    Low (u+7*h) (P.const i + P.test i (rack y))

section Encoding
omit [Request] [Design] [Forecast]

abbrev Input (m : Shop) := m.Wave × Fin 3

def pack (v : Input m → K) : Rack m :=
  fun i => ((v (i, 0), v (i, 1)), v (i, 2))

theorem row_pack (i : m.Wave) : Row (fun v => pack v i) :=
  .pair (.pair (.eval _) (.eval _)) (.eval _)

theorem price_pack {v : Input m → K} (hv : Price h v) : Price h (pack v) :=
  fun _ => ((hv _).pair (hv _)).pair (hv _)

theorem lifts_pack {v : Input m → K} (hv : Lifts v) : Lifts (pack v) := by
  unfold pack
  zread [hv]

theorem lifts_pack_kick :
    Lifts (fun p : Input m × _ => pack (kick p.1) p.2) := by
  unfold pack
  have k (j : Fin 3) : Lifts (fun p : Input m × _ => kick p.1 (p.2, j)) :=
    lifts_kick.comp (.pair (.fst .id) (.pair (.snd .id) (.const _))) (Set.mapsTo_univ ..)
  exact ((k _).pair (k _)).pair (k _)

theorem onto {d : Rack m} (hd : Price h d) : ∃ v, Price h v ∧ pack v = d := by
  refine ⟨fun p => ![(d p.1).1.1, (d p.1).1.2, (d p.1).2] p.2, ?_, rfl⟩
  rintro ⟨i, k⟩
  fin_cases k
  · exact (hd i).fst.fst
  · exact (hd i).fst.snd
  · exact (hd i).snd

end Encoding

variable {P}
variable [GenericTheory]

private theorem Good.first_order (hp : P.Good h) (r : Ready s x) (b : Budget s t u h) :
    ∃ d, Tangent x t d ∧ Lifts d ∧ Price u d ∧
      ∀ i f, Tangent x t f → Price (-h) f → Low h (P.test i f) →
      Low (u+7*h) (P.const i + P.test i (rack x + d)) := by
  let p := r.plan (z := 0) Price.zero
  let base i := P.const i + P.test i (rack x)
  let L i v := P.test i (p.restore t (pack v) 0)
  have row i : Row (L i) :=
    (hp.row i).comp (p.row t (D := pack) (E := 0) row_pack (fun _ => Row.zero))
  have lb : Lifts base :=
    hp.lifts_const.add (hp.lifts_test (D := fun _ => rack x) .id
      (r.lifts_rack.comp (.snd .id) (Set.mapsTo_univ ..)))
  have lc : Lifts (fun a : P.I × Input m => L a.1 (kick a.2)) := by
    have ld := p.lifts t (D := fun k => pack (kick k)) (E := 0) lifts_pack_kick (.const _)
    exact hp.lifts_test (i := Prod.fst) (D := fun a => p.restore t (pack (kick a.2)) 0)
      (.fst .id) (ld.comp (f := fun a : (P.I × Input m) × m.Wave => (a.1.2, a.2))
        (.pair (.snd (.fst .id)) (.snd .id)) (Set.mapsTo_univ ..))
  have bound i k : Price (-h) (L i (kick k)) := by
    have q := p.price t (e := 0) (d := pack (kick k)) (price_pack (price_kick _))
      (fun _ => Price.zero)
    exact ((hp.row i).scale (hp.cost i) q).mono (by linarith [b.pays])
  obtain ⟨v, lv, pv, ev⟩ := dodge (u+h) hp.count (fun i => (row i).fin)
    (fun i => (row i).linear) lc bound lb
  refine ⟨_, p.tangent t (pack v), p.lifts_simple t (lifts_pack lv) (.const _),
    fun i => (p.price t (price_pack pv) (fun _ => Price.zero) i).mono
      (by linarith [b.pays, b.pos]), ?_⟩
  intro i f hf pf le
  obtain ⟨k, pk, hk⟩ := onto pf
  have hit : Low h (L i k) := by
    dsimp only [L]
    rwa [hk, p.projection hf]
  rw [(hp.row i).linear.map_add, ← add_assoc]
  exact (ev i k pk hit).mono (by linarith)

/-- Perturb the chart to arrange simultaneous gaps for the panel.
The bounds hold on the indicated ball, so in particular further moves
can be made. -/
theorem Good.force (hp : P.Good h) (r : Staged s x) (b : Budget s t u h) :
    ∃ y, Staged s y ∧ Price u (rack y - rack x) ∧
      ∀ z, Price (u+20*h) (rack z - rack y) → P.Pass t u h x z := by
  obtain ⟨d, td, ld, pd, gaps⟩ := hp.first_order r.toReady b
  obtain ⟨y, sy, near, err⟩ := r.realize b td pd ld
  refine ⟨y, sy, near, fun z hz =>
    ⟨(hz.mono (by linarith [b.pos])).sub_trans near, ?_⟩⟩
  intro i w f hw hf pf le
  obtain ⟨g, hg, pg, move⟩ := r.transport b hw hf pf
  have high₁ : High h (P.test i f - P.test i g) := by
    rw [←(hp.row i).linear.map_sub]
    exact ((hp.row i).scale (hp.cost i) move).high (by linarith [b.pos])
  have le' : Low h (P.test i g) := by zprice [high₁, le]
  have he : Price (u+20*h) (rack z - (rack x + d)) :=
    hz.sub_trans (by rwa [←sub_sub])
  have high : High (u+7*h)
      ((P.const i + P.test i (rack z)) - (P.const i + P.test i (rack x + d))) := by
    rw [add_sub_add_left_eq_sub, ←(hp.row i).linear.map_sub]
    exact ((hp.row i).scale (hp.cost i) he).high (by linarith [b.pos])
  zprice [high, gaps i g hg pg le']

end Panel

end Motion
end

/-!
# II. Simultaneous gaps via a quadratic sieve

See ADS, `jfabric`. First, before the more arithmetical argument on the actual
aliases, an abstract proof with a library of quadratics. Each quadratic
depends affinely on the rack (quadratic polynomials of individual waves),
via a word.

We move the carriers so that whenever there's a resonance (small value near
a critical point; or two simultaneous small values), it's *stationary*: in
the linearization no test tangent can substantially open the resonance (see precise
statements for slope and price conditions).
This holds at terminal charts; one can subsequently test such assertions
with *any* tangent there, without liftability.

There are two precisions of stationary critical resonances, with and without
exact bond constraints; this prepares respectively two-wave gaps and general
vacuum gaps. The last move, with pairs of quadratic polynomials,
is to prepare optical correlations. Before all these, we also arrange
quantitative separation of all the carrier pitches.
-/

namespace Gap

open ZoomCalc
variable [Zoom]

open Motion
variable {m : Shop} {x y : m.Chart}

/-- Library of prospective alias tests. -/
structure Library (m : Shop) where
  Index : Tablet
  word : Index → Word m.Wave
  const : Index → Tri

namespace Library

variable (L : Library m)

def variation (i : L.Index) (d : Rack m) : Tri := (L.word i).dot d

def poly (x : m.Chart) (i : L.Index) : Tri := L.const i + L.variation i (rack x)

end Library

theorem lifts_eval {A B : Type} [Reps A B] {w : A → K} {p : A → Tri}
    (hw : Lifts w) (hp : Lifts p) : Lifts (fun i => val (w i) (p i)) :=
  lifts_val.comp (f := fun i => (w i, p i)) (hw.pair hp) (Set.mapsTo_univ ..)

/-- Negative half derivative. -/
abbrev slope (p : Tri) (z : K) := p.1.b - z*p.1.q

theorem shift (p : Tri) (z w : K) :
    val w p = val z p - 2 * slope p z * (w-z) + p.1.q*(w-z)^2 := by
  rw [val_eq, val_eq]
  unfold slope
  karith

variable [Request] [Design] [Forecast] {s : Stage}

abbrev n (s : Stage) (q : ℚ) := s.ny (s.v q)
abbrev E (s : Stage) := s.fy s.e

section
variable (s)

-- Radius and fee of each of the four planks.

abbrev u₀ := n s 230.459
abbrev h₀ := n s 230.455
abbrev u₁ := n s 230.462
abbrev h₁ := n s 230.46
abbrev u₂ := 4*E s
abbrev h₂ := n s 230.48
abbrev u₃ := 700*E s
abbrev h₃ := 5*E s

abbrev pitchGap := n s 230.4595

theorem budget₀ : Budget s true (u₀ s) (h₀ s) :=
  ⟨by eprice [s.weight_pos], by simp, by eprice [s.weight_pos], by eprice [s.weight_pos]⟩
theorem budget₁ : Budget s true (u₁ s) (h₁ s) :=
  ⟨by eprice [s.weight_pos], by simp, by eprice [s.weight_pos], by eprice [s.weight_pos]⟩
theorem budget₂ : Budget s false (u₂ s) (h₂ s) := by
  constructor
  case loose => intro; eprice [s.weight_pos]
  all_goals eprice [s.weight_pos]
theorem budget₃ : Budget s false (u₃ s) (h₃ s) := by
  constructor
  case loose => intro; eprice [s.weight_pos]
  all_goals eprice [s.weight_pos]

end

namespace Library
variable (L : Library m)

structure Valid (s : Stage) : Prop where
  lifts_const : Lifts L.const
  lifts_word : Lifts L.word
  box (i) : Price (-rangeCost s) (L.const i)
  count : Price (-rangeCost s) (tabCard L.Index)

/-- Stationarity against tangents for a resonance near the critical point of
a quadratic. Below, stationarity is expressed at price `h` (or analogous):
*no* moderate-cost tangent can have a large response there. Conclusion to
be used in the contrapositive direction, deducing non-resonance.

The hypotheses throughout are chosen to fit the alias application: `z` in a
wide range, quadratic not too flat. -/
def Critical (s : Stage) (y : m.Chart) (t : Bool) (u h : ℝ) : Prop :=
  ∀ i z, Price (-rangeCost s) z → Low 0 (L.poly y i).1.q →
    Price (1.5*u) (val z (L.poly y i)) →
    Price u (slope (L.poly y i) z) →
    ∀ d, Tangent y t d → (∀ j, Price (-h) (d j)) →
      High h (val z (L.variation i d))

/-- Stationarity for two quadratic resonances at a common point, assuming
one slope is not too small. Think of the zero of the first polynomial as a
function of parameters, and test the second at this moving root (the
expression estimated in the conclusion comes from differentiating this). -/
def Cross (s : Stage) (y : m.Chart) : Prop :=
  ∀ i j z, Price (-rangeCost s) z → Low 0 (L.poly y i).1.q →
    Low (4*E s) (slope (L.poly y i) z) →
    Price (950*E s) (val z (L.poly y i)) → Price (950*E s) (val z (L.poly y j)) →
    ∀ d, Tangent y false d → (∀ k, Price (-(h₃ s)) (d k)) →
      High (h₃ s) (slope (L.poly y i) z * val z (L.variation j d) -
        slope (L.poly y j) z * val z (L.variation i d))

structure Sieve (s : Stage) (y : m.Chart) : Prop where
  pitch (i j) : i ≠ j → Low (pitchGap s) ((y i).pitch - (y j).pitch)
  strict : L.Critical s y true (u₁ s) (h₁ s)
  loose : L.Critical s y false (u₂ s) (h₂ s)
  cross : L.Cross s y

end Library

/-! ## Pitch plank

The tests are the linearizations of pitch differences. Here we already have
test tangents, even with bond constraints active, so every one of these
tests (on distinct waves) is responsive. -/

namespace Pitch

def test (x : Coord) (d : Tri) := slope d x.pitch / x.q

def panel (x : m.Chart) : Panel m where
  I := Tablet.prod m.Wave m.Wave
  const a := (x a.1).pitch - (x a.2).pitch
  test a d := test (x a.1) (d a.1) - test (x a.2) (d a.2)

omit [Request] [Design] [Forecast] in
theorem row (c : Coord) (i : m.Wave) : Row (fun d => test c (d i)) :=
  ((Row.eval i).fst.fst.sub ((Row.eval i).fst.snd.mul _)).div _

theorem lifts_one (r : Ready s x) {A B : Type} [Reps A B] {i : A → m.Wave}
    {d : A → Rack m} (hi : Lifts i) (hd : Lifts (fun p : A × _ => d p.1 p.2)) :
    Lifts (fun a => test (x (i a)) (d a (i a))) := by
  have ld : Lifts (fun a => d a (i a)) := hd.comp (.pair .id hi) (Set.mapsTo_univ ..)
  exact (ld.fst.fst.sub
    ((r.lifts_pitch.comp hi (Set.mapsTo_univ ..)).mul ld.fst.snd)).div
    (r.lifts.snd.comp hi (Set.mapsTo_univ ..)) fun _ _ => (r.leg _).ne

theorem good (r : Ready s x) : (panel x).Good (h₀ s) where
  count := by
    change Price _ (tabCard (m.Wave × m.Wave))
    rw [tabCard_prod]
    dprice s.weight_pos [r.size]
  lifts_const :=
    (r.lifts_pitch.comp (.fst .id) (Set.mapsTo_univ ..)).sub
      (r.lifts_pitch.comp (.snd .id) (Set.mapsTo_univ ..))
  lifts_test hi hd := (lifts_one r hi.fst hd).sub (lifts_one r hi.snd hd)
  row _ := (row _ _).sub (row _ _)
  cost a d hd := by
    have p i : Price (-(h₀ s/2)) (test (x i) (d i)) := by
      unfold test
      dprice s.weight_pos [hd i, (r.leg i).pitch_price, (r.leg i).low]
    exact (p _).sub (p _)

theorem error {a b : Coord} (ha : a.Bounded s.pitchR)
    (moved : Price (u₀ s) (b-a)) :
    Price (1.5*u₀ s) (a.pitch + test a (b, b.cone) - b.pitch) := by
  have hb := ha.near (by eprice [s.weight_pos]) moved
  have eq : a.pitch + test a (b, b.cone) - b.pitch =
      (b.pitch - a.pitch)*(b.q-a.q)/a.q := by
    rw [eq_div_iff ha.ne, sub_mul, add_mul, test, div_mul_cancel₀ (slope _ _) ha.ne]
    change _ + (b.b - a.pitch*b.q) - _ = _
    karith [Coord.pitch_mul hb.ne]
  rw [eq]
  dprice s.weight_pos [hb.pitch_lip ha moved, ha.low, moved]

theorem separated (r : Ready s x) (pass : (panel x).Pass true (u₀ s) (h₀ s) x y)
    {i j : m.Wave} (ne : i ≠ j) :
    Low (pitchGap s) ((y i).pitch - (y j).pitch) := by
  obtain ⟨d, td, pd, di, dj⟩ := r.pin_two ne
  have resp : Low (h₀ s) ((panel x).test (i, j) d) := by
    have eq : (panel x).test (i, j) d =
        (daughter x i - (x i).pitch) / 2 / (x i).q := by
      simp only [panel, test, slope, di, dj, two, Coord.b, Coord.q, Prod.fst_zero, Prod.snd_zero]
      karith
    rw [eq]
    dprice s.weight_pos [r.low i, (r.leg i).price, (r.leg i).low]
  have l := pass.low _ (by rw [sub_self]; exact Price.zero) td
    (fun k => (pd k).mono (by eprice [s.weight_pos])) resp
  simp only [panel] at l
  rw [←add_sub_add_comm] at l
  have e k : Price (1.5*u₀ s) ((x k).pitch + test (x k) (rack y k) - (y k).pitch) :=
    error (r.leg k) (pass.close k).fst
  have er := (e i).sub (e j)
  rw [sub_sub_sub_comm] at er
  dprice s.weight_pos [l, er]

end Pitch

namespace Library

variable {L : Library m} {A B : Type} [Reps A B] {i : A → L.Index}

omit [Request] [Design] [Forecast] in
theorem variation_price {p : ℝ} {d : Rack m} (hd : ∀ j, Price p (d j)) (k) :
    Price p (L.variation k d) := price_dot _ hd

omit [Request] [Design] [Forecast] in
theorem poly_diff {p : ℝ} (hy : Price p (rack y - rack x)) (k) :
    Price p (L.poly y k - L.poly x k) := by
  rw [poly, poly, add_sub_add_left_eq_sub, variation, variation, ←Word.dot_sub]
  exact price_dot _ hy

namespace Valid

variable (h : L.Valid s)
include h

theorem price (r : Ready s x) (k) : Price (-rangeCost s) (L.poly x k) := by
  have u j : Price (-rangeCost s) (rack x j) := by
    unfold rack
    dprice s.weight_pos [(r.leg j).price, (r.leg j).cone_price]
  exact (h.box _).add (variation_price u _)

theorem lifts_var {d : A → Rack m} (hi : Lifts i)
    (hd : Lifts (fun p : A × _ => d p.1 p.2)) :
    Lifts (fun a => L.variation (i a) (d a)) :=
  (h.lifts_word.comp hi (Set.mapsTo_univ ..)).word_dot (f := d) (hd.mono (Set.subset_univ _))

theorem lifts_poly (r : Ready s x) : Lifts (L.poly x) :=
  h.lifts_const.add (h.lifts_var (d := fun _ => rack x) .id
    (r.lifts_rack.comp (.snd .id) (Set.mapsTo_univ ..)))

end Valid
end Library

/-! ## Old test points

Evaluate at critical points and roots of the *old* quadratics.
The choices here include clipping, so as to lift and have controlled
price even for irrelevant tests. -/

def clipped (s : Stage) (q : K) : K :=
  q / max (q^2) (mon (rangeCost s))

theorem clipped_eq {q : K} (hq : Low 0 q) : clipped s q = q⁻¹ := by
  have l : Low 0 (q^2) := by dprice [hq]
  have lt := ((Price.mon (rangeCost s)).high (by eprice [s.weight_pos])).abs_lt l
  rw [abs_of_pos (mon_pos _), abs_of_nonneg (sq_nonneg _)] at lt
  rw [clipped, max_eq_left lt.le, sq, ←div_div, div_self hq.ne_zero, one_div]

theorem price_clipped {q : K} (hq : Price (-rangeCost s) q) :
    Price (-2*rangeCost s) (clipped s q) := by
  have l : Low (rangeCost s) (max (q^2) (mon (rangeCost s))) :=
    (ExactPrice.mon _).low.of_abs_le (by
      rw [abs_of_pos (mon_pos _)]
      exact (le_max_right ..).trans (le_abs_self _))
  unfold clipped
  dprice s.weight_pos [l, hq]

theorem lifts_clipped : Lifts (clipped s) :=
  LiftsOn.id.div ((LiftsOn.id.pow 2).max (.const _))
    fun _ _ => ((mon_pos _).trans_le (le_max_right ..)).ne'

def vertex (s : Stage) (p : Tri) : K := p.1.b * clipped s p.1.q
def discr (p : Tri) : K := p.1.b^2 - p.1.q * p.2
def sign (a : Bool) : K := if a then 1 else -1
def zeroAt (s : Stage) (a : Bool) (p : Tri) : K :=
  (p.1.b - sign a * K.sqrt (discr p)) * clipped s p.1.q

theorem lifts_vertex : Lifts (vertex s) :=
  (.mul (.fst (.fst .id)) (lifts_clipped.comp (.snd (.fst .id)) (Set.mapsTo_univ ..)))

theorem lifts_zeroAt {A B : Type} [Reps A B] {a : A → Bool} {p : A → Tri}
    (ha : Lifts a) (hp : Lifts p) :
    Lifts (fun i => zeroAt s (a i) (p i)) :=
  (hp.fst.fst.sub ((ha.standard sign).mul
    ((hp.fst.fst.pow 2).sub (hp.fst.snd.mul hp.snd)).sqrt)).mul
      (lifts_clipped.comp hp.fst.snd (Set.mapsTo_univ ..))

theorem price_vertex {p : Tri} (h : Price (-rangeCost s) p) :
    Price (-3*rangeCost s) (vertex s p) := by
  unfold vertex
  dprice s.weight_pos [h, price_clipped h.fst.snd]

theorem price_zeroAt {p : Tri} (h : Price (-rangeCost s) p) (a) :
    Price (-3*rangeCost s) (zeroAt s a p) := by
  have ha : Price 0 (sign a) := by unfold sign; split <;> dprice []
  have hd : Price (-2*rangeCost s) (discr p) := by unfold discr; dprice s.weight_pos [h]
  unfold zeroAt
  dprice s.weight_pos [h, price_clipped h.fst.snd, hd.sqrt, ha]

/-! ## Vertex plank

If after moving we find a near-critical resonance at `z`, it would have been
visible in our panel, among tests at an old vertex (`center`). Replacing
`z` by this old vertex (keeping coefficients) costs a second-order error,
so the final value at this point is still very small. Thus no tangent can
get a large response here; hence none can do so even at `z`. -/

namespace Library

variable (L : Library m)

def center (s : Stage) (x : m.Chart) (i : L.Index) : K :=
  vertex s (L.poly x i)

def central (s : Stage) (x : m.Chart) : Panel m where
  I := L.Index
  const i := val (L.center s x i) (L.const i)
  test i d := val (L.center s x i) (L.variation i d)

namespace Valid

variable {L} (g : L.Valid s)

include g

theorem central_good (r : Ready s x) {h} (hh : 20*rangeCost s ≤ h) :
    (L.central s x).Good h := by
  have hc : Lifts (L.center s x) :=
    lifts_vertex.comp (g.lifts_poly r) (Set.mapsTo_univ ..)
  have hp : 0 < rangeCost s := by eprice [s.weight_pos]
  refine ⟨g.count.mono (by linarith),
    lifts_eval hc g.lifts_const, ?_, ?_, ?_⟩
  · intro A B _ i d hi hd
    exact lifts_eval (hc.comp hi (Set.mapsTo_univ ..)) (g.lifts_var (d := d) hi hd)
  · exact fun i => (Row.dot (L.word i)).map _
  · intro i d hd
    suffices Price (-6*rangeCost s) (val (L.center s x i) (L.variation i d)) from
      this.mono (by linarith)
    erw [center, val_eq]
    dprice s.weight_pos [price_vertex (g.price r i), variation_price (L := L) hd i]

end Valid

variable {L} {u h : ℝ}

private theorem near_vertex {p q : Tri} {z : K} (u₀ : 10 * rangeCost s ≤ u)
    (hq : Low 0 q.1.q) (h : Price u (q-p))
    (hz : Price (-rangeCost s) z) (hs : Price u (slope q z)) :
    Price (0.9*u) (vertex s p - z) := by
  have hp : 0 < rangeCost s := by eprice [s.weight_pos]
  have hc : Price u (q.1.q - p.1.q) := h.fst.snd
  have hb : Price u (q.1.b - p.1.b) := h.fst.fst
  have l : Low 0 p.1.q := by zprice [hc, hq, u₀, hp]
  have eq : vertex s p - z = (slope q z - ((q.1.b - p.1.b) - z*(q.1.q - p.1.q))) / p.1.q := by
    rw [vertex, clipped_eq l, eq_div_iff l.ne_zero, sub_mul, mul_assoc, inv_mul_cancel₀ l.ne_zero]
    unfold slope
    karith
  rw [eq]
  zprice [l, hz, hs, hb, hc, u₀, hp]

theorem critical (g : L.Valid s) (ry : Ready s y)
    {t} (hh : rangeCost s ≤ h) (hu : 100*h ≤ u)
    (pass : (L.central s x).Pass t u h x y) :
    L.Critical s y t u h := by
  intro i z hz l res sl d td pd
  let w := L.center s x i
  have hp : 0 < rangeCost s := by eprice [s.weight_pos]
  have near : Price (0.9*u) (w-z) :=
    near_vertex (by linarith) l (poly_diff pass.close i) hz sl
  have hi : High (u+7*h) (val w (L.poly y i)) := by
    rw [shift _ z w]
    zprice [res, sl, near, g.price ry i, hp, hh, hu]
  have wh : High h (val w (L.variation i d)) := by
    apply not_low_iff.mp
    intro low
    have lo : Low h ((L.central s x).test i d) := low
    apply pass.low i pass.close td pd lo
    exact (val w).map_add (L.const i) (L.variation i (rack y)) ▸ hi
  have diff : High h (val w (L.variation i d) - val z (L.variation i d)) := by
    rw [val_diff]
    zprice [near, hz, variation_price (L := L) pd i, hp, hh, hu]
  zprice [wh, diff]

end Library

/-! ## Cross plank

For a pair resonance (as tested in `Cross`), `z` is near one of two old
roots on our panel (`near_root`). Here the second-order cancellation is
in the shear: use the old slopes at this root and the final values there.
Thus in the corresponding test no tangent can make this shear respond.
We can then substitute final slopes and `z` (lower precision). -/

def shear (w : K) (p q d e : Tri) : K :=
  slope p w * val w e - slope q w * val w d

omit [Request] [Design] [Forecast] in
theorem lifts_shear {A B : Type} [Reps A B] {w : A → K} {p q d e : A → Tri}
    (hw : Lifts w) (hp : Lifts p) (hq : Lifts q) (hd : Lifts d) (he : Lifts e) :
    Lifts (fun a => shear (w a) (p a) (q a) (d a) (e a)) :=
  ((hp.fst.fst.sub (hw.mul hp.fst.snd)).mul
    (lifts_eval hw he)).sub
    ((hq.fst.fst.sub (hw.mul hq.fst.snd)).mul
      (lifts_eval hw hd))

omit [Request] [Design] [Forecast] in
theorem shear_add (w : K) (p q a b d e : Tri) :
    shear w p q (a+d) (b+e) = shear w p q a b + shear w p q d e := by
  simp only [shear, map_add, mul_add]
  exact add_sub_add_comm ..

namespace Library

variable (L : Library m)

def check (s : Stage) (x : m.Chart) (k : (L.Index × L.Index) × Bool) (p : L.Index → Tri) : K :=
  shear (zeroAt s k.2 (L.poly x k.1.1)) (L.poly x k.1.1) (L.poly x k.1.2)
    (p k.1.1) (p k.1.2)

def double (s : Stage) (x : m.Chart) : Panel m where
  I := Tablet.of ((L.Index × L.Index) × Bool)
  const k := L.check s x k L.const
  test k d := L.check s x k (fun i => L.variation i d)

variable {L}

namespace Valid

variable (g : L.Valid s)

include g

theorem lifts_check (r : Ready s x) {A B : Type} [Reps A B]
    {k : A → (L.Index × L.Index) × Bool} (hk : Lifts k)
    {p : A → L.Index → Tri}
    (hp : ∀ i, Lifts i → Lifts (fun a => p a (i a))) :
    Lifts (fun a => L.check s x (k a) (p a)) := by
  have hi := (g.lifts_poly r).comp hk.fst.fst (Set.mapsTo_univ ..)
  have hj := (g.lifts_poly r).comp hk.fst.snd (Set.mapsTo_univ ..)
  unfold check
  exact lifts_shear (lifts_zeroAt hk.snd hi) hi hj (hp _ hk.fst.fst) (hp _ hk.fst.snd)

theorem double_good (r : Ready s x) : (L.double s x).Good (h₃ s) where
  count := by
    change Price _ (tabCard ((L.Index × L.Index) × Bool))
    rw [tabCard_prod, tabCard_prod, tabCard_fintype (A := Bool)]
    dprice s.weight_pos [g.count]
  lifts_const :=
    g.lifts_check (p := fun _ => L.const) r .id (fun _ hi =>
      g.lifts_const.comp hi (Set.mapsTo_univ ..))
  lifts_test {A B _ k d} hk hd :=
    g.lifts_check (p := fun a i => L.variation i (d a)) r hk
      (fun _ hi => g.lifts_var (d := d) hi hd)
  row k := (((Row.dot (L.word _)).map _).mul _).sub
    (((Row.dot (L.word _)).map _).mul _)
  cost k d hd := by
    obtain ⟨⟨i, j⟩, a⟩ := k
    simp only [double, check, shear, val_eq]
    dprice s.weight_pos [price_zeroAt (g.price r i) a, g.price r i, g.price r j,
      variation_price (L := L) hd i, variation_price (L := L) hd j]

end Valid
end Library

/-! ### Test near final resonance -/

omit [Request] [Design] [Forecast] in
private theorem pick_root {a x : K} {v u : ℝ} (hl : Low v x)
    (he : Price u (a - x^2)) (hu : 2*v < u) :
    ∃ b, Price (u-v) (x - sign b * K.sqrt a) := by
  have h₀ : 0 ≤ a := by
    have hb : |a-x^2| < |x^2| :=
      (he.high (by push_cast; exact hu)).abs_lt (hl.pow 2)
    rw [abs_of_nonneg (sq_nonneg x), abs_lt] at hb
    exact le_of_lt (by simpa using lt_sub_iff_add_lt.mp hb.1)
  have prod : Price u ((x-K.sqrt a)*(x+K.sqrt a)) := by
    rw [mul_comm, ←sq_sub_sq, K.sq_sqrt h₀]
    exact he.sub_symm
  by_cases h : Low v (x+K.sqrt a)
  · refine ⟨true, ?_⟩
    simp only [sign, ite_true, one_mul]
    zprice [h, prod]
  · have l : Low v (x-K.sqrt a) := by
      zprice [not_low_iff.mp h, hl, show (x+K.sqrt a)+(x-K.sqrt a) = 2*x by karith]
    refine ⟨false, ?_⟩
    simp [sign]
    zprice [l, prod]

private theorem near_root {p q : Tri} {z : K}
    (hz : Price (-rangeCost s) z) (hq : Price (-rangeCost s) q)
    (move : Price (u₃ s) (q-p)) (low : Low 0 q.1.q)
    (sl : Low (4*E s) (slope q z)) (res : Price (950*E s) (val z q)) :
    ∃ a, Price (680*E s) (zeroAt s a p - z) := by
  have l : Low (4*E s) (slope p z) := by
    have delta : Price (690*E s) (slope q z - slope p z) := by
      dprice s.weight_pos [move, hz, hq]
    dprice s.weight_pos [sl, delta]
  have v : Price (698*E s) (val z p) := by
    have dv : Price (699*E s) (val z q - val z p) := by
      rw [←map_sub, val_eq]
      dprice s.weight_pos [hz, move]
    dprice s.weight_pos [dv, res]
  have hp : Price (-rangeCost s) p := by dprice s.weight_pos [hq, move]
  have e : Price (690*E s) (discr p - slope p z ^ 2) := by
    have eq : discr p - slope p z ^ 2 = - p.1.q * val z p := by
      rw [val_eq]
      unfold discr slope
      karith
    rw [eq]
    dprice s.weight_pos [hp, v]
  obtain ⟨a, ha⟩ := pick_root l e (by eprice [s.weight_pos])
  have lo : Low 0 p.1.q := by
    dprice s.weight_pos [low, show Price (u₃ s) (q.1.q - p.1.q) from move.fst.snd]
  refine ⟨a, ?_⟩
  have eq : zeroAt s a p - z = (slope p z - sign a * K.sqrt (discr p)) / p.1.q := by
    rw [zeroAt, clipped_eq lo, eq_div_iff lo.ne_zero, sub_mul, mul_assoc,
      inv_mul_cancel₀ lo.ne_zero]
    unfold slope
    karith
  rw [eq]
  dprice s.weight_pos [ha, lo]

/-- Matching values to first order amounts to matching slopes. -/
private theorem match_price {p q : Tri} {z w : K}
    (hz : Price (-rangeCost s) z) (hq : Price (-rangeCost s) q)
    (move : Price (u₃ s) (q-p)) (near : Price (680*E s) (w-z))
    (res : Price (950*E s) (val z q)) :
    Price (-2*rangeCost s) (slope p w) ∧
      Price (670*E s) (slope q z - slope p w) ∧
      Price (940*E s) (val w q + 2*slope p w*(w-z)) := by
  have h : Price (670*E s) (slope q z - slope p w) := by
    dprice s.weight_pos [hz, hq, move, near]
  refine ⟨by dprice s.weight_pos [hz, hq, move, near], h, ?_⟩
  have eq : val w q + 2*slope p w*(w-z) =
      val z q + q.1.q * (w-z)^2 - 2 * (slope q z - slope p w) * (w-z) := by
    rw [shift q z w]
    karith
  rw [eq]
  dprice s.weight_pos [hq, near, res, h]

private theorem slope_patch {z w a b : K} {d : Tri}
    (hz : Price (-rangeCost s) z) (near : Price (680*E s) (w-z))
    (ha : Price (-2*rangeCost s) a) (mv : Price (670*E s) (b-a))
    (hd : Price (-(h₃ s)) d) :
    Price (600*E s) (b * val z d - a * val w d) := by
  simp only [val_eq]
  dprice s.weight_pos [hz, near, ha, mv, hd]

namespace Library

variable {L : Library m}

theorem cross (g : L.Valid s) (ry : Ready s y)
    (pass : (L.double s x).Pass false (u₃ s) (h₃ s) x y) :
    L.Cross s y := by
  intro i j z hz low sl ri rj d td pd
  obtain ⟨a, near⟩ := near_root hz (g.price ry i) (poly_diff pass.close i) low sl ri
  let w := zeroAt s a (L.poly x i)
  let p := L.poly x
  let q := L.poly y
  obtain ⟨si, mi, vi⟩ := match_price hz (g.price ry i) (poly_diff pass.close i) near ri
  obtain ⟨sj, mj, vj⟩ := match_price hz (g.price ry j) (poly_diff pass.close j) near rj
  have hi : High (u₃ s + 7*h₃ s) (shear w (p i) (p j) (q i) (q j)) := by
    have eq : shear w (p i) (p j) (q i) (q j) =
        slope (p i) w * (val w (q j) + 2*slope (p j) w*(w-z)) -
        slope (p j) w * (val w (q i) + 2*slope (p i) w*(w-z)) := by unfold shear; karith
    rw [eq]
    exact ((si.mul vj).sub (sj.mul vi)).high (by eprice [s.weight_pos])
  have test : High (h₃ s) (shear w (p i) (p j) (L.variation i d) (L.variation j d)) := by
    apply not_low_iff.mp
    intro lo
    apply pass.low ((i, j), a) pass.close td pd lo
    simp only [double, check, ←shear_add]
    exact hi
  have dif : High (h₃ s)
      (shear z (q i) (q j) (L.variation i d) (L.variation j d) -
        shear w (p i) (p j) (L.variation i d) (L.variation j d)) := by
    rw [shear, shear, sub_sub_sub_comm]
    exact ((slope_patch hz near si mi (variation_price pd j)).sub
      (slope_patch hz near sj mj (variation_price pd i))).high (by eprice [s.weight_pos])
  change High _ (shear z (q i) (q j) (L.variation i d) (L.variation j d))
  zprice [test, dif]

/-! ## Four planks then final tuning -/

private theorem terminal (r : Ready s y) {f} (j : m.Job s y f) :
    Ready s (m.chart s f) ∧ Price (u₃ s + 20*h₃ s) (rack (m.chart s f) - rack y) := by
  have b := r.toBench.move j.lifts_chart j.nearby
  have fa := r.fastened.move r.c r.toBench b
    (fun i => (j.near i).mono (by eprice [s.weight_pos]))
  refine ⟨⟨r.toUsable, b, fa, r.κ, r.c⟩, fun i =>
    Price.pair ((j.near i).mono (by eprice [s.weight_pos])) ?_⟩
  exact ((b.leg i).cone_lip (r.leg i) (j.near i)).mono (by eprice [s.weight_pos])

/-- Given the quadratic tests, return a ledger such that at any job at it
the library satisfies the sieve. -/
theorem Valid.ledger [GenericTheory] (g : L.Valid s) (r : Staged s x) :
    ∃ y, m.Ledger s x y ∧ ∀ f, m.Job s y f →
      Ready s (m.chart s f) ∧ L.Sieve s (m.chart s f) := by
  obtain ⟨a, ra, ha, p⟩ := (Pitch.good r.toReady).force r (budget₀ s)
  obtain ⟨b, rb, hb, q⟩ :=
    (g.central_good ra.toReady (h := h₁ s) (by eprice [s.weight_pos])).force ra (budget₁ s)
  obtain ⟨c, rc, hc, u⟩ :=
    (g.central_good rb.toReady (h := h₂ s) (by eprice [s.weight_pos])).force rb (budget₂ s)
  obtain ⟨y, ry, hy, v⟩ := (g.double_good rc.toReady).force rc (budget₃ s)
  have ledger := ry.ledger (((hy.mono (budget₃ s).small).sub_trans
    (hc.mono (budget₂ s).small)).sub_trans ((hb.mono (budget₁ s).small).sub_trans
    (ha.mono (budget₀ s).small)))
  refine ⟨y, ledger, fun f j => ?_⟩
  obtain ⟨ry, near⟩ := terminal ry.toReady j
  have pv := v _ near
  have pu := u _ (pv.close.mono (by eprice [s.weight_pos]))
  have pq := q _ (pu.close.mono (by eprice [s.weight_pos]))
  have pp := p _ (pq.close.mono (by eprice [s.weight_pos]))
  exact ⟨ry, fun _ _ => Pitch.separated r.toReady pp,
    critical g ry (by eprice [s.weight_pos]) (budget₁ s).slack pq,
    critical g ry (by eprice [s.weight_pos]) (budget₂ s).slack pu,
    cross g ry pv⟩

end Library

end Gap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab
