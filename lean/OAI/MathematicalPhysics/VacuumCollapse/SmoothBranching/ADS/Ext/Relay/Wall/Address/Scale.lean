module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address.Print
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.ExteriorBaseRGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Scale calculus in the trench

Some first-order cloud calculus to facilitate calibration of the
conduit quantities. We work here with two notions of size.

1. The price on K (e.g. a price disc of analyticity).
2. A size in p, as p goes to zero on the cloud. For example
   `x ≺ᶜ 1` says that x is infinitesimal. Recall p can be real
   in each zoom; we can have `ExactPrice 0 p` despite `p ≺ᶜ 1`.

We'll estimate some quantities to infinitesimal errors through one
derivative, in other words estimate jets. As usual with a cloud
argument this will yield estimates for all sufficiently small p.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.Cloud.RGrow KArith KArith.Vector

open Ultra ZoomCalc
open Pole ZoomCalc.Cart ZoomCalc.BigZ AxK
open Set

open Filter ZoomCalc.Cloud
attribute [-instance] SmoothBranching.ADS.Block.zoom

variable [Overcast]

/-- Infinitely close bounded quantities. -/
structure Near (x y : HK) : Prop where
  left : x ≲ᶜ 1
  tiny : x - y ≺ᶜ 1

namespace Near
variable {x y z w : HK}

theorem same (h : x ≲ᶜ 1) : Near x x := ⟨h, by rgrow []⟩
theorem right (h : Near x y) : y ≲ᶜ 1 := by rgrow [h.left, h.tiny]
theorem symm (h : Near x y) : Near y x := ⟨h.right, by rgrow [h.tiny]⟩

theorem trans (h : Near x y) (g : Near y z) : Near x z :=
  ⟨h.left, by rgrow [h.tiny, g.tiny]⟩

theorem of_eq (h : x ≲ᶜ 1) (e : Fell (x = y)) : Near x y := ⟨h, by rgrow [e]⟩

theorem fix (h : Near x y) (l : Fell (x = z)) (r : Fell (y = w)) : Near z w :=
  (of_eq h.left l).symm.trans (h.trans (of_eq h.right r))

theorem zero (h : x ≺ᶜ 1) : Near x 0 := ⟨by rgrow [h], by rgrow [h]⟩

theorem small (h : Near x 0) : x ≺ᶜ 1 := by simpa using h.tiny

theorem neg (h : Near x y) : Near (-x) (-y) :=
  ⟨by rgrow [h.left], by rgrow [h.tiny]⟩

theorem add (h : Near x y) (g : Near z w) : Near (x + z) (y + w) :=
  ⟨by rgrow [h.left, g.left], by rgrow [h.tiny, g.tiny]⟩

theorem mul (h : Near x y) (g : Near z w) : Near (x * z) (y * w) := by
  refine ⟨by rgrow [h.left, g.left], ?_⟩
  have e : Fell (x * z - y * w = (x - y) * z + y * (z - w)) := Fell.of_forall fun {_} => by ring
  rgrow [h.tiny, g.tiny, h.right, g.left, e]

theorem regular (h : Near x y) (r : 1 ≲ᶜ y) : 1 ≲ᶜ x := by rgrow [h.tiny, r]

theorem nz (r : 1 ≲ᶜ y) : Fell (y ≠ 0) := by rgrow [r]

theorem inv (h : Near x y) (r : 1 ≲ᶜ y) : Near x⁻¹ y⁻¹ := by
  have q := h.regular r
  have e : Fell (x⁻¹ - y⁻¹ = -(x - y) / (x * y)) :=
    ((nz q).and (nz r)).mono fun ⟨_, _⟩ => by field_simp; ring
  exact ⟨by rgrow [q], by rgrow [q, r, e, h.tiny]⟩

theorem div (h : Near x y) (g : Near z w) (r : 1 ≲ᶜ w) : Near (x / z) (y / w) := by
  simpa only [div_eq_mul_inv] using h.mul (g.inv r)

theorem pos (h : Near x y) (r : 1 ≲ᶜ y) (p : Fell (0 < y)) :
    Fell (0 < x) := by rgrow [r, p, h.tiny]

theorem sqrt (h : Near x y) (r : 1 ≲ᶜ y) (p : Fell (0 < y)) :
    Near (K.sqrt x) (K.sqrt y) := by
  refine ⟨by rgrow [h.left], ?_⟩
  have q : 1 ≲ᶜ K.sqrt x + K.sqrt y := by rgrow [r, p]
  have e : Fell ((K.sqrt x - K.sqrt y) * (K.sqrt x + K.sqrt y) = x - y) :=
    ((h.pos r p).and p).mono fun ⟨a, b⟩ => by
      karith [K.sq_sqrt a.le, K.sq_sqrt b.le]
  rgrow [e, q, h.tiny]

end Near

/-- Site and probe for first order calibration. -/
structure Probe where
  b : [Drop] → Pt K
  v : [Drop] → Pt K

abbrev FieldFn := [Drop] → Pt K → K

abbrev Probe.rate (t : Probe) (f : FieldFn) : HK := difZ f t.b t.v

/-- Two quantities that agree to first order up to infinitesimals. -/
structure Twin (t : Probe) (f g : FieldFn) : Prop where
  dl : Fell (HasDifZ f t.b t.v (t.rate f))
  dr : Fell (HasDifZ g t.b t.v (t.rate g))
  val : Near (f t.b) (g t.b)
  rate : Near (t.rate f) (t.rate g)

namespace Twin
variable {t : Probe} {f g i j : FieldFn} {x y : HK}

theorem make
    (l : Fell (HasDifZ f t.b t.v x))
    (r : Fell (HasDifZ g t.b t.v y))
    (v : Near (f t.b) (g t.b)) (d : Near x y) :
    Twin t f g :=
  ⟨l.mono fun a => a.congr_value a.difZ.symm,
    r.mono fun a => a.congr_value a.difZ.symm,
    v, d.fix (l.mono fun a => a.difZ.symm) (r.mono fun a => a.difZ.symm)⟩

theorem same
    (l : Fell (HasDifZ f t.b t.v x))
    (v : f t.b ≲ᶜ 1) (d : x ≲ᶜ 1) : Twin t f f :=
  make l l (.same v) (.same d)

theorem symm (h : Twin t f g) : Twin t g f :=
  ⟨h.dr, h.dl, h.val.symm, h.rate.symm⟩

theorem trans (h : Twin t f g) (k : Twin t g j) : Twin t f j :=
  ⟨h.dl, k.dr, h.val.trans k.val, h.rate.trans k.rate⟩

theorem left (h : Twin t f g) : Twin t f f := h.trans h.symm
theorem right (h : Twin t f g) : Twin t g g := h.symm.left

theorem near (t : Probe) (h : Near x y) : Twin t (fun _ => x) (fun _ => y) :=
  make (Fell.of_forall fun {_} => .const _)
    (Fell.of_forall fun {_} => .const _) h (.same (by rgrow []))

theorem plain (t : Probe) (x : HK) (h : x ≲ᶜ 1) : Twin t (fun _ => x) (fun _ => x) :=
  near t (.same h)

theorem zero (t : Probe) : Twin t (fun _ => 0) (fun _ => 0) :=
  plain _ 0 (by rgrow [])

theorem one (t : Probe) : Twin t (fun _ => 1) (fun _ => 1) :=
  plain _ 1 (by rgrow [])

theorem little
    (l : Fell (HasDifZ f t.b t.v x))
    (v : f t.b ≺ᶜ 1) (d : x ≺ᶜ 1) : Twin t f (fun _ => 0) :=
  make l (Fell.of_forall fun {_} => .const _) (.zero v) (.zero d)

theorem changeLeft (h : Twin t f g) (l : Fell (f =ᶠ[nhdsZ t.b] i)) :
    Twin t i g :=
  make ((h.dl.and l).mono fun a => a.1.congr a.2) h.dr
    (h.val.fix (l.mono fun a => eq_of_eventuallyEq_nhdsZ a) (.of_forall fun {_} => rfl)) h.rate

theorem changeRight (h : Twin t f g) (r : Fell (g =ᶠ[nhdsZ t.b] j)) :
    Twin t f j := (h.symm.changeLeft r).symm

theorem turnLeft (h : Twin t f g) (l : Fell (∀ x, f x = i x)) :
    Twin t i g := h.changeLeft (l.mono fun a => Eventually.of_forall a)

theorem turnRight (h : Twin t f g) (r : Fell (∀ x, g x = j x)) :
    Twin t f j := (h.symm.turnLeft r).symm

theorem fix (h : Twin t f g)
    (l : Fell (∀ x, f x = i x)) (r : Fell (∀ x, g x = j x)) :
    Twin t i j := (h.turnLeft l).turnRight r

theorem neg (h : Twin t f g) :
    Twin t (fun x => -f x) (fun x => -g x) :=
  make (h.dl.mono fun a => a.neg) (h.dr.mono fun a => a.neg) h.val.neg h.rate.neg

theorem add (h : Twin t f g) (k : Twin t i j) :
    Twin t (fun x => f x + i x) (fun x => g x + j x) :=
  make ((h.dl.and k.dl).mono fun ⟨a, b⟩ => a.add b)
    ((h.dr.and k.dr).mono fun ⟨a, b⟩ => a.add b) (h.val.add k.val) (h.rate.add k.rate)

theorem sub (h : Twin t f g) (k : Twin t i j) :
    Twin t (fun x => f x - i x) (fun x => g x - j x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Twin t f g) (k : Twin t i j) :
    Twin t (fun x => f x * i x) (fun x => g x * j x) :=
  make ((h.dl.and k.dl).mono fun ⟨a, b⟩ => a.mul b)
    ((h.dr.and k.dr).mono fun ⟨a, b⟩ => a.mul b) (h.val.mul k.val)
    ((h.rate.mul k.val).add (h.val.mul k.rate))

theorem sq (h : Twin t f g) :
    Twin t (fun x => f x ^ 2) (fun x => g x ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem inv (h : Twin t f g) (r : 1 ≲ᶜ g t.b) :
    Twin t (fun x => (f x)⁻¹) (fun x => (g x)⁻¹) :=
  make ((h.dl.and (Near.nz (h.val.regular r))).mono fun ⟨a, b⟩ => a.inv b)
    ((h.dr.and (Near.nz r)).mono fun ⟨a, b⟩ => a.inv b) (h.val.inv r)
    (h.rate.neg.div h.sq.val (by rgrow [r]))

theorem div (h : Twin t f g) (k : Twin t i j) (r : 1 ≲ᶜ j t.b) :
    Twin t (fun x => f x / i x) (fun x => g x / j x) := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv r)

theorem sqrt [ElemTheory] (h : Twin t f g) (r : 1 ≲ᶜ g t.b)
    (p : Fell (0 < g t.b)) :
    Twin t (fun x => K.sqrt (f x)) (fun x => K.sqrt (g x)) :=
  make ((h.dl.and (h.val.pos r p)).mono fun ⟨a, b⟩ => a.sqrt b)
    ((h.dr.and p).mono fun ⟨a, b⟩ => a.sqrt b) (h.val.sqrt r p)
    (h.rate.div ((Near.same (by rgrow [])).mul (h.val.sqrt r p)) (by rgrow [r, p]))

end Twin

/-! ## Vectorization -/

abbrev TupleFn (n : ℕ) := [Drop] → Pt K → Fin n → K

/-- Matching jets in components. -/
def Match (t : Probe) {n} (f g : TupleFn n) : Prop :=
  ∀ i : Fin n, Twin t (fun x => f x i) (fun x => g x i)

namespace Match
variable {n : ℕ} {t : Probe} {f g i j : TupleFn n} {a b : FieldFn}

theorem left (h : Match t f g) : Match t f f := fun k => (h k).left
theorem right (h : Match t f g) : Match t g g := fun k => (h k).right
theorem symm (h : Match t f g) : Match t g f := fun k => (h k).symm
theorem trans (h : Match t f g) (v : Match t g j) : Match t f j :=
  fun k => (h k).trans (v k)

theorem changeLeft (h : Match t f g) (l : Fell (f =ᶠ[nhdsZ t.b] i)) :
    Match t i g :=
  fun k => (h k).changeLeft (l.mono fun e => e.mono fun _ he => congrFun he k)

theorem changeRight (h : Match t f g) (r : Fell (g =ᶠ[nhdsZ t.b] j)) :
    Match t f j := (h.symm.changeLeft r).symm

theorem turnLeft (h : Match t f g) (l : Fell (∀ x, f x = i x)) :
    Match t i g := h.changeLeft (l.mono fun v => Eventually.of_forall v)

theorem turnRight (h : Match t f g) (r : Fell (∀ x, g x = j x)) :
    Match t f j := (h.symm.turnLeft r).symm

theorem fix (h : Match t f g)
    (l : Fell (∀ x, f x = i x)) (r : Fell (∀ x, g x = j x)) :
    Match t i j := (h.turnLeft l).turnRight r

theorem neg (h : Match t f g) :
    Match t (fun x => -f x) (fun x => -g x) := fun k => (h k).neg

theorem zero (t : Probe) : Match (n := n) t (fun _ => 0) (fun _ => 0) :=
  fun _ => Twin.zero _

theorem add (h : Match t f g) (v : Match t i j) :
    Match t (fun x => f x + i x) (fun x => g x + j x) :=
  fun k => (h k).add (v k)

theorem sub (h : Match t f g) (v : Match t i j) :
    Match t (fun x => f x - i x) (fun x => g x - j x) :=
  fun k => (h k).sub (v k)

theorem smul (h : Match t f g) (c : Twin t a b) :
    Match t (fun x => a x • f x) (fun x => b x • g x) :=
  fun k => c.mul (h k)

theorem dot (h : Match t f g) (v : Match t i j) :
    Twin t (fun x => f x ⬝ᵥ i x) (fun x => g x ⬝ᵥ j x) := by
  suffices l : ∀ s : Finset (Fin n),
      Twin t (fun x => ∑ k ∈ s, f x k * i x k) (fun x => ∑ k ∈ s, g x k * j x k) from l _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Twin.zero t
  | @insert k s e ih => simpa only [Finset.sum_insert e] using ((h k).mul (v k)).add ih

theorem rotate {f g : TupleFn 2} (h : Match t f g) :
    Match t (fun x => J (f x)) (fun x => J (g x)) := by
  intro k
  fin_cases k
  · exact (h 1).neg
  · exact h 0

theorem build {f g : TupleFn 2} {c d : FieldFn}
    (h : Twin t a b) (v : Twin t c d) (w : Match t f g) :
    Match t (fun x => put (a x) (c x) (f x)) (fun x => put (b x) (d x) (g x)) := by
  intro k
  fin_cases k
  · exact h
  · exact v
  · exact w 0
  · exact w 1

theorem cofactor {f g i j s r : TupleFn 4}
    (h : Match t f g) (v : Match t i j) (w : Match t s r) :
    Match t (fun x => cofactor (f x) (i x) (s x)) (fun x => cofactor (g x) (j x) (r x)) := by
  have e (a b c : Fin 4) : Twin t (fun x => minor a b c (f x) (i x) (s x))
      (fun x => minor a b c (g x) (j x) (r x)) :=
    let q n m k := (h n).mul (((v m).mul (w k)).sub ((v k).mul (w m)))
    ((q a b c).add (q b c a)).add (q c a b)
  intro k
  fin_cases k
  · exact e 1 2 3
  · exact (e 0 2 3).neg
  · exact e 0 1 3
  · exact (e 0 1 2).neg

end Match

/-! ## Extraction -/

/-- Through one derivative along the tip direction. -/
def Sharp [Zoom] {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
    (f g : Pt K → V) (b v : Pt K) (d : K) : Prop :=
  size (f b - g b) ≤ d ∧ size (difZ f b v - difZ g b v) ≤ d

omit [Overcast] in
theorem finite_fell {I : Type} [Finite I] {P : [Drop] → I → Prop}
    (h : ∀ i, Fell (P i)) : Fell (∀ i, P i) := eventually_all.mpr h

theorem Twin.sharp [GenericTheory] {t : Probe} {f g : FieldFn}
    (h : Twin t f g) :
    Fell (Sharp f g t.b t.v 1e-6) := by
  simp only [Sharp, size_k]
  rgrow [h.val.tiny, h.rate.tiny]

theorem Match.dif {t : Probe} {n} {f g : TupleFn n} (h : Match t f g) :
    Fell (HasDifZ f t.b t.v (fun i => t.rate (fun x => f x i))) := by
  simp only [hasDifZ_pi_iff]
  exact finite_fell fun i => (h i).dl

theorem Match.sharp [GenericTheory] {t : Probe} {n} {f g : TupleFn n} (h : Match t f g) :
    Fell (Sharp f g t.b t.v 1e-6) := by
  have e : Fell (∀ i, Sharp (fun x => f x i) (fun x => g x i) t.b t.v 1e-6) :=
    finite_fell fun i => (h i).sharp
  simp only [Sharp, size_k] at e
  refine (h.dif.and (h.symm.dif.and e)).mono ?_
  rintro _ ⟨l, r, b⟩
  rw [Sharp, l.difZ, r.difZ]
  exact ⟨size_vector_le (by norm_num) (fun i => (b i).1),
    size_vector_le (by norm_num) (fun i => (b i).2)⟩

theorem Twin.loose [GenericTheory] {t : Probe} {f g : FieldFn} (h : Twin t f g)
    {p : HK} (pos : Fell (0 < p)) (tiny : p ≺ᶜ 1) :
    Fell (size (f t.b) ≤ p⁻¹ ∧ size (t.rate f) ≤ p⁻¹) := by
  simp only [size_k]
  rgrow [h.val.left, h.rate.left, pos, tiny]

theorem Match.loose [GenericTheory] {t : Probe} {n} {f g : TupleFn n} (h : Match t f g)
    {p : HK} (pos : Fell (0 < p)) (tiny : p ≺ᶜ 1) :
    Fell (size (f t.b) ≤ p⁻¹ ∧ size (difZ f t.b t.v) ≤ p⁻¹) := by
  have e : Fell (∀ i, size (f t.b i) ≤ p⁻¹ ∧ size (t.rate (fun x => f x i)) ≤ p⁻¹) :=
    finite_fell fun i => (h i).loose pos tiny
  simp only [size_k] at e
  refine (h.dif.and (pos.and e)).mono ?_
  rintro _ ⟨l, r, b⟩
  rw [l.difZ]
  exact ⟨size_vector_le (by positivity) (fun i => (b i).1),
    size_vector_le (by positivity) (fun i => (b i).2)⟩

/-! ## Trigonometry near zero -/
omit [Overcast] in
private theorem sin_close [Zoom] {x : K} (h : |x| < 1) :
    |x.sin - x| ≤ |x| ^ 3 := by
  have r := Reads.rep x
  apply (r.sin.sub r).abs.le (r.abs.pow _)
  refine (r.abs.ev_lt .one h).mono fun hx => ?_
  let y := rep x
  apply (abs_sub_le (Real.sin y) (y - y ^ 3 / 6) y).trans
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_div, abs_pow]
  have f : |y| ^ 5 ≤ |y| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) hx.le (by decide)
  norm_num
  linarith [Real.sin_bound hx.le, pow_nonneg (abs_nonneg y) 5]

theorem short {x : HK} (h : x ≺ᶜ 1) : Fell (|x| < 1) := by rgrow [h]

theorem cos_near {x : HK} (h : x ≺ᶜ 1) : Near (K.cos x) 1 := by
  have e : Fell (|K.cos x - 1| ≤ |x|) := .of_forall fun {_} => by
    simpa using K.abs_cos_sub_cos_le x 0
  exact ⟨by rgrow [], by rgrow [e, h]⟩

theorem sin_near {p x : HK} (h : p ≺ᶜ 1) (g : x ≲ᶜ p) :
    Near (K.sin x / p) (x / p) := by
  have e : Fell (|K.sin x - x| ≤ |x| ^ 3) :=
    (short (g.trans_strict h)).mono fun v => sin_close v
  have d : K.sin x / p - x / p ≺ᶜ 1 := by
    simp only [← sub_div]
    rgrow [h, g, e]
  exact ⟨by rgrow [g, d], d⟩

theorem exp_ok {x : HK} (h : x ≺ᶜ 1) : Fell (ExpOK x) :=
  (short h).mono fun v => (ExpOK.real 1).of_le (by simpa using (abs_lt.mp v).2.le)

theorem exp_gap {x : HK} (h : x ≺ᶜ 1) : K.exp x - 1 ≲ᶜ x := by
  have r : Fell (|K.exp x - 1| ≤ 2 * |x|) :=
    ((short h).and (exp_ok h)).mono fun v => by
      have e := Reads.rep x
      apply ((e.exp v.2).sub .one).abs.le ((Reads.ofNat 2).mul e.abs)
      exact (e.abs.ev_lt .one v.1).mono fun a => Real.abs_exp_sub_one_le a.le
  rgrow [r]

theorem sh_small {x : HK} (h : x ≺ᶜ 1) : Ops.sh x ≲ᶜ x := by
  change (K.exp x - K.exp (-x)) / 2 ≲ᶜ x
  rgrow [exp_gap h, exp_gap (x := -x) (by rgrow [h])]

omit [Overcast] in
theorem div_jet [Zoom] {b v : Pt K} {f : Pt K → K} {d : K}
    (h : HasDifZ f b v d) (p : K) : HasDifZ (fun x => f x / p) b v (d / p) := by
  simpa [div_eq_mul_inv] using h.mul (.const p⁻¹)

/-- An angle controlled by a small parameter, with derivative. -/
structure Angle (t : Probe) (p : HK) (f : FieldFn) (d : HK) : Prop where
  tiny : p ≺ᶜ 1
  val : f t.b ≲ᶜ p
  rate : d ≲ᶜ p
  jet : Fell (HasDifZ f t.b t.v d)

namespace Angle
variable {t : Probe} {p d : HK} {f : FieldFn} (h : Angle t p f d)
include h

theorem small : f t.b ≺ᶜ 1 := h.val.trans_strict h.tiny
theorem slow : d ≺ᶜ 1 := h.rate.trans_strict h.tiny

theorem neg : Angle t p (fun x => -f x) (-d) :=
  ⟨h.tiny, by rgrow [h.val], by rgrow [h.rate], h.jet.mono fun a => a.neg⟩

variable [ElemTheory]

theorem scaled : Twin t (fun x => K.sin (f x) / p) (fun x => f x / p) := by
  refine Twin.make (h.jet.mono fun a => div_jet a.sin p) (h.jet.mono fun a => div_jet a p)
    (sin_near h.tiny h.val) ?_
  have e := (cos_near h.small).mul (Near.same (x := d / p) (by rgrow [h.rate]))
  simpa only [one_mul, ← mul_div_assoc] using e

theorem cos : Twin t (fun x => K.cos (f x)) (fun _ => 1) :=
  Twin.make (h.jet.mono fun a => a.cos) (.of_forall fun {_} => .const _)
    (cos_near h.small) (.zero (by rgrow [h.slow]))

theorem sin : Twin t (fun x => K.sin (f x)) (fun _ => 0) := by
  refine Twin.little (h.jet.mono fun a => a.sin) ?_ (by rgrow [h.slow])
  have e : Fell (|K.sin (f t.b)| ≤ |f t.b|) := .of_forall fun {_} => by
    simpa using K.abs_sin_sub_sin_le (f t.b) 0
  rgrow [e, h.small]

theorem exp : Twin t (fun x => K.exp (f x)) (fun _ => 1) := by
  have e := (exp_gap h.small).trans_strict h.small
  exact Twin.make ((h.jet.and (exp_ok h.small)).mono fun a => a.1.exp a.2)
    (.of_forall fun {_} => .const _) ⟨by rgrow [e], e⟩ (.zero (by rgrow [e, h.slow]))

theorem sh : Twin t (fun x => Ops.sh (f x)) (fun _ => 0) :=
  ((h.exp.sub h.neg.exp).div (.plain _ 2 (by rgrow [])) (by rgrow [])).turnRight
    (.of_forall fun {_} _ => by ring)

theorem ch : Twin t (fun x => Ops.ch (f x)) (fun _ => 1) :=
  ((h.exp.add h.neg.exp).div (.plain _ 2 (by rgrow [])) (by rgrow [])).turnRight
    (.of_forall fun {_} _ => by ring)

end Angle

/-! ## Meridian estimates -/

structure Dust (p : HK) : Prop where
  fine : Fell (Fine p)
  tiny : p ≺ᶜ 1

variable {p x y₁ : HK} {t : Probe}
abbrev Side := [Drop] → Copy

theorem Dust.pos (h : Dust p) : Fell (0 < p) := h.fine.mono fun e => e.pos

theorem sign_abs (w : Side) : Fell (|(w.sign : K)| = 1) := by
  apply Fell.of_forall
  intro
  unfold Copy.sign
  split <;> simp

theorem sign_twin (t : Probe) (w : Side) :
    Twin t (fun _ => w.sign) (fun _ => w.sign) :=
  Twin.plain _ _ (by rgrow [sign_abs w])

theorem Dust.zero (h : Dust p) (t : Probe) : Twin t (fun _ => p) (fun _ => 0) :=
  Twin.near _ (.zero h.tiny)

theorem Dust.root (h : Dust p) (t : Probe) :
    Twin t (fun _ => K.sqrt p) (fun _ => 0) :=
  Twin.near _ (.zero (by rgrow [h.tiny]))

theorem Dust.low_near (h : Dust p) (w : Side) : Near (low p w / p) 0.25 := by
  have g : Fell (low p w / p - 0.25 = p ^ 17 ∨ low p w / p - 0.25 = 0) :=
    h.pos.mono fun e => by
      unfold low
      split
      · left; field_simp; ring
      · right; field_simp; ring
  have s : low p w / p - 0.25 ≺ᶜ 1 := by rgrow [h.tiny, g]
  exact ⟨by rgrow [s], s⟩

theorem Angle.radial_speed [ElemTheory] {a r : FieldFn}
    (ha : Angle t p a x) (hr : Angle t p r y₁) (hp : Dust p) (w : Side) :
    Twin t (fun z => radialDot p w (a z) (r z)) (fun _ => 0.0001) := by
  have v : Twin t (fun z => vel p (a z)) (fun _ => 0.0001) := by
    apply ((Twin.plain t 0.0001 (by rgrow [])).sub
      (ha.scaled.right.mul (hp.root t))).fix
    · refine hp.pos.mono fun e z => ?_
      unfold vel
      change _ = 0.0001 - a z / K.sqrt p
      have g := K.sqrt_pos.mpr e
      rw [show a z / p * K.sqrt p = a z / K.sqrt p from by
        field_simp
        rw [K.sq_sqrt e.le]]
    · exact .of_forall fun {_} _ => by ring
  have s : Fell (Wall.tip p w = 0.116 - p ^ 10 ∨ Wall.tip p w = 0.116 - 0) :=
    .of_forall fun {_} => by unfold Wall.tip; split <;> simp
  exact ((((Twin.plain t (Wall.tip p w) (by rgrow [s, hp.tiny])).sub
    ((sign_twin t w).mul ha.sin)).mul hr.sh).add (v.mul hr.ch)).turnRight
      (.of_forall fun {_} _ => by ring)

structure Meridian (p a r : HK) : Prop where
  dust : Dust p
  aperture : a ≐ᶜ p
  time : r ≺ᶜ p

theorem Dust.angle (h : Dust p) (hx : x ≲ᶜ p) (t : Probe) :
    Angle t p (fun _ => x) 0 :=
  ⟨h.tiny, hx, by rgrow [], .of_forall fun {_} => .const _⟩

namespace Meridian
variable {a r : HK} (m : Meridian p a r)
include m

theorem sin_aperture : K.sin a ≐ᶜ p := by
  rgrow [m.aperture, m.dust.pos, (sin_near m.dust.tiny m.aperture.1).tiny]

theorem sin_time : K.sin r ≺ᶜ p := by
  rgrow [m.time, m.dust.pos, (sin_near m.dust.tiny (by rgrow [m.time]) (x := r)).tiny]

variable [ElemTheory]

theorem speed (w : Side) : radialDot p w a r ≐ᶜ 1 := by
  let t : Probe := ⟨0, 0⟩
  have hr := m.dust.angle (x := r) (by rgrow [m.time]) t
  have ha := m.dust.angle m.aperture.1 t
  rgrow [(ha.radial_speed hr m.dust w).val.tiny]

theorem slope_small (w : Side) : Wall.slope p w a r ≺ᶜ 1 := by
  change w.sign * K.cos a * (1 - Ops.ch r) - Ops.sh r / K.sqrt p ≺ᶜ 1
  have hr := m.dust.angle (x := r) (by rgrow [m.time]) ⟨0, 0⟩
  have e : 1 - Ops.ch r ≺ᶜ 1 := by rgrow [hr.ch.val.tiny]
  have g : Ops.sh r / K.sqrt p ≺ᶜ 1 := by
    rgrow [sh_small hr.small, m.time, m.dust.tiny, m.dust.pos]
  rgrow [e, g, sign_abs w]

theorem det (w : Side) : meridianDet p w a r ≐ᶜ p := by
  change K.sin a * K.cos r * radialDot p w a r -
    K.cos a * K.sin r * Wall.slope p w a r ≐ᶜ p
  have hr := m.dust.angle (x := r) (by rgrow [m.time]) ⟨0, 0⟩
  rgrow [m.sin_aperture, hr.cos.val.tiny, m.speed w, m.sin_time, m.slope_small w]

end Meridian

/-! ## The projected motion

To compute the heading we use identities eliminating longitude; then
there is no need to control its derivative particularly well.
-/

section
omit [Overcast]
variable [Zoom]

theorem dot_turn (x y : V2 K) :
    (x ⬝ᵥ y) • x + (J x ⬝ᵥ y) • J x = (x ⬝ᵥ x) • y := by
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, J] <;> ring

variable (p : K) (w : Copy) (ϕ a r : K)

def patch : V2 K := p⁻¹ • flat (unit w ϕ a r)

theorem patch_sq : patch p w ϕ a r ⬝ᵥ patch p w ϕ a r =
    (a.sin / p) ^ 2 + (a.cos * (r.sin / p)) ^ 2 := by
  rw [patch, smul_dotProduct, dotProduct_smul, eq_sub_iff_add_eq.mpr (dot_flat _ _).symm,
    unit_unit, unit_last, smul_eq_mul, smul_eq_mul]
  change _ * (_ * (1 - a.cos * r.cos * (a.cos * r.cos))) = _
  linear_combination -(p⁻¹) ^ 2 * K.sin_sq_add_cos_sq a -
    (p⁻¹) ^ 2 * a.cos ^ 2 * K.sin_sq_add_cos_sq r

theorem patch_dot :
    let v := patch p w ϕ a r
    (a.cos ^ 2 * r.cos * (r.sin / p)) • v - (w.sign * (a.sin / p)) • J v =
      (v ⬝ᵥ v) • flat (unitDot w ϕ a r) := by
  dsimp only
  have e : patch p w ϕ a r ⬝ᵥ flat (unitDot w ϕ a r) =
      a.cos ^ 2 * r.cos * (r.sin / p) := by
    rw [patch, smul_dotProduct, eq_sub_iff_add_eq.mpr (dot_flat _ _).symm, unit_unitDot,
      unit_last, unitDot_last, smul_eq_mul]
    change _ * (_ - a.cos * r.cos * (-(a.cos * r.sin))) = _
    ring
  have g : J (patch p w ϕ a r) ⬝ᵥ flat (unitDot w ϕ a r) = -(w.sign * (a.sin / p)) := by
    rw [patch, J_smul, smul_dotProduct, dotProduct_comm, smul_eq_mul]
    change _ * (flat _ ⬝ᵥ flat (spin (unit w ϕ a r))) = _
    rw [eq_sub_iff_add_eq.mpr (dot_flat _ _).symm, unitDot_spin]
    change _ * (-(w.sign * a.sin) - _ * 0) = _
    ring
  rw [← dot_turn, e, g, neg_smul, sub_eq_add_neg]

end

structure Pad (t : Probe) : Prop where
  at_yard : Fell (t.b ∈ yard)
  direction : Fell (size t.v ≤ 1)

namespace Pad
variable (h : Pad t)
include h

theorem bounds : Fell (0.14 ≤ a t.b ∧ a t.b ≤ 0.73) :=
  h.at_yard.mono fun e => e.2

theorem pos : Fell (0 < a t.b) := by rgrow [h.bounds]
theorem regular : 1 ≲ᶜ a t.b := by rgrow [h.bounds]

theorem dot_live : Fell (0 < y t.b ⬝ᵥ y t.b) ∧ 1 ≲ᶜ y t.b ⬝ᵥ y t.b := by
  have e : Fell (a t.b ^ 2 = y t.b ⬝ᵥ y t.b) := .of_forall fun {_} => norm_sq _
  rgrow [e, h.bounds]

variable [GenericTheory]

theorem xy_match : Match t y y := by
  intro i
  have u : Fell (|(y t.b) i| ≤ 1) := h.at_yard.mono fun e =>
    (norm_coord _ _).trans (e.2.2.trans (by norm_num))
  have v : Fell (|(y t.v) i| ≤ 1) := h.direction.mono fun e =>
    by simpa only [size_k] using ((size_apply_le _ i).trans (y_le _)).trans e
  refine Twin.same ?_ (by rgrow [u]) (show y t.v i ≲ᶜ 1 from by rgrow [v])
  apply Fell.of_forall
  intro
  have idf : HasDifZ (fun x => x) t.b t.v t.v := HasDifZ.id
  fin_cases i
  · exact idf.apply 2
  · exact idf.apply 3

theorem radius [ElemTheory] : Twin t a a :=
  (h.xy_match.dot h.xy_match).sqrt h.dot_live.2 h.dot_live.1

theorem secant [ElemTheory] (d : Dust p) :
    Twin t (fun x => sec p (y x)) (fun _ => 1) := by
  have g : Match t (fun x => p • y x) (fun _ => 0) := by
    simpa using h.xy_match.smul (d.zero t)
  have e : Twin t (fun x => 1 + (p • y x) ⬝ᵥ (p • y x)) (fun _ => 1) := by
    simpa using (Twin.one t).add (g.dot g)
  exact (e.sqrt (by rgrow []) (by rgrow [])).turnRight
    (.of_forall fun {_} _ => by simp)

end Pad

def sideAim [Zoom] (w : Copy) (b : Pt K) : V2 K :=
  (-w.sign / a b) • J (y b)

omit [Overcast] in
theorem sideAim_unit [Zoom] (w : Copy) {x : Pt K} (h : a x ≠ 0) :
    sideAim w x ⬝ᵥ sideAim w x = 1 := by
  have s : (w.sign : K) ^ 2 = 1 := by unfold Copy.sign; split <;> norm_num
  have n : a x ^ 2 = y x ⬝ᵥ y x := norm_sq _
  rw [sideAim, smul_dotProduct, dotProduct_smul, J_dot, J_J, dotProduct_neg,
    neg_neg, ← n, smul_eq_mul, smul_eq_mul]
  field_simp
  exact s

omit [Overcast] in
theorem sideAim_fixed [Zoom] (w : Copy) (x : Pt K) :
    (K.sqrt (sideAim w x ⬝ᵥ sideAim w x))⁻¹ • sideAim w x = sideAim w x := by
  by_cases h : a x = 0
  · simp [sideAim, h]
  · rw [sideAim_unit w h]; simp

omit [Overcast] in
theorem patch_live [Zoom] {p a : K} (hp : 0 < p) (w : Copy) (ϕ r : K)
    (g : a ∈ Ioo 0 0.1) :
    patch p w ϕ a r ⬝ᵥ patch p w ϕ a r ≠ 0 := by
  have l := g.1
  have e : a ^ 3 < a := by
    simpa using pow_lt_pow_right_of_lt_one₀ l (g.2.trans (by norm_num)) (by decide : 1 < 3)
  have s : 0 < a.sin := by
    have h := sin_close (show |a| < 1 by rw [abs_of_pos l]; karith [g.2])
    rw [abs_of_pos l] at h
    karith [abs_le.mp h, e]
  rw [patch_sq]
  positivity

abbrev Path := [Drop] → Pt K → Param K

def xyPatch [Zoom] (p : K) (w : Copy) (z : Param K) :=
  patch p w (z.1 0) (z.1 1) z.2

/-- A path through the scaled angular regime. -/
structure Turn (t : Probe) (p : HK) (w : Side) (g : Path) : Prop where
  dust : Dust p
  pad : Pad t
  aperture : ∃ d : HK, Angle t p (fun x => (g x).1 1) d
  range : Fell (∀ᶠ x in nhdsZ t.b, (g x).1 1 ∈ Ioo 0 0.1)
  time : ∃ d : HK, Angle t p (fun x => (g x).2) d
  quick : Twin t (fun x => (g x).2 / p) (fun _ => 0)
  xy_match : Match t (fun x => xyPatch p w (g x)) y

namespace Turn

variable {w : Side} {g : Path} (h : Turn t p w g) [ElemTheory]
include h

theorem sin_time : Twin t (fun x => (g x).2.sin / p) (fun _ => 0) := by
  obtain ⟨_, e⟩ := h.time
  exact e.scaled.trans h.quick

theorem depth : Twin t (fun x => (g x).1 1 / p) a := by
  obtain ⟨_, ea⟩ := h.aperture
  have e : Twin t (fun x => xyPatch p w (g x) ⬝ᵥ xyPatch p w (g x))
      (fun x => ((g x).1 1 / p) ^ 2) := by
    apply (ea.scaled.sq.add (ea.cos.mul h.sin_time).sq).fix
    · exact Fell.of_forall fun {_} x => (patch_sq ..).symm
    · exact Fell.of_forall fun {_} x => by ring
  refine ((e.symm.trans (h.xy_match.dot h.xy_match)).sqrt
    h.pad.dot_live.2 h.pad.dot_live.1).changeLeft ?_
  exact (h.range.and h.dust.pos).mono fun q =>
    q.1.mono fun _ r => K.sqrt_sq (by exact div_nonneg r.1.le q.2.le)

theorem speed :
    Match t (fun x => flat (orbitDot p w (g x)).2.1) (fun x => sideAim w x) := by
  obtain ⟨_, ea⟩ := h.aperture
  obtain ⟨_, er⟩ := h.time
  have u := h.xy_match
  have n := u.dot u
  have d := (sign_twin t w).mul (ea.scaled.trans h.depth)
  have e := ((u.smul ((ea.cos.sq.mul er.cos).mul h.sin_time)).sub
    (u.rotate.smul d)).smul (n.inv h.pad.dot_live.2)
  refine (e.changeLeft ?_).turnRight ?_
  · refine (h.range.and h.dust.pos).mono fun q => q.1.mono ?_
    intro x rx
    dsimp only [xyPatch]
    rw [patch_dot, inv_smul_smul₀ (patch_live q.2 _ _ _ rx)]
    rfl
  · refine .of_forall fun {_} x => ?_
    have r : a x ^2 = y x ⬝ᵥ y x := norm_sq _
    rw [mul_zero, zero_smul, zero_sub, ← neg_smul, smul_smul, sideAim, ← r]
    congr 1
    by_cases z : a x = 0
    · simp [z]
    · field_simp

theorem speed_last :
    Twin t (fun x => (orbitDot p w (g x)).2.1 2) (fun _ => 0) := by
  obtain ⟨_, ea⟩ := h.aperture
  obtain ⟨_, er⟩ := h.time
  exact (ea.cos.mul er.sin).neg.fix
    (.of_forall fun {_} x => (unitDot_last ..).symm) (.of_forall fun {_} _ => by ring)

theorem speed_R :
    Twin t (fun x => (orbitDot p w (g x)).2.2) (fun _ => 0.0001) := by
  obtain ⟨_, ea⟩ := h.aperture
  obtain ⟨_, er⟩ := h.time
  exact ea.radial_speed er h.dust w

end Turn

/-! ## Feeding in the perturbed chart -/

abbrev StateFn := [Drop] → Pt K → State K

abbrev Route := [Drop] → Course K

/-- A chart error which is infinitesimal even relative to d (through
one derivative on the given probe). -/
def Quiet (t : Probe) (f : StateFn) (d : HK) : Prop :=
  ∃ v : [Drop] → State K, Fell (HasDifZ f t.b t.v v) ∧
    size (f t.b) ≺ᶜ d ∧ size v ≺ᶜ d

namespace Quiet
variable {f : StateFn} {d r : HK} (h : Quiet t f d)
include h

theorem test (L : [Drop] → State K → K)
    (jet : ∀ [Drop] (v : State K), HasDifZ f t.b t.v v →
      HasDifZ (fun x => L (f x)) t.b t.v (L v))
    (cheap : ∀ [Drop] (v : State K), |L v| ≤ size v)
    (cost : d ≲ᶜ r) :
    Twin t (fun x => L (f x) / r) (fun _ => 0) := by
  obtain ⟨v, e, s, a⟩ := h
  refine Twin.little (e.mono fun b => div_jet (jet _ b) _) ?_ ?_
  · have q : Fell (|L (f t.b)| ≤ size (f t.b)) := .of_forall fun {_} => cheap _
    rgrow [q, s, cost]
  · have q : Fell (|L v| ≤ size v) := .of_forall fun {_} => cheap _
    rgrow [q, a, cost]

variable [GenericTheory]

theorem date (cost : d ≲ᶜ r) :
    Twin t (fun x => (f x).1 / r) (fun _ => 0) :=
  h.test Prod.fst (fun _ e => e.fst) (fun v => by simpa only [size_k] using size_fst_le v) cost

theorem radial (cost : d ≲ᶜ r) :
    Twin t (fun x => (f x).2.2 / r) (fun _ => 0) :=
  h.test (fun v => v.2.2) (fun _ e => e.snd.snd)
    (fun v => by simpa only [size_k] using (size_snd_le _).trans (size_snd_le v)) cost

theorem unit (cost : d ≲ᶜ r) (i : Fin 3) :
    Twin t (fun x => (f x).2.1 i / r) (fun _ => 0) :=
  h.test (fun v => v.2.1 i) (fun _ e => e.snd.fst.apply i) (fun v => by
    simpa only [size_k] using ((size_apply_le _ i).trans (size_fst_le _)).trans (size_snd_le v))
    cost

theorem xy (cost : d ≲ᶜ r) :
    Match t (fun x => r⁻¹ • flat (f x).2.1) (fun _ => 0) := by
  have a (i : Fin 3) : Twin t (fun x => r⁻¹ * (f x).2.1 i) (fun _ => 0) :=
    (h.unit cost i).turnLeft (.of_forall fun {_} x => by ring)
  intro i
  fin_cases i
  · exact a 0
  · exact a 1

end Quiet

theorem Match.join {f g : TupleFn 4}
    (l : Twin t (fun x => f x 0) (fun x => g x 0))
    (r : Twin t (fun x => f x 1) (fun x => g x 1))
    (m : Match t (fun x => y (f x)) (fun x => y (g x))) :
    Match t f g := by
  intro i
  fin_cases i
  · exact l
  · exact r
  · exact m 0
  · exact m 1

variable [GenericTheory] [ElemTheory]

theorem Quiet.expressed {f : StateFn} {d κ : HK} (h : Quiet t f d)
    (b : Pad t) (hp : Dust p) (cost : d ≲ᶜ κ * (K.sqrt p * p)) :
    Match t (fun x => κ⁻¹ • express p (y x) (f x)) (fun _ => 0) := by
  have c : d ≲ᶜ κ := by rgrow [cost, hp.tiny]
  have c' : d ≲ᶜ κ * p := by rgrow [cost, hp.tiny]
  apply Match.join
  · exact (h.date c).turnLeft (.of_forall fun {_} x => by
      change _ = κ⁻¹ * (f x).1
      ring)
  · exact (h.radial cost).turnLeft (.of_forall fun {_} x => by
      change _ = κ⁻¹ * ((f x).2.2 / (K.sqrt p * p))
      rw [div_eq_mul_inv, mul_inv]
      ring)
  · have g := (h.unit c' 2).mul (hp.zero t)
    refine (((h.xy c').sub (b.xy_match.smul g)).smul (b.secant hp)).fix
      (.of_forall fun {_} x => ?_) (.of_forall fun {_} _ => by simp; ext i; fin_cases i <;> rfl)
    rw [y_smul, express_y, mul_inv]
    simp only [div_eq_mul_inv, mul_inv]
    kmodule K

/-- Pose path, with angular estimates and chart errors.
κ is the sharper time/rotation target. -/
structure Loop (t : Probe) (p κ : HK) (w : Side) (c : Route) (g : Path) : Prop where
  dust : Dust p
  pad : Pad t
  meets : Fell (∀ᶠ x in nhdsZ t.b, Meets p c x (g x))
  sharp : κ ≲ᶜ 1
  aperture : ∃ d : HK, Angle t p (fun x => (g x).1 1) d
  time : ∃ d : HK, Angle t p (fun x => (g x).2) d
  quick : Twin t (fun x => (g x).2 / p) (fun _ => 0)
  pos_err : Quiet t (fun x => c (g x) - orbit p w (g x)) p
  speed_err : Quiet t (fun x => c.speed (g x) - orbitDot p w (g x)) 1
  yaw_err : Quiet t (fun x => c.yawError (g x)) (κ * (K.sqrt p * p))
  time_err : Quiet t (fun x => c.timeError (g x)) (κ * (K.sqrt p * p))

namespace Loop
variable {κ : HK} {w : Side} {c : Route} {g : Path} (h : Loop t p κ w c g)
include h

theorem turn : Turn t p w g := by
  refine ⟨h.dust, h.pad, h.aperture, ?_, h.time, h.quick, ?_⟩
  · refine (h.meets.and h.dust.fine).mono fun q =>
      q.1.mono fun _ m => ?_
    have r := m.1.1
    exact ⟨by karith [q.2.pos, r.1], by karith [r.2, q.2.small]⟩
  · have e := h.pos_err.xy (show p ≲ᶜ p from by rgrow [])
    have l := h.pad.xy_match.smul ((h.pad.secant h.dust).inv (by rgrow []))
    apply Match.turnRight
    · refine (l.sub e).changeLeft ((h.meets.and h.dust.pos).mono fun q =>
        q.1.mono fun x m => ?_)
      dsimp only
      rw [m.2, Prod.snd_sub, Prod.fst_sub, flat_sub, level_flat, smul_sub,
        smul_comm p⁻¹ (sec p (y x))⁻¹, inv_smul_smul₀ q.2.ne', sub_sub_cancel]
      rfl
    · exact .of_forall fun {_} x => by simp

theorem depth :
    Twin t (fun x => ((g x).1 1 - low p w) / p) (fun x => a x - 0.25) := by
  simpa only [sub_div] using h.turn.depth.sub (Twin.near t (h.dust.low_near w))

theorem speed_xy :
    Match t (fun x => flat (c.speed (g x)).2.1) (fun x => sideAim w x) := by
  simpa only [inv_one, one_smul, Prod.snd_sub, Prod.fst_sub, flat_sub, sub_add_cancel,
    zero_add] using (h.speed_err.xy (show 1 ≲ᶜ 1 from by rgrow [])).add h.turn.speed

theorem speed_last :
    Twin t (fun x => (c.speed (g x)).2.1 2) (fun _ => 0) := by
  simpa using
    (h.speed_err.unit (show 1 ≲ᶜ 1 from by rgrow []) 2).add h.turn.speed_last

theorem speed_R :
    Twin t (fun x => (c.speed (g x)).2.2) (fun _ => 0.0001) := by
  simpa using (h.speed_err.radial (show 1 ≲ᶜ 1 from by rgrow [])).add h.turn.speed_R

omit [ElemTheory] in
theorem speed_date :
    Twin t (fun x => (c.speed (g x)).1) (fun _ => K.sqrt 27) := by
  have e : Twin t (fun x => (orbitDot p w (g x)).1) (fun _ => K.sqrt 27) :=
    Twin.plain _ (K.sqrt 27) (by rgrow [])
  simpa using (h.speed_err.date (show 1 ≲ᶜ 1 from by rgrow [])).add e

theorem aim_match :
    Match t (fun x => aim p (y x) (c.speed (g x))) (fun x => sideAim w x) := by
  have k := h.pad.xy_match.smul (h.speed_last.mul (h.dust.zero t))
  refine ((h.speed_xy.sub k).smul (h.pad.secant h.dust)).fix
    (h.dust.pos.mono fun e x => ?_) (.of_forall fun {_} _ => by simp)
  rw [aim, express_y, smul_smul, mul_div_cancel₀ _ e.ne']

theorem aim_dot :
    Near (aim p (y t.b) (c.speed (g t.b)) ⬝ᵥ aim p (y t.b) (c.speed (g t.b))) 1 :=
  let k := (h.aim_match.dot h.aim_match).val
  k.trans (.of_eq k.right (h.pad.pos.mono fun e => sideAim_unit _ e.ne'))

theorem heading_match :
    Match t (fun x => heading p (y x) (c.speed (g x))) (fun x => sideAim w x) := by
  have e : Fell (sideAim w t.b ⬝ᵥ sideAim w t.b = 1) :=
    h.pad.pos.mono fun r => sideAim_unit _ r.ne'
  exact (h.aim_match.smul (((h.aim_match.dot h.aim_match).sqrt
    (by rgrow [e]) (by rgrow [e])).inv (by rgrow [e]))).turnRight
      (.of_forall fun {_} _ => sideAim_fixed ..)

theorem across_match :
    Match t (fun x => across p (y x) (c.speed (g x))) (fun _ => put 0 1 0) := by
  have k := Twin.plain t 10000 (by rgrow [])
  apply Match.join
  · exact (((k.mul ((h.dust.root t).mul (h.dust.zero t))).mul
      h.speed_date)).turnRight (.of_forall fun {_} x => by change _ = 0; ring)
  · refine (k.mul h.speed_R).fix (h.dust.pos.mono fun e x => ?_)
      (.of_forall fun {_} _ => by change _ = 1; norm_num)
    change 10000 * _ = (10000 * (K.sqrt p * p)) * ((c.speed (g x)).2.2 / (K.sqrt p * p))
    have := K.sqrt_pos.mpr e
    field_simp
  · refine (h.aim_match.smul (k.mul (h.dust.root t))).fix
      (.of_forall fun {_} x => ?_) (.of_forall fun {_} x => by simp)
    change _ = y ((10000 * (K.sqrt p * p)) • express p (y x) (c.speed (g x)))
    rw [aim, y_smul, smul_smul, mul_assoc]

private theorem carried {f : StateFn} (q : Quiet t f (κ * (K.sqrt p * p))) :
    Match t (fun x => express p (y x) (f x)) (fun _ => 0) := by
  simpa using q.expressed (κ := 1) h.pad h.dust (by rgrow [h.sharp])

theorem time_match :
    Match t (fun x => express p (y x) (difZ c (g x) (axis 2))) (fun _ => put 1 0 0) := by
  refine ((h.carried h.time_err).add
    (.build (.one t) (.zero t) (.zero t))).fix
      (.of_forall fun {_} x => ?_) (.of_forall fun {_} x => by rw [zero_add])
  change push p (y x) (_ - _) + _ = _
  rw [map_sub, time_push, sub_add_cancel]
  rfl

theorem yaw_match :
    Match t (fun x => express p (y x) (difZ c (g x) (axis 0))) (fun x => put 0 0 (J (y x))) := by
  refine (((h.carried h.yaw_err).add
    (.build (.zero t) (.zero t) h.pad.xy_match.rotate)).changeLeft
      ((h.meets.and h.dust.fine).mono fun e => e.1.mono ?_)).turnRight
        (.of_forall fun {_} x => by rw [zero_add])
  intro x m
  change push p (y x) (c.yawError (g x)) + _ = _
  rw [Course.yawError, m.2, map_sub, yaw_push e.2, sub_add_cancel]
  rfl

theorem normal :
    Match t (fun x => pin p c x (g x)) (fun x => put 0 0 (y x)) :=
  (h.time_match.cofactor h.across_match h.yaw_match).turnRight
    (.of_forall fun {_} _ => cofactor_limit _)

theorem normal_time :
    Twin t (fun x => pin p c x (g x) 0 / κ) (fun _ => 0) := by
  have q := h.time_err.expressed (κ := κ) h.pad h.dust (by rgrow [])
  refine (h.normal.dot q).neg.fix (h.dust.fine.mono fun e x => ?_)
    (.of_forall fun {_} x => by simp)
  rw [pin_time e, dotProduct_smul, smul_eq_mul]
  ring

theorem normal_yaw :
    Twin t (fun x => (pin p c x (g x) ⬝ᵥ put 0 0 (J (y x))) / κ) (fun _ => 0) := by
  have q := h.yaw_err.expressed (κ := κ) h.pad h.dust (by rgrow [])
  refine ((h.normal.dot q).neg.changeLeft
    ((h.meets.and h.dust.fine).mono fun e => e.1.mono ?_)).turnRight
      (.of_forall fun {_} x => by simp)
  intro x m
  dsimp only
  rw [pin_yaw e.2 m, dotProduct_smul, smul_eq_mul]
  ring

end Loop

/-! ## Extraction for a fixed pose -/
section
variable [Zoom]

abbrev depth (p : K) (w : Copy) (c : Course K) (b : Pt K) := (flare p w c b).1

abbrev field (p : K) (w : Copy) (c : Course K) (b : Pt K) := (flare p w c b).2.1

abbrev headAt (p : K) (w : Copy) (c : Course K) (b : Pt K) := (flare p w c b).2.2

/-- The fine estimates in one direction. -/
structure Focus (p s : K) (w : Copy) (c : Course K) (z : Param K) (b v : Pt K) : Prop where
  len : gloss.norm (aim p (y b) (c.speed z)) ∈ Icc 0.9 1.1
  small : size (flare p w c b) ≤ p⁻¹
  dif : size (difZ (flare p w c) b v) ≤ p⁻¹
  depth : Sharp (depth p w c) (fun x => a x - 0.25) b v 1e-6
  normal : Sharp (field p w c) (fun x => put 0 0 (y x)) b v 1e-6
  heading : Sharp (headAt p w c) (sideAim w) b v 1e-6
  time : Sharp (fun x => field p w c x 0) (fun _ => 0) b v (s ^ 10)
  yaw : Sharp (fun x => field p w c x ⬝ᵥ put 0 0 (J (y x))) (fun _ => 0) b v (s ^ 10)

end

omit [Overcast] [ElemTheory] in
theorem rise_sharp [Zoom] {b v : Pt K} {f : Pt K → K} {κ : K} (p : 0 < κ)
    (l : HasDifZ (fun x => f x / κ) b v (difZ (fun x => f x / κ) b v))
    (h : Sharp (fun x => f x / κ) (fun _ => 0) b v 1e-6) :
    Sharp f (fun _ => 0) b v κ := by
  have e := (l.const_smul κ).difZ
  simp only [smul_eq_mul, mul_div_cancel₀ _ p.ne'] at e
  rw [Sharp, (HasDifZ.const 0).difZ] at h ⊢
  rw [e]
  simp only [sub_zero, size_k] at h ⊢
  constructor
  · have d := mul_le_mul_of_nonneg_left h.1 p.le
    rw [abs_div, abs_of_pos p, mul_div_cancel₀ _ p.ne'] at d
    exact d.trans (by karith[p])
  · rw [abs_mul, abs_of_pos p]
    exact (mul_le_mul_of_nonneg_left h.2 p.le).trans (by karith[p])

omit [ElemTheory] in
theorem Twin.promote {f : FieldFn} {κ : HK}
    (h : Twin t (fun x => f x / κ) (fun _ => 0)) (l : Fell (0 < κ)) :
    Fell (Sharp f (fun _ => 0) t.b t.v κ) :=
  (l.and (h.dl.and h.sharp)).mono fun e => rise_sharp e.1 e.2.1 e.2.2

omit [ElemTheory] [GenericTheory] in
theorem Match.canonical {n} {f g : TupleFn n}
    (h : Match t f g) :
    Fell (HasDifZ f t.b t.v (difZ f t.b t.v)) :=
  h.dif.mono fun l => l.congr_value l.difZ.symm

theorem Loop.focus [ArcTheory] {s : HK} {w : Side} {c : Route} {g : Path}
    (h : Loop t p (s ^ 10) w c g) (tr : Fell (Trace p c t.b g))
    (pl : Fell (Plumb p s c)) :
    Fell (Focus p s w c (g t.b) t.b t.v) := by
  have e : Fell (flare p w c =ᶠ[nhdsZ t.b] fun x => atPose p w c x (g x)) :=
    (tr.and pl).mono fun z => z.1.flare_eq z.2 _
  have n : Fell (field p w c =ᶠ[nhdsZ t.b] fun x => pin p c x (g x)) :=
    e.mono fun a => a.mono fun _ z => congrArg Prod.fst (congrArg Prod.snd z)
  have d : Twin t (Address.depth p w c) (fun x => a x - 0.25) :=
    h.depth.changeLeft (e.mono fun a => a.mono fun _ z => congrArg Prod.fst z.symm)
  have f := h.normal.changeLeft (n.mono fun z => z.symm)
  have u : Match t (headAt p w c) (fun x => sideAim w x) :=
    h.heading_match.changeLeft (e.mono fun a => a.mono fun _ z =>
      congrArg Prod.snd (congrArg Prod.snd z.symm))
  have l : Fell (0 < s ^ 10) := pl.mono fun a => pow_pos a.fit.choose_spec.1 _
  have t0 : Twin t (fun x => field p w c x 0 / s ^ 10) (fun _ => 0) :=
    h.normal_time.changeLeft (n.mono fun a => a.mono fun _ z => by dsimp only; rw [z])
  have t1 : Twin t (fun x => (field p w c x ⬝ᵥ put 0 0 (J (y x))) / s ^ 10) (fun _ => 0) :=
    h.normal_yaw.changeLeft (n.mono fun a => a.mono fun _ z => by dsimp only; rw [z])
  have b : Fell (gloss.norm (aim p (y t.b) (c.speed (g t.b))) ∈ Icc 0.9 1.1) := by
    change Fell (0.9 ≤ K.sqrt (_ ⬝ᵥ _) ∧ K.sqrt (_ ⬝ᵥ _) ≤ 1.1)
    rgrow [h.aim_dot.tiny]
  filter_upwards [b, d.sharp, f.sharp, u.sharp, t0.promote l, t1.promote l, d.dl, f.canonical,
    u.canonical, d.loose h.dust.pos h.dust.tiny, f.loose h.dust.pos h.dust.tiny,
    u.loose h.dust.pos h.dust.tiny] with i hi sd sf su st sy D F U vd vf vu
  refine ⟨hi, ?_, ?_, sd, sf, su, st, sy⟩
  · rw [size_prod, size_prod]
    exact max_le vd.1 (max_le vf.1 vu.1)
  · have z : HasDifZ (flare p w c) t.b t.v _ := D.pair (F.pair U)
    rw [z.difZ, size_prod, size_prod]
    exact max_le vd.2 (max_le vf.2 vu.2)

/-! ## Normal conversion factor -/

section
omit [Overcast]
variable [Zoom] [ArcTheory]
variable {u s : K} {c : Course K} {g : Pt K → Param K} {b : Pt K}

omit [ElemTheory] [GenericTheory] in
theorem depth_dif (tr : Trace u c b g) (pl : Plumb u s c) (w : Copy) (v : Pt K) :
    difZ (depth u w c) b v = (difZ g b v).1 1 / u := by
  have h := div_jet (((tr.hol.hasDifZ v).fst.apply 1).sub (.const (low u w))) u
  rw [sub_zero] at h
  exact (h.congr ((tr.flare_eq pl w).mono fun _ e => congrArg Prod.fst e.symm)).difZ

private theorem spoke (hb : b ∈ yard) :
    let v := put 0 0 (y b)
    size v ≤ 1 ∧
    difZ (fun x => a x - 0.25) b v = a b ∧
    v ⬝ᵥ v = a b ^ 2 := by
  intro v
  have r : 0 < a b := lt_of_lt_of_le (by norm_num) hb.2.1
  have e : a b ^ 2 = y b ⬝ᵥ y b := norm_sq _
  refine ⟨?_, ?_, ?_⟩
  · apply size_vector_le (by norm_num)
    have h (i : Fin 2) : |y b i| ≤ 1 :=
      (norm_coord _ _).trans (hb.2.2.trans (by norm_num))
    intro i
    fin_cases i
    · change |(0 : K)| ≤ 1; norm_num
    · change |(0 : K)| ≤ 1; norm_num
    · exact h 0
    · exact h 1
  · have h : Pole.Tip b v a (y b ⬝ᵥ y v / a b) :=
      (Pole.Tip.id b v).tailY.norm r
    rw [(h.subConst 0.25).val, show y v = y b from y_put .., ← e]
    field_simp
  · rw [e]
    simp [dotProduct, v, put, Fin.sum_univ_four, Fin.sum_univ_two]

theorem correction_factor (tr : Trace u c b g) (pl : Plumb u s c) (hb : b ∈ yard)
    (w : Copy) (h : ∀ v, size v ≤ 1 → Focus u s w c (g b) b v) :
    ∃ d ∈ Icc (1 : K) 8, ∀ v, difZ (depth u w c) b v = d * (field u w c b ⬝ᵥ v) := by
  obtain ⟨q, r⟩ := normal_depth tr pl hb
  have eq (v) : field u w c b ⬝ᵥ v = q * difZ (depth u w c) b v := by
    rw [field, flare_meet pl tr.center, depth_dif tr pl]; exact r _
  let v := put 0 0 (y b)
  obtain ⟨slope, gap, mag⟩ := spoke hb
  let D := difZ (depth u w c) b v
  have close : |D - a b| ≤ 1e-6 := by
    rw [← gap, ← size_k]; exact (h v slope).depth.2
  have step : |q * D - a b ^ 2| ≤ 4 * 1e-6 := by
    rw [← eq, ← mag, ← sub_dotProduct]
    simpa using abs_dotProduct_le_of_le (h v slope).normal.1 slope
  have pos : 0 < D := by karith [abs_le.mp close, hb.2.1]
  have n : 0 ≤ a b := by karith [hb.2.1]
  have qlo : 0.125 ≤ q := by
    apply le_of_mul_le_mul_right _ pos
    karith [abs_le.mp close, abs_le.mp step, hb.2.1, mul_le_mul_of_nonneg_right hb.2.1 n]
  have qhi : q ≤ 1 := by
    apply le_of_mul_le_mul_right _ pos
    karith [abs_le.mp close, abs_le.mp step, hb.2.1, mul_le_mul_of_nonneg_right hb.2.2 n]
  have pq : 0 < q := by karith [qlo]
  refine ⟨q⁻¹, ⟨(one_le_inv₀ pq).mpr qhi, (inv_le_iff_one_le_mul₀ pq).mpr (by karith [qlo])⟩, ?_⟩
  intro v
  rw [eq, inv_mul_cancel_left₀ pq.ne']

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address
