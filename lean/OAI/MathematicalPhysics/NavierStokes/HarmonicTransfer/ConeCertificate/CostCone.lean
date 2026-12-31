module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import Mathlib.Algebra.Order.Floor.Div

/-!
# Cone certificate checker for tropical inequalities

A finite list of nonnegative variables takes the values 0 or > 0;
for the latter we keep a simplicial cone containing the vector of
their logarithms (homogenized with a unit entry). For each constraint
and each cone we can bound the expression in terms of its bounds at
the generators, e.g. by convexity of max or using a single branch of
min. The certificate combines such tests with a couple of elementary
operations on the cones.

All computation is over integers, with denominator fixed per problem.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ConeCertificate

open Analysis.AsymptoticField Finset

/-! ### Constant leaves

Reuse `TFast` codes for real exponential expressions. Here we're not
using separated parameters: all exponents are constants. So check
that the Laurent polynomial of the exponent simplifies to a rational
constant, yielding a `Coeff`.
-/

section
open Separate

namespace Coeff
def eval : Option Q → ℝ
  | none => 0
  | some x => Real.exp x.val
end Coeff

/-- Real exponential code. The denotation depends on `Scale` for
expressions involving norms; the value does not. -/
structure Coeff where
  val : Scale → ℝ
  coeff : Option Q
  eq : ∀ s, val s = Coeff.eval coeff

namespace Coeff

theorem nonneg (x : Coeff) (s : Scale) : 0 ≤ x.val s := by
  rw [x.eq]
  cases x.coeff with
  | none => exact le_rfl
  | some _ => exact (Real.exp_pos _).le

def extract (x : Option Separate.Code) : Option (Option Q) :=
  match x with
  | none => some none
  | some c =>
    bif c.ok then
      match c.poly with
      | [] => some (some (.nat 0))
      | [⟨[], q⟩] => some (some q)
      | _ => none
    else none

theorem eq_extract (p : Params) (x : Option Separate.Code) {q} (h : extract x = some q) :
    TFast.eval p x = eval q := by
  unfold extract at h
  split at h
  · cases h; rfl
  rename_i c
  rw [Bool.cond_eq_ite] at h
  split at h
  · rename_i ok
    rw [TFast.eval, ← c.sound ok]
    split at h <;> cases h <;> simp [*, eval, Poly.eval, Mon.eval, Word.eval, Q.val_nat]
  · contradiction

def ofTerm (x : TFast.Term) (h : (extract (x.coeff point)).isSome) : Coeff where
  val := x.val point
  coeff := (extract (x.coeff point)).get h
  eq s := by
    let := point_separated
    exact (x.eq point s).trans (eq_extract _ _ (Option.some_get h).symm)

def zero := ofTerm .zero rfl
def one := ofTerm .one rfl

end Coeff
end

/-! ## Arithmetic -/

structure Z where
  p : ℕ
  n : ℕ

namespace Z

def val (x : Z) : ℝ := x.p - (x.n : ℝ)

def add (x y : Z) : Z := ⟨x.p.add y.p, x.n.add y.n⟩
def neg (x : Z) : Z := ⟨x.n, x.p⟩
def zero : Z := ⟨0, 0⟩
def mulNat (x : Z) (n : ℕ) : Z := ⟨x.p.mul n, x.n.mul n⟩
def mul (x y : Z) : Z :=
  ⟨(x.p.mul y.p).add (x.n.mul y.n), (x.p.mul y.n).add (x.n.mul y.p)⟩

def ble (x y : Z) : Bool := (x.p.add y.n).ble (y.p.add x.n)

def max (x y : Z) := bif x.ble y then y else x

@[simp] theorem val_zero : zero.val = 0 := by simp [zero, val]
@[simp] theorem val_neg (x : Z) : x.neg.val = -x.val := (neg_sub ..).symm

@[simp] theorem val_add (x y : Z) : (x.add y).val = x.val + y.val := by
  simp [add, val, Nat.add_eq]; ring

@[simp] theorem val_mul (x y : Z) : (x.mul y).val = x.val * y.val := by
  simp [mul, val, Nat.add_eq, Nat.mul_eq]; ring

@[simp] theorem val_mulNat (x : Z) (n : ℕ) : (x.mulNat n).val = x.val * n := by
  simp [mulNat, val, Nat.mul_eq]; ring

@[simp] theorem ble_eq (x y : Z) : x.ble y = true ↔ x.val ≤ y.val := by
  rw [ble, Nat.ble_eq, Nat.add_eq, Nat.add_eq, ← Nat.cast_le (α := ℝ)]
  rw [Nat.cast_add, Nat.cast_add, val, val, sub_le_sub_iff]

theorem val_max (x y : Z) : (x.max y).val = Max.max x.val y.val := by
  unfold max
  cases h : x.ble y
  · have : y.val < x.val := by simpa only [← Bool.not_eq_true, ble_eq, not_le] using h
    exact (max_eq_left this.le).symm
  · exact (max_eq_right ((ble_eq ..).mp h)).symm

end Z

abbrev V := ℕ → Z

def dot (n : ℕ) (w : ℕ → ℝ) (v : V) : ℝ := ∑ i ∈ range n, w i * (v i).val

def zeroV : V := fun _ => .zero
def maxV (x y : V) : V := fun i => (x i).max (y i)
def addV (x y : V) : V := fun i => (x i).add (y i)
def negV (x : V) : V := fun i => (x i).neg
def mulNatV (x : V) (k : ℕ) : V := fun i => (x i).mulNat k

def mulV (x : V) (z : Z) : V := fun i => (x i).mul z

/-- Choose one vector; we try an argument that's smaller lexicographically. -/
def lexLE (n : ℕ) (x y : V) : Bool :=
  Nat.rec true (fun i b =>
    bif (x i).ble (y i) then (!(y i).ble (x i) || b)
    else false) n

def minV (n : ℕ) (x y : V) := bif lexLE n x y then x else y

section
variable (n : ℕ) (w : ℕ → ℝ) (x y : V)
theorem dot_zero : dot n w zeroV = 0 := by simp [dot, zeroV]
theorem dot_add : dot n w (addV x y) = dot n w x + dot n w y := by
  simp [dot, addV, mul_add, sum_add_distrib]
theorem dot_neg : dot n w (negV x) = -dot n w x := by simp [dot, negV]
theorem dot_mulNat (k : ℕ) : dot n w (mulNatV x k) = dot n w x * k := by
  simp [dot, mulNatV, sum_mul, mul_assoc]
theorem dot_mul (z : Z) : dot n w (mulV x z) = dot n w x * z.val := by
  simp [dot, mulV, sum_mul, mul_assoc]

theorem dot_max (hw : ∀ i, 0 ≤ w i) :
    max (dot n w x) (dot n w y) ≤ dot n w (maxV x y) := by
  simp only [dot, maxV, Z.val_max]
  apply max_le <;> exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (by first | exact le_max_left .. | exact le_max_right ..) (hw i)

theorem dot_min : min (dot n w x) (dot n w y) ≤ dot n w (minV n x y) := by
  unfold minV; cases lexLE n x y
  · exact min_le_right ..
  · exact min_le_left ..
end

def den (d : ℕ) : ℝ := d + (1 : ℝ)
theorem den_pos (d : ℕ) : 0 < den d := add_pos_of_nonneg_of_pos d.cast_nonneg zero_lt_one

/-! ## Cone geometry -/

/-- Each `V` has one entry for each ray (only first n entries matter).
`base` encodes 1 as a linear combination of those entries; the logs
scaled by `den d` for the nonzero variables are the same linear
combination of the entries of their respective vectors.
The coefficients must be nonnegative; see `Model`. -/
structure Cone where
  n : ℕ
  base : V
  xs : List (Option V)

abbrev NN := {x : ℝ // 0 ≤ x}
abbrev Env := List NN

def Point (d n : ℕ) (w : ℕ → ℝ) : NN → Option V → Prop
  | x, none => x.1 = 0
  | x, some v => 0 < x.1 ∧ den d * Real.log x.1 = dot n w v

structure Model (d : ℕ) (env : Env) (c : Cone) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  base : dot c.n w c.base = 1
  points : List.Forall₂ (Point d c.n w) env c.xs

def Cone.map (c : Cone) (n : ℕ) (f : V → V) : Cone :=
  ⟨n, f c.base, c.xs.map (Option.map f)⟩

variable {d : ℕ} {env : Env} {c : Cone} {w : ℕ → ℝ}

theorem Model.map (h : Model d env c w) {n : ℕ} {w' : ℕ → ℝ} (hw : ∀ i, 0 ≤ w' i)
    (f : V → V) (hdot : ∀ v, dot n w' (f v) = dot c.n w v) :
    Model d env (c.map n f) w' := by
  refine ⟨hw, (hdot _).trans h.base, ?_⟩
  change List.Forall₂ (Point d n w') env (c.xs.map _)
  rw [List.forall₂_map_right_iff]
  apply h.points.imp
  intro x v h
  cases v
  · exact h
  · exact ⟨h.1, h.2.trans (hdot _).symm⟩

def Cone.start : Cone := ⟨1, fun _ => ⟨1, 0⟩, []⟩

theorem Model.start (d : ℕ) : Model d [] .start (fun _ => 1) :=
  ⟨fun _ => zero_le_one, by simp [dot, Cone.start, Z.val], .nil⟩

def Cone.add (c : Cone) (v : Option V) : Cone := { c with xs := v :: c.xs }

theorem Model.add (h : Model d env c w) {x v} (hx : Point d c.n w x v) :
    Model d (x :: env) (c.add v) w :=
  ⟨h.nonneg, h.base, .cons hx h.points⟩

def writeV (i : ℕ) (z : Z) (v : V) : V := fun k => bif k.beq i then z else v k

theorem writeV_ne {i j : ℕ} (h : i ≠ j) (z v) : writeV j z v i = v i := by
  unfold writeV
  cases e : i.beq j
  · rfl
  · exact (h (Nat.beq_eq.mp e)).elim

@[simp] theorem writeV_self (i z v) : writeV i z v i = z := by simp [writeV]

def Cone.delete (c : Cone) (i : ℕ) := c.map c.n (writeV i .zero)

theorem Model.delete (h : Model d env c w) {i} (hi : w i = 0) :
    Model d env (c.delete i) w := by
  refine h.map h.nonneg _ fun v => sum_congr rfl ?_
  intro j _
  unfold writeV
  cases h : j.beq i
  · rfl
  · rw [Nat.beq_eq.mp h, hi, zero_mul, zero_mul]

def Cone.extend (c : Cone) (center slope : Z) : Cone :=
  (c.map (c.n.add 1) (writeV c.n .zero)).add
    (some (writeV c.n slope (mulV c.base center)))

theorem Model.extend (h : Model d env c w) (x : NN) (hx : 0 < x.1)
    (center slope : Z) (r : ℝ) (hr : 0 ≤ r)
    (he : den d * Real.log x.1 = center.val + r * slope.val) :
    ∃ w', Model d (x :: env) (c.extend center slope) w' := by
  let w' := Function.update w c.n r
  have hw : ∀ i, 0 ≤ w' i := fun i => by
    by_cases hi : i = c.n
    · simpa [w', hi] using hr
    · simpa [w', hi] using h.nonneg i
  have dot' (z : Z) (v : V) :
      dot (c.n + 1) w' (writeV c.n z v) = dot c.n w v + r * z.val := by
    unfold dot
    rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have hi := (mem_range.mp hi).ne
      simp [writeV_ne hi, w', hi]
    · simp [writeV, w']
  have h' := h.map (n := c.n + 1) hw (writeV c.n .zero) fun v => by simp [dot']
  refine ⟨w', h'.add ⟨hx, he.trans ?_⟩⟩
  exact (dot' .. |>.trans (by rw [dot_mul, h.base, one_mul])).symm

/-- Keep ray i, replace ray j by a positive combination. -/
def Cone.split (c : Cone) (i j a b : ℕ) : Cone :=
  c.map c.n fun v => writeV j (((v i).mulNat a).add ((v j).mulNat b)) v

theorem Model.split (h : Model d env c w) {i j a b : ℕ}
    (hi : i < c.n) (hj : j < c.n) (ne : i ≠ j) (hb : 0 < b)
    (he : w j * a ≤ w i * b) :
    ∃ w', Model d env (c.split i j a b) w' := by
  let r := w j / b
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hr : 0 ≤ r := div_nonneg (h.nonneg _) hb'.le
  have hrj : r * b = w j := div_mul_cancel₀ _ hb'.ne'
  have hri : r * a ≤ w i := by
    rw [← mul_le_mul_iff_left₀ hb', mul_right_comm, hrj]
    exact he
  let w' k := if k = j then r else if k = i then w i - r * a else w k
  have hw (k) : 0 ≤ w' k := by
    dsimp [w']; split
    · exact hr
    split
    · exact sub_nonneg.mpr hri
    · exact h.nonneg k
  refine ⟨w', h.map hw _ fun v => ?_⟩
  unfold dot
  have hj' := mem_range.mpr hj
  have hi' := mem_erase.mpr ⟨ne, mem_range.mpr hi⟩
  rw [← add_sum_erase _ _ hj', ← add_sum_erase _ _ hi']
  conv_rhs => rw [← add_sum_erase _ _ hj', ← add_sum_erase _ _ hi']
  rw [← add_assoc]
  conv_rhs => rw [← add_assoc]
  congr 1
  · simp [w', ne, writeV_ne ne]
    rw [← hrj]; ring
  · apply sum_congr rfl
    intro k hk
    rw [mem_erase, mem_erase] at hk
    simp [w', hk.1, hk.2.1, writeV_ne hk.2.1]

/-! ## Expression bounds

In direction true, a bound is an upper bound on the log of the expression;
in direction false, on its negative. (We scale logs by a common denominator.)
In either case the value is positive. A special code stands for "exactly zero".
-/

def charge (d : ℕ) (b : Bool) (x : ℝ) : ℝ :=
  bif b then den d * Real.log x else -(den d * Real.log x)

def Fits (d n : ℕ) (w : ℕ → ℝ) (b : Bool) (x : ℝ) : Option V → Prop
  | none => x = 0
  | some v => 0 < x ∧ charge d b x ≤ dot n w v

namespace Fits

variable {n : ℕ} {b : Bool} {x y : ℝ} {u v : Option V}

def mul : Option V → Option V → Option V
  | some X, some Y => some (addV X Y)
  | _, _ => none

theorem mul_ok (hx : Fits d n w b x u) (hy : Fits d n w b y v) :
    Fits d n w b (x * y) (mul u v) := by
  cases u
  · exact show x * y = 0 from by rw [show x = 0 from hx, zero_mul]
  cases v
  · exact show x * y = 0 from by rw [show y = 0 from hy, mul_zero]
  refine ⟨mul_pos hx.1 hy.1, ?_⟩
  have : charge d b (x * y) = charge d b x + charge d b y := by
    unfold charge
    rw [Real.log_mul hx.1.ne' hy.1.ne', mul_add]
    cases b
    · exact neg_add ..
    · rfl
  rw [this, dot_add]
  exact add_le_add hx.2 hy.2

theorem inv_ok (hx : Fits d n w (!b) x u) :
    Fits d n w b x⁻¹ u := by
  cases u
  · exact inv_eq_zero.mpr hx
  refine ⟨inv_pos.mpr hx.1, ?_⟩
  convert hx.2 using 1
  cases b <;> simp [charge]

def pow (u : Option V) (k : ℕ) :=
  bif k.beq 0 then some zeroV else u.map (mulNatV · k)

theorem pow_ok (hx : Fits d n w b x u) (k : ℕ) :
    Fits d n w b (x ^ k) (pow u k) := by
  unfold pow
  cases h : k.beq 0
  · cases u
    · have hne : k ≠ 0 := by intro he; simp [he] at h
      exact show x ^ k = 0 from by rw [show x = 0 from hx, zero_pow hne]
    refine ⟨pow_pos hx.1 _, ?_⟩
    have : charge d b (x ^ k) = charge d b x * k := by
      cases b <;> simp [charge, Real.log_pow] <;> ring
    rw [dot_mulNat, this]
    exact mul_le_mul_of_nonneg_right hx.2 k.cast_nonneg
  · rw [Nat.beq_eq.mp h, pow_zero]
    exact ⟨zero_lt_one, by simp [charge, dot_zero]⟩

def max' (n : ℕ) (b : Bool) : Option V → Option V → Option V
  | none, v => v
  | u, none => u
  | some X, some Y => some (bif b then maxV X Y else minV n X Y)

def min' (n : ℕ) (b : Bool) : Option V → Option V → Option V
  | some X, some Y => some (bif b then minV n X Y else maxV X Y)
  | _, _ => none

theorem monotone (d) (hx : 0 < x) (h : x ≤ y) :
    charge d true x ≤ charge d true y :=
  mul_le_mul_of_nonneg_left (Real.log_le_log hx h) (den_pos _).le

theorem antitone (d) (hx : 0 < x) (h : x ≤ y) :
    charge d false y ≤ charge d false x :=
  neg_le_neg (monotone d hx h)

theorem nonneg (hx : Fits d n w b x u) : 0 ≤ x := by
  cases u
  · exact (show x = 0 from hx).ge
  · exact hx.1.le

theorem max_ok (hw : ∀ i, 0 ≤ w i)
    (hx : Fits d n w b x u) (hy : Fits d n w b y v) :
    Fits d n w b (max x y) (max' n b u v) := by
  cases u
  · rw [show x = 0 from hx, max_eq_right hy.nonneg]; exact hy
  cases v
  · rw [show y = 0 from hy, max_eq_left hx.nonneg]; exact hx
  refine ⟨lt_of_lt_of_le hx.1 (le_max_left ..), ?_⟩
  cases b
  · refine le_trans (le_min ?_ ?_) (dot_min ..)
    · exact le_trans (antitone d hx.1 (le_max_left ..)) hx.2
    · exact le_trans (antitone d hy.1 (le_max_right ..)) hy.2
  · refine le_trans ?_ (dot_max _ _ _ _ hw)
    rcases max_choice x y with h | h <;> rw [h]
    · exact le_trans hx.2 (le_max_left ..)
    · exact le_trans hy.2 (le_max_right ..)

theorem min_ok (hw : ∀ i, 0 ≤ w i)
    (hx : Fits d n w b x u) (hy : Fits d n w b y v) :
    Fits d n w b (min x y) (min' n b u v) := by
  cases u
  · rw [show x = 0 from hx, min_eq_left hy.nonneg]; exact rfl
  cases v
  · rw [show y = 0 from hy, min_eq_right hx.nonneg]; exact rfl
  have h := lt_min hx.1 hy.1
  refine ⟨h, ?_⟩
  cases b
  · refine le_trans ?_ (dot_max _ _ _ _ hw)
    rcases min_choice x y with h | h <;> rw [h]
    · exact le_trans hx.2 (le_max_left ..)
    · exact le_trans hy.2 (le_max_right ..)
  · refine le_trans (le_min ?_ ?_) (dot_min ..)
    · exact le_trans (monotone d h (min_le_left ..)) hx.2
    · exact le_trans (monotone d h (min_le_right ..)) hy.2

/-! Constants. We use directed rounding; users of the checker can
choose the denominator to guarantee exact arithmetic. -/

def scale (d p n k : ℕ) : Z :=
  ⟨((((d.add 1).mul p).add k).sub 1).div k, ((d.add 1).mul n).div k⟩

theorem scale_ok (d p n k : ℕ) (hk : 0 < k) :
    den d * ((p - (n : ℝ)) / k) ≤ (scale d p n k).val := by
  rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hk), Z.val, sub_mul, mul_sub]
  unfold den
  refine sub_le_sub ?_ ?_
  · have h (x : ℕ) : x ≤ x ⌈/⌉ k * k := by
      rw [mul_comm]; exact le_smul_ceilDiv hk
    exact_mod_cast h ((d + 1) * p)
  · exact_mod_cast Nat.div_mul_le_self ((d + 1) * n) k

def coeff (d : ℕ) (base : V) (b : Bool) : Option Separate.Q → Option V
  | none => none
  | some q =>
    some (mulV base (bif b then scale d q.pos q.neg q.den else scale d q.neg q.pos q.den))

theorem coeff_ok {base : V} (hb : dot n w base = 1) (q : Option Separate.Q) :
    Fits d n w b (Coeff.eval q) (coeff d base b q) := by
  cases q
  · exact rfl
  rename_i q
  refine ⟨Real.exp_pos _, ?_⟩
  rw [dot_mul, hb, one_mul]
  rw [Coeff.eval, charge, Real.log_exp, Separate.Q.val]
  cases b
  · rw [← mul_neg, ← neg_div, neg_sub]; exact scale_ok _ _ _ _ q.den_pos
  · exact scale_ok _ _ _ _ q.den_pos

end Fits

/-- Reified real expression with a bound evaluator. -/
structure Term where
  val : Scale → Env → ℝ
  eval : ℕ → Cone → Bool → Option V
  ok : ∀ s {d env c w}, Model d env c w → ∀ b, Fits d c.n w b (val s env) (eval d c b)

def get {α : Type} (fallback : α) (xs : List α) (i : ℕ) : α :=
  (xs[i]?).getD fallback

theorem get_rel {α β} {R : α → β → Prop} {x y xs ys} (h : R x y)
    (hs : List.Forall₂ R xs ys) (i : ℕ) :
    R (get x xs i) (get y ys i) := by
  induction hs generalizing i with
  | nil => simpa [get]
  | cons h _ ih =>
    cases i
    · exact h
    · exact ih _

namespace Term

def var (i : ℕ) : Term where
  val _ env := (get (α := NN) ⟨0, le_rfl⟩ env i).val
  eval _ c b :=
    (get none c.xs i).map fun v => bif b then v else negV v
  ok _ _ _ _ _ h b := by
    have hx := get_rel (x := ⟨0, le_rfl⟩) (y := none) rfl h.points i
    generalize get none _ i = v at *
    cases v
    · exact hx
    refine ⟨hx.1, ?_⟩
    cases b
    · simp only [Bool.cond_false, dot_neg]; exact (congrArg Neg.neg hx.2).le
    · exact hx.2.le

def const (q : Coeff) : Term where
  val s _ := q.val s
  eval d c b := Fits.coeff d c.base b q.coeff
  ok s _ _ _ _ h _ := by rw [q.eq]; exact Fits.coeff_ok h.base _

def mul (x y : Term) : Term where
  val s env := x.val s env * y.val s env
  eval d c b := Fits.mul (x.eval d c b) (y.eval d c b)
  ok s _ _ _ _ h b := Fits.mul_ok (x.ok s h b) (y.ok s h b)

def inv (x : Term) : Term where
  val s env := (x.val s env)⁻¹
  eval d c b := x.eval d c (!b)
  ok s _ _ _ _ h b := Fits.inv_ok (x.ok s h (!b))

def div (x y : Term) : Term where
  val s env := x.val s env / y.val s env
  eval d c b := Fits.mul (x.eval d c b) (y.eval d c (!b))
  ok s _ _ _ _ h b := by rw [div_eq_mul_inv]; exact (x.mul y.inv).ok s h b

def pow (x : Term) (k : ℕ) : Term where
  val s env := x.val s env ^ k
  eval d c b := Fits.pow (x.eval d c b) k
  ok s _ _ _ _ h b := Fits.pow_ok (x.ok s h b) k

def max (x y : Term) : Term where
  val s env := Max.max (x.val s env) (y.val s env)
  eval d c b := Fits.max' c.n b (x.eval d c b) (y.eval d c b)
  ok s _ _ _ _ h b := Fits.max_ok h.nonneg (x.ok s h b) (y.ok s h b)

def min (x y : Term) : Term where
  val s env := Min.min (x.val s env) (y.val s env)
  eval d c b := Fits.min' c.n b (x.eval d c b) (y.eval d c b)
  ok s _ _ _ _ h b := Fits.min_ok h.nonneg (x.ok s h b) (y.ok s h b)

end Term

/-! ## Constraints to refute -/

def Rel (strict : Bool) (x y : ℝ) : Prop := bif strict then x < y else x ≤ y

theorem Rel.le {b x y} (h : Rel b x y) : x ≤ y := by
  cases b
  · exact h
  · exact le_of_lt h

structure Diff where
  strict : Bool
  v : V

def diff (strict : Bool) : Option V → Option V → Diff
  | none, none => ⟨strict, zeroV⟩
  | none, some _ => ⟨false, zeroV⟩
  | some _, none => ⟨true, zeroV⟩
  | some x, some y => ⟨strict, addV x y⟩

theorem diff_ok {n x y strict u v} (hx : Fits d n w false x u) (hy : Fits d n w true y v)
    (r : Rel strict x y) :
    Rel (diff strict u v).strict 0 (dot n w (diff strict u v).v) := by
  cases u <;> cases v <;> simp only [diff, dot_zero, dot_add]
  · rwa [show x = 0 from hx, show y = 0 from hy] at r
  · exact le_rfl
  · exact False.elim ((lt_of_lt_of_le hx.1 r.le).ne' hy)
  cases strict
  · refine le_trans ?_ (add_le_add hx.2 hy.2)
    simp only [charge, Bool.cond_true, Bool.cond_false]; rw [add_comm, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (Fits.monotone d hx.1 r)
  · refine lt_of_lt_of_le ?_ (add_le_add hx.2 hy.2)
    simp only [charge, Bool.cond_true, Bool.cond_false]; rw [add_comm, ← sub_eq_add_neg]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left (Real.log_lt_log hx.1 r) (den_pos d))

structure Fact where
  strict : Bool
  lhs : Term
  rhs : Term

def Fact.holds (f : Fact) (s : Scale) (env : Env) :=
  Rel f.strict (f.lhs.val s env) (f.rhs.val s env)

def Fact.diff (f : Fact) (d : ℕ) (c : Cone) :=
  ConeCertificate.diff f.strict (f.lhs.eval d c false) (f.rhs.eval d c true)

def Fact.flip (f : Fact) : Fact := ⟨!f.strict, f.rhs, f.lhs⟩

def Holds (s : Scale) (env : Env) : List Fact → Prop
  | [] => True
  | f :: fs => f.holds s env ∧ Holds s env fs

def lookup (fs : List Fact) (d : ℕ) (c : Cone) (k : ℕ) : Diff :=
  match fs[k]? with
  | some f => f.diff d c
  | none => ⟨true, c.base⟩

theorem lookup_ok {s fs} (hm : Model d env c w) (h : Holds s env fs) (k : ℕ) :
    Rel (lookup fs d c k).strict 0 (dot c.n w (lookup fs d c k).v) := by
  induction fs generalizing k with
  | nil => simp [lookup, hm.base, Rel]
  | cons f fs ih =>
    cases k
    · exact diff_ok (f.lhs.ok s hm _) (f.rhs.ok s hm _) h.1
    · exact ih h.2 _

def nonpos (n : ℕ) (v : V) : Bool :=
  Nat.rec true (fun i b => (v i).ble .zero && b) n

theorem nonpos_ok {n v} (h : nonpos n v) : ∀ i < n, (v i).val ≤ 0 := by
  intro i hi
  induction n with
  | zero => exact Nat.not_lt_zero i hi |>.elim
  | succ n ih =>
    change ((v n).ble .zero && nonpos n v) = true at h
    rw [Bool.and_eq_true, Z.ble_eq, Z.val_zero] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact ih h.2 hi
    · exact h.1

/- Each constraint yields a vector whose dot product with the weights
must be nonnegative (or strictly positive). If this vector is everywhere
nonpositive we can close (strict case), or delete a ray where it is
strictly negative since the corresponding weight must vanish. -/
def Diff.fail (r : Diff) (n : ℕ) : Bool :=
  r.strict && nonpos n r.v

theorem Diff.fail_ok {r : Diff} {n} (hw : ∀ i, 0 ≤ w i)
    (hr : Rel r.strict 0 (dot n w r.v)) (h : r.fail n) : False := by
  rw [Diff.fail, Bool.and_eq_true] at h
  rw [h.1] at hr
  have : dot n w r.v ≤ 0 :=
    sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i) (nonpos_ok h.2 i (mem_range.mp hi))
  exact (not_lt_of_ge this) hr

def Diff.prune (r : Diff) (n i : ℕ) : Bool :=
  !(n.ble i) && nonpos n r.v && !(Z.zero.ble (r.v i))

theorem Diff.prune_ok {r : Diff} {n i} (hw : ∀ i, 0 ≤ w i)
    (hr : Rel r.strict 0 (dot n w r.v)) (h : r.prune n i) : w i = 0 := by
  simp only [Diff.prune, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Nat.ble_eq, Z.ble_eq, Z.val_zero, not_le] at h
  by_contra hne
  have : dot n w r.v < 0 := sum_neg'
    (fun j hj => mul_nonpos_of_nonneg_of_nonpos (hw j) (nonpos_ok h.1.2 j (mem_range.mp hj)))
    ⟨i, mem_range.mpr h.1.1, mul_neg_of_pos_of_neg ((hw i).lt_of_ne (Ne.symm hne)) h.2⟩
  exact not_lt_of_ge hr.le this

/-! ## Certificates -/

def Refuted (s : Scale) (env : Env) (k : ℕ) (fs : List Fact) : Prop :=
  ∀ more : Env, more.length = k → ¬ Holds s (more.reverse ++ env) fs

/-- A certificate of infeasibility. `k` variables have yet to be
introduced (by a ternary split: zero, positive small, positive large).
A certificate with `k = 0` refutes a given list of constraints within a
given cone by local tests, pruning, and splitting. -/
structure Cert (k : ℕ) where
  check : List Fact → ℕ → Cone → Bool
  ok : ∀ s {fs d env c w}, Model d env c w → check fs d c → Refuted s env k fs

namespace Cert

def fail (k : ℕ) : Cert 0 where
  check fs d c := (lookup fs d c k).fail c.n
  ok _ _ _ _ _ _ hm h more hmore hf := by
    simp at hmore; subst more
    exact Diff.fail_ok hm.nonneg (lookup_ok hm hf _) h

def prune (k i : ℕ) (next : Cert 0) : Cert 0 where
  check fs d c := (lookup fs d c k).prune c.n i && next.check fs d (c.delete i)
  ok s _ _ _ _ _ hm h more hmore hf := by
    simp at hmore; subst more
    rw [Bool.and_eq_true] at h
    have hi := Diff.prune_ok hm.nonneg (lookup_ok hm hf _) h.1
    exact next.ok s (hm.delete hi) h.2 [] rfl hf

def split (i j a b : ℕ) (left right : Cert 0) : Cert 0 where
  check fs d c :=
    decide (i < c.n ∧ j < c.n ∧ i ≠ j ∧ 0 < a ∧ 0 < b) &&
    left.check fs d (c.split i j a b) && right.check fs d (c.split j i b a)
  ok s _ _ _ _ w hm h := by
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi, hj, ne, ha, hb⟩, hl⟩, hr⟩ := h
    rcases le_total (w j * a) (w i * b) with he | he
    · obtain ⟨_, h⟩ := hm.split hi hj ne hb he
      exact left.ok s h hl
    · obtain ⟨_, h⟩ := hm.split hj hi ne.symm ha he
      exact right.ok s h hr

def addVar (k : ℕ) (center : Z) (zero lo hi : Cert k) : Cert (k + 1) where
  check fs d c :=
    zero.check fs d (c.add none) &&
    lo.check fs d (c.extend center ⟨0, 1⟩) &&
    hi.check fs d (c.extend center ⟨1, 0⟩)
  ok s _ d _ _ _ hm h more hmore hf := by
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    cases more with
    | nil => simp at hmore
    | cons x xs =>
      simp at hmore
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at hf
      rcases x.2.eq_or_lt with hx | hx
      · exact zero.ok s (hm.add (x := x) (v := none) hx.symm) h.1.1 xs hmore hf
      rcases le_total (den d * Real.log x.1) center.val with he | he
      · obtain ⟨_, h'⟩ := hm.extend x hx center ⟨0, 1⟩ _ (sub_nonneg.mpr he)
          (by simp [Z.val])
        exact lo.ok s h' h.1.2 xs hmore hf
      · obtain ⟨_, h'⟩ := hm.extend x hx center ⟨1, 0⟩ _ (sub_nonneg.mpr he)
          (by simp [Z.val])
        exact hi.ok s h' h.2 xs hmore hf

end Cert

theorem proves (f : Fact) (fs : List Fact) (k d : ℕ) (c : Cert k)
    (hc : c.check (f.flip :: fs) d .start)
    (s : Scale) (env : Env) (hf : Holds s env fs) (hk : env.length = k) :
    f.holds s env := by
  have h := c.ok s (.start d) hc env.reverse (by simpa)
  rw [List.reverse_reverse, List.append_nil] at h
  have hn : ¬f.flip.holds s env := fun h' => h ⟨h', hf⟩
  simp only [Fact.holds, Fact.flip] at hn ⊢
  generalize f.strict = b at hn ⊢
  cases b
  · exact le_of_not_gt hn
  · exact lt_of_not_ge hn

theorem cons (s env f fs) (h : Fact.holds f s env) (hs : Holds s env fs) :
    Holds s env (f :: fs) := ⟨h, hs⟩

def nn (x : ℝ) (hx : 0 ≤ x) : NN := ⟨x, hx⟩

theorem nn_of_rel (s : Scale) (x : ℝ) (q : Coeff) (b : Bool) (h : Rel b (q.val s) x) :
    0 ≤ x := (q.nonneg s).trans h.le

end HarmonicTransfer.ConeCertificate

end

end OAI.MathematicalPhysics.NavierStokes
