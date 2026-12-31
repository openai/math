module

public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Attr
public meta import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated

/-!
# Tropical solver: proof production

This file contains

* lemmas for certifying linear programming conflicts,
* other lemmas used in proof production by `trop`,
* the metaprogram translating to the separated scalar language.

Most certification lemmas are
short and allow the solver to explain a step with one lemma application.
An important exception is certifying linear programming duals. Here we use
proof by reflection, with a particularly cheap encoding.

## Linear programming certificates

Each column of the LP corresponds to a real number (`env i`), typically
the log of a tropical variable. Given some sparse linear inequalities on
them, we take a nonnegative integer combination. The result is `0 < L`
where `L` should vanish formally. To check, we use Kronecker substitution:
substitute `b^i` for column `i` for a sufficiently large natural `b`.
We compute three naturals: positive and negative parts of the result,
and a crude bound on the coefficients to be compared to `b`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace Tropical.Trop.Internal

open Finset

/-- Data for a homogeneous integer linear form, packaged to support reflection.
When we construct such data, we'll want `eval` to be literally the desired
expression in the columns, and `plus`, `minus`, `cost` fast for kernel reduction. -/
structure L where
  eval : (ℕ → ℝ) → ℝ
  plus : ℕ → ℕ
  minus : ℕ → ℕ
  cost : ℕ
  sound (e : ℕ → ℝ) (b : ℕ) :
    ∃ N, ∀ n ≥ N, ∃ p q : ℕ → ℕ,
      plus b = ∑ i ∈ range n, p i * b ^ i ∧
      minus b = ∑ i ∈ range n, q i * b ^ i ∧
      eval e = ∑ i ∈ range n, ((p i : ℝ) - q i) * e i ∧
      ∀ i, p i ≤ cost ∧ q i ≤ cost

namespace L

def zero : L where
  eval _ := 0
  plus _ := 0
  minus _ := 0
  cost := 0
  sound _ _ := ⟨0, fun _ _ => ⟨fun _ => 0, fun _ => 0, by simp⟩⟩

def atom (j : ℕ) : L where
  eval e := e j
  plus b := Nat.pow b j
  minus _ := 0
  cost := 1
  sound _ b := by
    refine ⟨j + 1, fun n hn => ⟨fun i => if i = j then 1 else 0, fun _ => 0, ?_⟩⟩
    change b ^ j = _ ∧ _
    simp [ite_mul, show j < n from hn]
    intro; split <;> decide

def add (x y : L) : L where
  eval e := x.eval e + y.eval e
  plus b := Nat.add (x.plus b) (y.plus b)
  minus b := Nat.add (x.minus b) (y.minus b)
  cost := Nat.add x.cost y.cost
  sound e b := by
    obtain ⟨N, h⟩ := x.sound e b
    obtain ⟨M, k⟩ := y.sound e b
    refine ⟨max N M, fun n hn => ?_⟩
    obtain ⟨p, q, hp, hq, hx, hc⟩ := h n ((le_max_left ..).trans hn)
    obtain ⟨r, s, hr, hs, hy, hd⟩ := k n ((le_max_right ..).trans hn)
    refine ⟨fun i => p i + r i, fun i => q i + s i, ?_, ?_, ?_, fun i =>
      ⟨Nat.add_le_add (hc i).1 (hd i).1, Nat.add_le_add (hc i).2 (hd i).2⟩⟩
    · rw [hp, hr]; simp_rw [add_mul, sum_add_distrib]; rfl
    · rw [hq, hs]; simp_rw [add_mul, sum_add_distrib]; rfl
    · rw [hx, hy, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by simp only [Nat.cast_add]; ring

def neg (x : L) : L where
  eval e := -x.eval e
  plus := x.minus
  minus := x.plus
  cost := x.cost
  sound e b := by
    obtain ⟨N, h⟩ := x.sound e b
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨p, q, hp, hq, hx, hc⟩ := h n hn
    refine ⟨q, p, hq, hp, ?_, fun i => (hc i).symm⟩
    simp_rw [hx, ← sum_neg_distrib, ← neg_mul, neg_sub]

def scale (z : ℕ) (x : L) : L where
  eval e := z * x.eval e
  plus b := Nat.mul z (x.plus b)
  minus b := Nat.mul z (x.minus b)
  cost := Nat.mul z x.cost
  sound e b := by
    obtain ⟨N, h⟩ := x.sound e b
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨p, q, hp, hq, hx, hc⟩ := h n hn
    refine ⟨fun i => z * p i, fun i => z * q i, ?_, ?_, ?_, fun i =>
      ⟨Nat.mul_le_mul_left z (hc i).1, Nat.mul_le_mul_left z (hc i).2⟩⟩
    · simp_rw [hp, mul_assoc, ← mul_sum]; rfl
    · simp_rw [hq, mul_assoc, ← mul_sum]; rfl
    · rw [hx, mul_sum]
      exact sum_congr rfl fun _ _ => by simp only [Nat.cast_mul]; ring

def copy (x : L) (v : (ℕ → ℝ) → ℝ) (h : ∀ e, v e = x.eval e) : L :=
  { x with
    eval := v
    sound e b := by rw [h]; exact x.sound e b }

def sub (x y : L) : L where
  eval e := x.eval e - y.eval e
  plus b := Nat.add (x.plus b) (y.minus b)
  minus b := Nat.add (x.minus b) (y.plus b)
  cost := Nat.add x.cost y.cost
  sound e b := by rw [sub_eq_add_neg]; exact (x.add y.neg).sound e b

def scaleZ (z : ℤ) (x : L) : L :=
  let y := match z with
    | .ofNat n => scale n x
    | .negSucc n => (scale n.succ x).neg
  y.copy (fun e => z * x.eval e) fun e => by
    dsimp only [y]; cases z <;> simp [scale, neg]
    ring

private lemma unique {b n : ℕ} {p q : ℕ → ℕ}
    (h : (∑ i ∈ range n, p i * b ^ i) = ∑ i ∈ range n, q i * b ^ i)
    (hc : ∀ i, p i < b ∧ q i < b) :
    ∀ i < n, p i = q i := by
  let a (i : Fin n) : Fin b := ⟨p i, (hc i).1⟩
  let d (i : Fin n) : Fin b := ⟨q i, (hc i).2⟩
  have eq : a = d := by
    apply finFunctionFinEquiv.injective
    apply Fin.ext
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    rw [sum_range, sum_range] at h
    exact h
  exact fun i hi => congrArg Fin.val (congrFun eq ⟨i, hi⟩)

def check (b : ℕ) (x : L) : Bool :=
  Nat.ble x.cost.succ b && Nat.beq (x.plus b) (x.minus b)

theorem conflict (e : ℕ → ℝ) (x : L) (hx : 0 < x.eval e)
    (b : ℕ) (ok : check b x = true) : False := by
  have hb := Bool.and_eq_true_iff.mp ok
  have hc : x.cost < b := Nat.le_of_ble_eq_true hb.1
  have he := Nat.eq_of_beq_eq_true hb.2
  obtain ⟨N, h⟩ := x.sound e b
  obtain ⟨p, q, hp, hq, heval, hpq⟩ := h N le_rfl
  rw [hp, hq] at he
  have heq := unique he fun i => ⟨(hpq i).1.trans_lt hc, (hpq i).2.trans_lt hc⟩
  refine hx.ne' ?_
  rw [heval]
  exact sum_eq_zero fun i hi => by rw [heq i (mem_range.mp hi), sub_self, zero_mul]

variable (e : ℕ → ℝ) (x y : L)

-- Leaf of a Farkas combination
lemma ofLE (h : x.eval e ≤ y.eval e) : 0 ≤ (y.sub x).eval e := sub_nonneg.mpr h
lemma ofLT (h : x.eval e < y.eval e) : 0 < (y.sub x).eval e := sub_pos.mpr h
lemma ofEQ (h : x.eval e = y.eval e) : 0 ≤ (y.sub x).eval e := sub_nonneg.mpr h.le
lemma ofEQ' (h : x.eval e = y.eval e) : 0 ≤ (x.sub y).eval e := sub_nonneg.mpr h.ge

lemma mulLE (hx : 0 ≤ x.eval e) (n : ℕ) : 0 ≤ (scale n x).eval e :=
  mul_nonneg (Nat.cast_nonneg _) hx
lemma mulLT (hx : 0 < x.eval e) (n : ℕ) : 0 < (scale n.succ x).eval e :=
  mul_pos (Nat.cast_pos.mpr n.succ_pos) hx

lemma plusLE (hx : 0 ≤ x.eval e) (hy : 0 ≤ y.eval e) : 0 ≤ (x.add y).eval e :=
  add_nonneg hx hy
lemma plusBoth (hx : 0 < x.eval e) (hy : 0 < y.eval e) : 0 < (x.add y).eval e :=
  add_pos hx hy
lemma plusLT (hx : 0 < x.eval e) (hy : 0 ≤ y.eval e) : 0 < (x.add y).eval e :=
  add_pos_of_pos_of_nonneg hx hy

end L

/-! ## Horn propagation -/

namespace Steps

open Real

lemma ok : true = true := rfl

variable (x y : ℝ)

lemma nn (h : 0 < x) : 0 ≤ x := h.le
lemma zero_nn : (0 : ℝ) ≤ 0 := le_rfl
lemma zero_no (h : (0 : ℝ) < 0) : False := lt_irrefl _ h
lemma one_pos : 0 < (1 : ℝ) := zero_lt_one

lemma le_nn (h : x ≤ y) (hx : 0 ≤ x) : 0 ≤ y := hx.trans h
lemma le_pos (h : x ≤ y) (hx : 0 < x) : 0 < y := hx.trans_le h
lemma le_log (h : x ≤ y) (hx : 0 < x) : log x ≤ log y := Real.log_le_log hx h

lemma lt_pos (h : x < y) (hx : 0 ≤ x) : 0 < y := hx.trans_lt h
lemma lt_log (h : x < y) (hx : 0 < x) : log x < log y := Real.log_lt_log hx h

lemma eq_le (h : x = y) : x ≤ y := h.le
lemma eq_ge (h : x = y) : y ≤ x := h.ge
lemma eq_log (h : x = y) : log x = log y := congrArg _ h

lemma ne_or (h : x ≠ y) : x < y ∨ y < x := lt_or_gt_of_ne h
lemma ne_zero_pos (h : x ≠ 0) (hx : 0 ≤ x) : 0 < x := hx.lt_of_ne h.symm
lemma zero_ne_pos (h : 0 ≠ x) (hx : 0 ≤ x) : 0 < x := hx.lt_of_ne h

lemma mul_nn (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := mul_nonneg hx hy
lemma mul_p (hx : 0 < x) (hy : 0 < y) : 0 < x * y := mul_pos hx hy
lemma left_p (h : 0 < x * y) (hy : 0 ≤ y) : 0 < x := pos_of_mul_pos_left h hy
lemma right_p (h : 0 < x * y) (hx : 0 ≤ x) : 0 < y := pos_of_mul_pos_right h hx
lemma mul_log (h : 0 < x * y) : log (x * y) = log x + log y :=
  Real.log_mul (left_ne_zero_of_mul h.ne') (right_ne_zero_of_mul h.ne')

lemma div_eq : x / y = x * y⁻¹ := div_eq_mul_inv ..

lemma inv_nn (h : 0 ≤ x) : 0 ≤ x⁻¹ := inv_nonneg.mpr h
lemma inv_p (h : 0 < x) : 0 < x⁻¹ := inv_pos.mpr h
lemma inv_b (h : 0 < x⁻¹) : 0 < x := inv_pos.mp h

lemma max_l : x ≤ max x y := le_max_left ..
lemma max_r : y ≤ max x y := le_max_right ..
lemma max_or : max x y ≤ x ∨ max x y ≤ y :=
  (max_choice x y).imp Eq.le Eq.le

lemma min_l : min x y ≤ x := min_le_left ..
lemma min_r : min x y ≤ y := min_le_right ..
lemma min_or : x ≤ min x y ∨ y ≤ min x y :=
  (min_choice x y).imp Eq.ge Eq.ge
lemma min_nn (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ min x y := le_min hx hy
lemma min_p (hx : 0 < x) (hy : 0 < y) : 0 < min x y := lt_min hx hy

/-! ## Powers and rational scalars -/

def Ratio (r : ℝ) (n : ℤ) (d : ℕ) : Prop := d * r = (n : ℝ)

structure Power (x y : ℝ) (n : ℤ) (d : ℕ) : Prop where
  nn : 0 ≤ x → 0 ≤ y
  pos : 0 < x → 0 < y
  back : 0 < y → 0 ≤ x → 0 < x
  row : 0 < x → d * log y = n * log x

lemma rpower (r : ℝ) (n : ℤ) (d : ℕ) (h : Ratio r n d)
    (hn : (n != 0) = true) : Power x (x ^ r) n d where
  nn hx := rpow_nonneg hx r
  pos hx := rpow_pos_of_pos hx r
  back hxy hx := by
    have hr : r ≠ 0 := by
      intro e
      unfold Ratio at h; rw [e, mul_zero] at h
      exact (bne_iff_ne.mp hn) (by exact_mod_cast h.symm)
    apply hx.lt_of_ne
    intro e
    exact hxy.ne' (by rw [← e, Real.zero_rpow hr])
  row hx := by rw [Real.log_rpow hx, ← mul_assoc, show _ = _ from h]

lemma sqrt_power : Power x (√x) 1 2 := by
  rw [Real.sqrt_eq_rpow]
  exact rpower _ _ _ _ (by unfold Ratio; norm_num) rfl

lemma sqrt_b (h : 0 < √x) : 0 < x := Real.sqrt_pos.mp h

lemma zpower (n : ℤ) (hn : (n != 0) = true) : Power x (x ^ n) n 1 := by
  have h : Ratio n n 1 := by simp [Ratio]
  simpa only [Real.rpow_intCast] using rpower x n n 1 h hn

lemma npower (n : ℕ) (hn : ((n : ℤ) != 0) = true) : Power x (x ^ n) n 1 := by
  simpa only [zpow_natCast] using zpower x n hn

lemma pow0 : x ^ (0 : ℕ) = 1 := pow_zero _
lemma zpow0 : x ^ (0 : ℤ) = 1 := zpow_zero _
lemma rpow0 (r : ℝ) (hr : r = 0) : x ^ r = 1 := by rw [hr, Real.rpow_zero]

lemma mul_l (r : ℝ) (n : ℤ) (d : ℕ) (h : Ratio r n d) :
    d * (r * x) = n * x := by rw [← mul_assoc, show _ = _ from h]

lemma mul_r (r : ℝ) (n : ℤ) (d : ℕ) (h : Ratio r n d) :
    d * (x * r) = n * x := by rw [mul_comm x]; exact mul_l x r n d h

lemma div_r (r : ℝ) (n : ℤ) (d : ℕ) (h : Ratio r⁻¹ n d) :
    d * (x / r) = n * x := by rw [div_eq_mul_inv]; exact mul_r x _ n d h

lemma rfl_row : x = x := rfl

/-! ## Logic -/

lemma not_le (h : ¬x ≤ y) : y < x := lt_of_not_ge h
lemma not_lt (h : ¬x < y) : y ≤ x := le_of_not_gt h

lemma cases_or (p q : Prop) (h : p ∨ q) (l : p → False) (r : q → False) : False :=
  h.elim l r

end Steps

end Tropical.Trop.Internal
end

/-!
## Metaprogramming: separated scalar coefficients

The rest of the file provides parsing of Laurent polynomials in separated
parameters, together with sign queries for the simplex solver. We reuse
the `Separate.Poly` arithmetic and build corresponding `Separate.Code`
expressions to certify the needed signs in the end.

As with `separate`, users should keep expressions and their polynomial
expansions modest. There are some heuristic size guards here too.
-/

public meta section
namespace Tropical.Trop.Internal

open Lean Meta Separate

def realE := mkConst ``Real
def okE := mkConst ``Steps.ok

def app (f : Name) (args : Array Expr) : Expr := mkAppN (mkConst f) args

def intE : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-- Guarded Laurent polynomial arithmetic mirroring the `Separate.Code`
operations (producing `none` on failure, rather than clearing the `ok` bit).
Also includes heuristic cutoffs in case of blowup. -/
structure P where
  poly : Poly
  deriving Inhabited

namespace P

def coeff (q : Separate.Q) : P := ⟨Poly.prep [] q []⟩
def int (n : Int) : P := coeff (.int n)
def rat (q : Rat) : P := coeff (.rat q)
def B (q : Rat) : P := ⟨[⟨[(q, 1)], .nat 1⟩]⟩

def check (p : Poly) : Option P := do
  guard (p.length ≤ 384)
  guard <| p.all fun a =>
    a.word.length ≤ 64 &&
    a.coeff.pos.log2 ≤ 32768 && a.coeff.neg.log2 ≤ 32768 &&
    a.coeff.den.log2 ≤ 32768
  return ⟨p⟩

def sign (p : P) := p.poly.sign?
def neg (p : P) : P := ⟨p.poly.neg⟩
def inv (p : P) : Option P := return ⟨← p.poly.inv?⟩
def add (p q : P) : Option P := check (p.poly.add q.poly)

def mul (p q : P) : Option P := do
  guard (p.poly.length * q.poly.length ≤ 512)
  check (p.poly.mul q.poly)

-- Use the same parenthesization as Code.pow (only modest exponents).
partial def pow (p : P) (n : Nat) : Option P := do
  if n == 0 then return int 1
  if n == 1 then return p
  let q ← p.pow (n / 2)
  let r ← q.mul q
  if n % 2 == 0 then return r
  r.mul p

end P

/-- Reified scalar (code of type `Separate.Code`) and its value in separated
arithmetic. `point?` is set (typically to a parameter point and separation
proof) when the scalar can depend on parameters. Such scalars can be combined
if parsed with the same parameter point. -/
structure Scalar where
  code : Expr
  val : P
  point? : Option (Expr × Expr) := none
  deriving Inhabited

namespace Scalar

def rational? (x : Scalar) : Option Rat := do
  guard x.point?.isNone
  match x.val.poly with
  | [] => some 0
  | [⟨[], c⟩] => some (Rat.divInt (Int.subNatNat c.pos c.neg) c.den)
  | _ => none

private def unary (f : Name) (g : P → Option P) (x : Scalar) : Option Scalar :=
  return ⟨app f #[x.code], ← g x.val, x.point?⟩

private def binary (f : Name) (g : P → P → Option P) (x y : Scalar) : Option Scalar :=
  return ⟨app f #[x.code, y.code], ← g x.val y.val, x.point? <|> y.point?⟩

def neg := unary ``Code.neg (some ∘ P.neg)
def inv := unary ``Code.inv P.inv
def add := binary ``Code.add P.add
def sub := binary ``Code.sub (fun x y => x.add y.neg)
def mul := binary ``Code.mul P.mul
def div := binary ``Code.div (fun x y => do x.mul (← y.inv))

def codeInt (n : Int) : Expr := app ``Code.int #[intE n]

def zero : Scalar := ⟨mkConst ``Code.zero, .int 0, none⟩

-- Subexpressions of types Nat/Int/Rat (such as a parameter index)
-- should be closed (up to local lets), modest computations.

def closed (e : Expr) : OptionT MetaM Expr := do
  -- Unfolding a local let can expose solved metavariables.
  let e ← instantiateMVars e
  let e ← if e.hasFVar then zetaReduce e else pure e
  let e ← instantiateMVars e
  guard (!e.hasFVar && !e.hasMVar)
  return e

private def bounded (n : Nat) : OptionT MetaM Nat := do
  guard (n.log2 ≤ 8192)
  return n

def asNat (e : Expr) : OptionT MetaM Nat := do
  let mut e := e
  for i in [:64] do
    let w ← withTransparency .all (whnf e)
    if let some n := w.consumeMData.rawNatLit? then return ← bounded (n + i)
    if w.isConstOf ``Nat.zero then return i
    let_expr Nat.succ k := w | failure
    e := k
  failure

def asInt (e : Expr) : OptionT MetaM Int := do
  match_expr ← withTransparency .all (whnf e) with
  | Int.ofNat n => return .ofNat (← asNat n)
  | Int.negSucc n => return .negSucc (← asNat n)
  | _ => failure

def asRat (e : Expr) : OptionT MetaM Rat := do
  if let some q ← liftM (m := MetaM) (getRatValue? e) then
    discard <| bounded q.num.natAbs
    discard <| bounded q.den
    return q
  let n := mkApp (mkConst ``Rat.num) e
  let d := mkApp (mkConst ``Rat.den) e
  return Rat.divInt (← asInt n) (← asNat d : Nat)

/-- Scalar parser for a fixed context. `point?`, if supplied, is a parameter
point (`Expr` of type `Params`) and a proof of separation there (only needed
when certifying signs). -/
structure Parser where
  cache : IO.Ref (Std.HashMap Expr (Option Scalar))
  point? : Option (Expr × Expr)

def mkParser : MetaM Parser := do
  let cache ← IO.mkRef ∅
  if let .some p ← trySynthInstance (mkConst ``Params) then
    if let .some h ← trySynthInstance (app ``Separated #[p]) then
      return ⟨cache, some (p, h)⟩
  return ⟨cache, none⟩

private def parseB (p : Parser) (x q : Expr) : OptionT MetaM Scalar := do
  let some (y, _) := p.point? | failure
  guard (← isDefEq x y)
  let q ← closed q
  return ⟨app ``Code.B #[q], .B (← asRat q), p.point?⟩

private def parseNat (n : Expr) (lit : Bool) : OptionT MetaM Scalar := do
  let n ← closed n
  let i ← asNat n
  let code :=
    if lit && i == 0 then mkConst ``Code.zero
    else if lit && i == 1 then mkConst ``Code.one
    else app ``Code.nat #[n]
  return ⟨code, .int i, none⟩

private def ofOption {α} (o : Option α) : OptionT MetaM α := OptionT.mk (pure o)

private def parseCore (p : Parser) (recur : Expr → OptionT MetaM Scalar) (e : Expr) :
    OptionT MetaM Scalar := do
  let binary (a b x y : Expr) (f : Scalar → Scalar → Option Scalar) : OptionT MetaM Scalar := do
    guard (← isDefEq a realE)
    guard (← isDefEq b realE)
    ofOption (f (← recur x) (← recur y))
  match_expr ← head e with
  | Params.B x q => parseB p x q
  | Params.S x q => ofOption (inv (← parseB p x q))
  | OfNat.ofNat _ n _ => parseNat n true
  | OfScientific.ofScientific _ _ m s n =>
    let m ← closed m
    let s ← closed s
    let n ← closed n
    let sw ← withTransparency .all (whnf s)
    let b := sw.isConstOf ``Bool.true
    guard (b || sw.isConstOf ``Bool.false)
    let k ← asNat n
    guard (k ≤ 512)
    let q : Rat := OfScientific.ofScientific (← asNat m) b k
    return ⟨app ``Code.sci #[m, s, n], .rat q, none⟩
  | NatCast.natCast _ _ n =>
    match_expr ← head n with
    | Params.K x q => parseB p x q
    | _ => parseNat n false
  | IntCast.intCast _ _ n =>
    let n ← closed n
    return ⟨app ``Code.int #[n], .int (← asInt n), none⟩
  | RatCast.ratCast _ _ n =>
    let n ← closed n
    return ⟨app ``Code.rat #[n], .rat (← asRat n), none⟩
  | Neg.neg _ _ x => ofOption (neg (← recur x))
  | Inv.inv _ _ x => ofOption (inv (← recur x))
  | HAdd.hAdd a b _ _ x y => binary a b x y add
  | HSub.hSub a b _ _ x y => binary a b x y sub
  | HMul.hMul a b _ _ x y => binary a b x y mul
  | HDiv.hDiv a b _ _ x y => binary a b x y div
  | HPow.hPow a b _ _ x n =>
    guard (← isDefEq a realE)
    guard (← isDefEq b (mkConst ``Nat))
    let s ← recur x
    let n ← closed n
    let i ← asNat n
    guard (i ≤ 10000)
    return ⟨app ``Code.pow #[s.code, n], ← ofOption (s.val.pow i), s.point?⟩
  | _ => failure

/-- Parse a real expression (canonical instances, no unassigned metavariables). -/
partial def parse (p : Parser) (e : Expr) : MetaM (Option Scalar) := withIncRecDepth do
  if let some s := (← p.cache.get)[e]? then return s
  let s ← (parseCore p (fun x => OptionT.mk (parse p x)) e).run
  p.cache.modify (·.insert e s)
  return s

/-- Proof of a known sign (`lt` if true, `eq` otherwise). -/
def certify (lt : Bool) (x y : Expr) (point? : Option (Expr × Expr) := none) : Expr :=
  -- Without separated parameters: use any suitable point internally,
  -- as the expressions don't depend on it.
  let (p, h) := point?.getD (mkConst ``Separate.point, mkConst ``Separate.point_separated)
  let test := mkConst (if lt then ``Test.lt else ``Test.eq)
  app ``Code.valid #[p, h, test, x, y, okE]

/-- Proof of `Steps.Ratio` given successful `rational?`. -/
def ratioProof (x : Scalar) (q : Rat) : Expr :=
  let d := app ``Code.nat #[mkRawNatLit q.den]
  let n := codeInt q.num
  certify false (app ``Code.mul #[d, x.code]) n

end Scalar
end Tropical.Trop.Internal

end

end OAI.Analysis.AsymptoticField
