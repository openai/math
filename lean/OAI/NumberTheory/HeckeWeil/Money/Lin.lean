module
public meta import OAI.NumberTheory.HeckeWeil.Money.Simplex
public import Mathlib.Basic.Real.Basic

/-!
# Sparse Farkas proofs

A purse (binary tree) keeps a balance for each variable. We prove, for each
summand in an infeasibility certificate, that adding it to the purse
increases total balance. At least one increase is strict. The last purse
is by construction definitionally the first.
-/

@[expose] public section
namespace OAI.NumberTheory.HeckeWeil.Money
noncomputable section

def scale (k : ℕ) (x : ℝ) : ℝ := k * x

/-- Paying amount `x`, with weight `k`, can move the balance from `a` to `b`. -/
def Pay (k : ℕ) (a b x : ℝ) : Prop := b = a + scale k x

theorem payLeaf (m k : ℕ) (x : ℝ) : Pay k (scale m x) (scale (Nat.add m k) x) x := by
  change ↑(m + k) * x = (m : ℝ) * x + (k : ℝ) * x
  rw [Nat.cast_add, add_mul]

theorem payZero (k : ℕ) (a : ℝ) : Pay k a a 0 := by simp [Pay, scale]

theorem payLeft (k : ℕ) (a b c x : ℝ) (h : Pay k a b x) : Pay k (a + c) (b + c) x := by
  unfold Pay at *
  rw [h, add_right_comm]

theorem payRight (k : ℕ) (a b c x : ℝ) (h : Pay k a b x) : Pay k (c + a) (c + b) x := by
  unfold Pay at *
  rw [h, add_assoc]

theorem payPlus (k : ℕ) (a b c x y : ℝ) (h : Pay k a b x) (g : Pay k b c y) :
    Pay k a c (x + y) := by
  unfold Pay scale at *
  rw [g, h, mul_add, add_assoc]

theorem payNeg (k : ℕ) (a b x : ℝ) (h : Pay k b a x) : Pay k a b (-x) := by
  unfold Pay scale at *
  rw [h, mul_neg, add_neg_cancel_right]

theorem payScale (k l : ℕ) (a b x : ℝ) (h : Pay (Nat.mul k l) a b x) : Pay k a b (scale l x) := by
  change b = a + ↑(k * l) * x at h
  rw [Nat.cast_mul, mul_assoc] at h
  exact h

theorem payLe (k : ℕ) (a b c x y : ℝ) (h : Pay k b a x) (g : Pay k b c y) (p : x ≤ y) : a ≤ c := by
  unfold Pay scale at h g
  rw [h, g]
  exact add_le_add_right (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _)) _

theorem payLt (k : ℕ) (a b c x y : ℝ) (h : Pay k.succ b a x) (g : Pay k.succ b c y)
    (p : x < y) : a < c := by
  unfold Pay scale at h g
  rw [h, g]
  exact add_lt_add_right (mul_lt_mul_of_pos_left p (Nat.cast_pos.mpr (Nat.succ_pos _))) _

theorem stepLL (a b c : ℝ) : a ≤ b → b ≤ c → a ≤ c := le_trans
theorem stepLT (a b c : ℝ) : a ≤ b → b < c → a < c := lt_of_le_of_lt
theorem stepTL (a b c : ℝ) : a < b → b ≤ c → a < c := lt_of_lt_of_le
theorem stepTT (a b c : ℝ) : a < b → b < c → a < c := lt_trans

theorem weakenEq (x y : ℝ) : x = y → x ≤ y := le_of_eq
theorem flipEq (x y : ℝ) : x = y → y ≤ x := ge_of_eq
theorem crash (x : ℝ) : x < x → False := lt_irrefl x

end

meta section
open Lean Qq

def zeroE : Expr := q((0 : ℝ))
def oneE : Expr := q((1 : ℝ))
def plusE : Expr := q(HAdd.hAdd : ℝ → ℝ → ℝ)
def negE : Expr := q(Neg.neg : ℝ → ℝ)
def leE : Expr := q(LE.le : ℝ → ℝ → Prop)
def ltE : Expr := q(LT.lt : ℝ → ℝ → Prop)
def eqE : Expr := q(@Eq ℝ)
def rflTrue : Expr := q(Eq.refl true)

def scaleE (k : Nat) (x : Expr) : Expr := mkApp2 (mkConst ``scale) (mkRawNatLit k) x

/-- Real linear expression syntax. -/
inductive Lin where
| zero
| var (x : Nat)
| add (l r : Lin)
| neg (t : Lin)
| mul (k : Nat) (t : Lin)
  deriving Inhabited, Repr, BEq, Hashable

instance : OfNat Lin 0 := ⟨.zero⟩
instance : Add Lin := ⟨.add⟩
instance : Neg Lin := ⟨.neg⟩
instance : Coe Nat Lin := ⟨.var⟩

def Lin.expr (v : Nat → Expr) : Lin → Expr
| .zero => zeroE
| .var x => v x
| .add l r => mkApp2 plusE (l.expr v) (r.expr v)
| .neg t => mkApp negE (t.expr v)
| .mul k t => scaleE k (t.expr v)

/-- Collect (variable, coefficient) pairs onto `acc`, scaled by the integer factor.
One entry per variable *occurrence*, including for zero coefficients. -/
def Lin.vec : Lin → Int → Vec → Vec
| .zero, _, acc => acc
| .var x, k, acc => (x, (k : Rat)) :: acc
| .add l r, k, acc => l.vec k (r.vec k acc)
| .neg t, k, acc => t.vec (-k) acc
| .mul m t, k, acc => t.vec (k * m) acc

def Lin.eval (v : Nat → Rat) : Lin → Rat
| .zero => 0
| .var x => v x
| .add l r => l.eval v + r.eval v
| .neg t => -(t.eval v)
| .mul k t => k * t.eval v

/-- Comparison of two real linear expressions. -/
structure Fact where
  rel : Rel
  l : Lin
  r : Lin
  deriving Inhabited, Repr, BEq

instance : Hashable Rel where
  hash | .eq => 1 | .le => 2 | .lt => 3

instance : Hashable Fact := ⟨fun f => hash (f.rel, f.l, f.r)⟩

def Fact.eq (l r : Lin) : Fact := ⟨.eq, l, r⟩
def Fact.le (l r : Lin) : Fact := ⟨.le, l, r⟩
def Fact.lt (l r : Lin) : Fact := ⟨.lt, l, r⟩

def Rel.expr : Rel → Expr
| .le => leE
| .lt => ltE
| .eq => eqE

def Fact.expr (v : Nat → Expr) (f : Fact) := mkApp2 f.rel.expr (f.l.expr v) (f.r.expr v)

def Fact.vec (f : Fact) := f.l.vec (-1) (f.r.vec 1 [])
def Simplex.tell (s : Simplex) (f : Fact) := s.add f.vec f.rel

def Fact.eval (v : Nat → Rat) (f : Fact) : Bool :=
  let a := f.l.eval v
  let b := f.r.eval v
  match f.rel with
  | .le => a ≤ b
  | .lt => a < b
  | .eq => a == b

namespace Farkas

/-- Binary tree wallet; amount at a variable `x` contributes `amt * x` to the total. -/
inductive Purse where
| cell (amt : Nat) (x : Expr)
| node (threshold : Nat) (l r : Purse) (total : Expr)
  deriving Inhabited

def Purse.total : Purse → Expr
| .cell amt x => scaleE amt x
| .node _ _ _ t => t

def join (threshold : Nat) (l r : Purse) : Purse :=
  .node threshold l r (mkApp2 plusE l.total r.total)

partial def init (v : Nat → Expr) (amts : Array (Nat × Nat)) (lo hi : Nat) : Purse :=
  if lo + 1 == hi then
    let (x, k) := amts[lo]!
    .cell k (v x)
  else if lo >= hi then
    .cell 0 zeroE
  else
    let mid := (lo + hi) / 2
    join amts[mid]!.1 (init v amts lo mid) (init v amts mid hi)

structure Motion where
  purse : Purse
  x : Expr
  pf : Expr
  deriving Inhabited

/-- New purse and proof of Pay (backwards if subtracting). -/
def payVar (id k : Nat) (sub : Bool) (p : Purse) : Motion :=
  match p with
  | .cell amt x =>
    let after := if sub then amt - k else amt + k
    let low := if sub then after else amt
    ⟨.cell after x, x, mkApp3 (mkConst ``payLeaf) (mkRawNatLit low) (mkRawNatLit k) x⟩
  | .node t l r _ =>
    if id < t then
      let m := payVar id k sub l
      let (a, b) := if sub then (m.purse.total, l.total) else (l.total, m.purse.total)
      ⟨join t m.purse r, m.x,
        mkApp6 (mkConst ``payLeft) (mkRawNatLit k) a b r.total m.x m.pf⟩
    else
      let m := payVar id k sub r
      let (a, b) := if sub then (m.purse.total, r.total) else (r.total, m.purse.total)
      ⟨join t l m.purse, m.x,
        mkApp6 (mkConst ``payRight) (mkRawNatLit k) a b l.total m.x m.pf⟩

def payLin (e : Lin) (k : Nat) (sub : Bool) (p : Purse) : Motion :=
  match e with
  | .zero => ⟨p, zeroE, mkApp2 (mkConst ``payZero) (mkRawNatLit k) p.total⟩
  | .var id => payVar id k sub p
  | .add l r =>
    let (a, b, c, m, n, q) :=
      if sub then
        let n := payLin r k sub p
        let m := payLin l k sub n.purse
        (m.purse.total, n.purse.total, p.total, m, n, m.purse)
      else
        let m := payLin l k sub p
        let n := payLin r k sub m.purse
        (p.total, m.purse.total, n.purse.total, m, n, n.purse)
    ⟨q, mkApp2 plusE m.x n.x,
      mkApp8 (mkConst ``payPlus) (mkRawNatLit k) a b c m.x n.x m.pf n.pf⟩
  | .neg e' =>
    let m := payLin e' k (!sub) p
    let (a, b) := if sub then (m.purse.total, p.total) else (p.total, m.purse.total)
    ⟨m.purse, mkApp negE m.x, mkApp5 (mkConst ``payNeg) (mkRawNatLit k) a b m.x m.pf⟩
  | .mul d e' =>
    let m := payLin e' (k * d) sub p
    let (a, b) := if sub then (m.purse.total, p.total) else (p.total, m.purse.total)
    ⟨m.purse, scaleE d m.x,
      mkApp6 (mkConst ``payScale) (mkRawNatLit k) (mkRawNatLit d) a b m.x m.pf⟩

structure Step where
  purse : Purse
  strict : Bool
  pf : Expr
  deriving Inhabited

/-- Pay `wt * (rhs − lhs)` for this constraint; prove the balance increases.
First pay `-k * lhs`, then `k * rhs`, for `k` the unsigned weight
(and with `lhs`/`rhs` swapped in case of negative weight on an equality). -/
def step (fact : Fact) (wt : Int) (pf : Expr) (p : Purse) : Step :=
  let k := wt.natAbs
  let neg := wt < 0
  let m := payLin (if neg then fact.r else fact.l) k true p
  let n := payLin (if neg then fact.l else fact.r) k false m.purse
  let strict := fact.rel == .lt
  let pf :=
    if fact.rel != .eq then pf
    else if neg then mkApp3 (mkConst ``flipEq) n.x m.x pf
    else mkApp3 (mkConst ``weakenEq) m.x n.x pf
  ⟨n.purse, strict, mkApp9 (mkConst (if strict then ``payLt else ``payLe))
    (mkRawNatLit (if strict then k - 1 else k)) p.total m.purse.total n.purse.total
    m.x n.x m.pf n.pf pf⟩

partial def total (xs : Array (Fact × Int × Expr)) (lo hi : Nat) (p : Purse) : Step :=
  if lo + 1 >= hi then
    let (f, w, pf) := xs[lo]!
    step f w pf p
  else
    let mid := (lo + hi) / 2
    let a := total xs lo mid p
    let b := total xs mid hi a.purse
    let name := match a.strict, b.strict with
      | true, true => ``stepTT
      | true, false => ``stepTL
      | false, true => ``stepLT
      | false, false => ``stepLL
    ⟨b.purse, a.strict || b.strict,
      mkApp5 (mkConst name) p.total a.purse.total b.purse.total a.pf b.pf⟩

/-- Start with sufficient amounts to never underflow: for each occurrence
of a variable in the certificate, budget separately for its withdrawal if any. -/
def initial (v : Nat → Expr) (xs : Array (Fact × Int × Expr)) : Purse := Id.run do
  let mut bals : Std.HashMap Nat Nat := {}
  for (f, w, _) in xs do
    for (x, k) in f.vec do
      let debit := (-(w * k.num)).toNat
      bals := bals.insert x (bals.getD x 0 + debit)
  let amts := bals.toArray.qsort (·.1 < ·.1)
  return init v amts 0 amts.size

/-- Given facts and proofs, and infeasibility weights, prove False.
Requires a strict row, positive weights (except possibly for equations),
and formal zero weighted sum. -/
def prove (v : Nat → Expr) (xs : Array (Fact × Rat × Expr)) : Expr :=
  let d := xs.foldl (fun n t => n.lcm t.2.1.den) 1
  let zs := xs.map fun (f, k, e) => (f, k.num * ((d / k.den : Nat) : Int), e)
  let p := initial v zs
  let st := total zs 0 zs.size p
  mkApp2 (mkConst ``crash) p.total st.pf

end Farkas
end
end OAI.NumberTheory.HeckeWeil.Money
