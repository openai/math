module
public import OAI.NumberTheory.HeckeWeil.Money.Logs

/-!
# Bridges between value and log

A bridge says: if amounts are positive, a comparison between them implies
the corresponding comparison between log prices (equivalently we can
reason in the other direction). Amounts can be dyadically scaled.

Each `Violation` is directional: a debt and credit, both positive in
value, where (after some scaling):
* the credit pays off the debt in value but not in log; or
* pays with surplus in value but ties it in log (`strict`).

So a coherent model couldn't have this. We can cut it off by a very
sparse rule. In particular, violations can feature huge disparities in the
two logs, without a tangent being needed at such scales. For tangents,
we separately add some powers-of-two tangents, e.g. to capture some
exponential growth.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money
open NormLemma

namespace Bridge

/-- A priced amount. p its sign test, x the amount, l the log price. -/
structure Rate (p : Prop) (x l : ℝ) : Prop where
  pos : p ↔ 0 < x
  price : 0 < x → Real.log x = l

theorem right (x : ℝ) : Rate (0 < x) x (Real.log x) :=
  ⟨.rfl, fun _ => rfl⟩

theorem left (x : ℝ) : Rate (x < 0) (-x) (Real.log x) :=
  ⟨neg_pos.symm, fun _ => Real.log_neg_eq_log _⟩

theorem dyadic_log (k : ℕ) :
    Real.log (2 ^ k) = scale k (Real.log (qp 1 0)) := by
  rw [two_eq]; exact Real.log_pow _ _

theorem dyadic_scale (k : ℕ) (x : ℝ) : scale (cPow 2 k) x = 2 ^ k * x := by
  simp [scale, cPow_eq]

theorem dyadic (p : Prop) (x l : ℝ) (h : Rate p x l) (k : ℕ) :
    Rate p (scale (cPow 2 k) x) (scale k (Real.log (qp 1 0)) + l) := by
  rw [dyadic_scale]
  have e := mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ k) (b := x)
  refine ⟨h.pos.trans e.symm, fun hx => ?_⟩
  rw [Real.log_mul (by positivity) (e.mp hx).ne', dyadic_log, h.price (e.mp hx)]

theorem cmpLe (p : Prop) (x l : ℝ) (h : Rate p x l)
    (q : Prop) (y m : ℝ) (g : Rate q y m) (hp : p) (e : x ≤ y) : l ≤ m := by
  have hx := h.pos.mp hp
  rw [← h.price hx, ← g.price (hx.trans_le e)]
  exact Real.log_le_log hx e

theorem cmpLt (p : Prop) (x l : ℝ) (h : Rate p x l)
    (q : Prop) (y m : ℝ) (g : Rate q y m) (hp : p) (e : x < y) : l < m := by
  have hx := h.pos.mp hp
  rw [← h.price hx, ← g.price (hx.trans e)]
  exact Real.log_lt_log hx e

theorem pay (p : Prop) (x l : ℝ) (h : Rate p x l)
    (q : Prop) (y m : ℝ) (g : Rate q y m) (hp : p) (e : x ≤ y) : q :=
  g.pos.mpr ((h.pos.mp hp).trans_le e)

theorem tangent (p : Prop) (x l : ℝ) (h : Rate p x l) (k : ℕ) (hp : p) :
    scale (cPow 2 k) (l + 1 + -scale k (Real.log (qp 1 0))) ≤ x := by
  have hx := h.pos.mp hp
  rw [dyadic_scale, ← dyadic_log, ← h.price hx]
  have hy : (0 : ℝ) < 2 ^ k := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne', le_sub_iff_add_le, le_div_iff₀ hy] at h
  linarith

meta section
open Lean

structure Point extends Port where
  neg : Bool
  a : Rat -- |model value|
  b : Rat -- model log, relative to log2
  deriving Inhabited

/-- Port values extracted from a homogeneous simplex model. -/
structure Sample where
  L : Rat
  one : Rat
  /-- point indexed by id (non-ports: default) -/
  pts : Array Point
  deriving Inhabited

def sample (w : World) (v : Nat → Rat) : Sample :=
  let l := v w.L
  { L := l
    one := v 1
    pts := w.ports.foldl (fun pts p =>
      let a := v p.x
      pts.set! p.x { toPort := p, neg := a < 0, a := if a < 0 then -a else a, b := v p.l / l })
      (.replicate w.arena.terms.size default) }

/-- Certified `Rate` with amount and log represented as linear forms. -/
structure Ticket where
  pos : Fact
  amt : Lin
  log : Lin
  pf : Expr

def Ticket.args (w : World) (t : Ticket) :=
  let v := w.arena.v
  #[t.pos.expr v, t.amt.expr v, t.log.expr v, t.pf]

def ticket (w : World) (p : Point) (k : Nat := 0) : Ticket := Id.run do
  let x := Lin.ofId p.x
  let pf := mkApp (mkConst (if p.neg then ``left else ``right)) (w.arena.v p.x)
  let t : Ticket := {
    pos := if p.neg then .lt x 0 else .lt 0 x
    amt := if p.neg then -x else x
    log := .var p.l
    pf
  }
  if k == 0 then return t
  return { t with
    amt := .mul (2 ^ k) t.amt
    log := .add (.mul k (.var w.L)) t.log
    pf := mkApp (mkAppN (mkConst ``dyadic) (t.args w)) (mkRawNatLit k)
  }

structure Violation where
  debt : Point
  credit : Point
  /-- Scale credit relative to debt by `2^shift`. -/
  shift : Int
  strict : Bool
  deriving Inhabited

def Violation.rules (w : World) (v : Violation) : Rule × Rule :=
  let d := ticket w v.debt (-v.shift).toNat
  let c := ticket w v.credit v.shift.toNat
  let args := d.args w ++ c.args w
  let rel := if v.strict then Rel.lt else .le
  let f := mkAppN (mkConst (if v.strict then ``cmpLt else ``cmpLe)) args
  let g := mkAppN (mkConst ``pay) args
  ({ out := ⟨rel, d.log, c.log⟩, deps := #[d.pos, ⟨rel, d.amt, c.amt⟩], pf := mkAppN f },
   { out := c.pos, deps := #[d.pos, .le d.amt c.amt], pf := mkAppN g, skipLP := true })

def slope (w : World) (p : Point) (k : Nat) : Rule :=
  let t := ticket w p
  let f := mkApp (mkAppN (mkConst ``tangent) (t.args w)) (mkRawNatLit k)
  { out := .le (.mul (2 ^ k) ((t.log + .var 1) + -(.mul k (.var w.L)))) t.amt
    deps := #[t.pos]
    pf := mkAppN f }

/-- Try comparison at fixed shift (expected small). -/
def check (d c : Point) (k : Int) : Option Violation := Id.run do
  if d.a == 0 || c.a == 0 then return none
  let b := c.b + k
  if d.b < b then return none
  let u := d.a * (2 ^ (-k).toNat)
  let v := c.a * (2 ^ k.toNat)
  if v < u || (v == u && d.b == b) then return none
  return some ⟨d, c, k, d.b == b⟩

/-- Look for a violated bridge in a range of dyadic shifts,
favoring shifts near a target. -/
def around (d c : Point) (target lo hi : Int) : Option Violation := do
  let stop := min hi (d.b - c.b).floor
  if stop < lo then none
  else
    let k := min (max lo target) stop
    if let some v := check d c k then return v
    if k == stop then none else check d c stop

def slopeViolation (s : Sample) (p : Point) (k : Nat) : Bool :=
  let b := (p.b - k) * s.L + s.one
  0 < p.a && p.a < 2 ^ k * b

def tangent? (s : Sample) (p : Point) (cap : Nat := 128) : Option Nat := Id.run do
  if p.a == 0 || p.b < -2 then return none
  let k := min cap p.b.floor.toNat
  if p.b > 8 then
    let j := min cap (p.b.floor.toNat / 2)
    if slopeViolation s p j then return some j
  if slopeViolation s p k then return some k
  if k < cap && slopeViolation s p (k + 1) then return some (k + 1)
  return none

end
end Bridge
end OAI.NumberTheory.HeckeWeil.Money
