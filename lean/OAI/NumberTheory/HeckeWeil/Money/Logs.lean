module
public import OAI.NumberTheory.HeckeWeil.Money.Products
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Logs of rationals

For literal rational constants, try to enforce multiplicative dependencies.
E.g., if we use both 10 and 100, we want log 100 to be exactly 2 log 10.
We split numerators/denominators into factors using gcds (with cutoffs).
In addition we give bounds for log 2 and (for remaining leaves) enclose a
power between consecutive powers of 2.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money
open NormLemma

theorem two_eq : qp 1 0 = 2 := by rw [qp_def]; norm_num

namespace LogConst

theorem lower :
    scale 6931 1 < scale 10000 (Real.log (qp 1 0)) := by
  rw [two_eq]; norm_num [scale]; linarith [Real.log_two_gt_d9]

theorem upper :
    scale 10000 (Real.log (qp 1 0)) < scale 6932 1 := by
  rw [two_eq]; norm_num [scale]; linarith [Real.log_two_lt_d9]

theorem ratLog (a b : ℕ) :
    Real.log (qp a b) = Real.log (qp a 0) + -Real.log (qp b 0) := by
  rw [← qp_nat, ← qp_nat, qp_def, Real.log_div (by positivity) (by positivity), sub_eq_add_neg]

theorem splitLog (n d k r : ℕ)
    (ok : (((cPow d.succ k).mul r.succ).beq n.succ) = true) :
    Real.log (qp n 0) = scale k (Real.log (qp d 0)) + Real.log (qp r 0) := by
  rw [cPow_eq] at ok
  have h : (n.succ : ℝ) = (d.succ : ℝ) ^ k * r.succ := by
    exact_mod_cast (Nat.eq_of_beq_eq_true ok).symm
  rw [← qp_nat, ← qp_nat, ← qp_nat, h, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rfl

theorem powBound (a b i j : ℕ) (ok : ((cPow a.succ i).ble (cPow b.succ j)) = true) :
    scale i (Real.log (qp a 0)) ≤ scale j (Real.log (qp b 0)) := by
  rw [cPow_eq, cPow_eq] at ok
  rw [← qp_nat, ← qp_nat, scale, scale, ← Real.log_pow, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast (Nat.le_of_ble_eq_true ok)

meta section
open Lean

/-- Extract copies of `d` from `n` (`n > 0`, `d > 1`). -/
partial def extract (n d : Nat) : Nat × Nat :=
  if n % d != 0 then (0, n)
  else
    let (k, r) := extract n (d * d)
    if r % d == 0 then (2 * k + 1, r / d) else (2 * k, r)

structure Table where
  /-- Current leaves (>1, pairwise coprime). -/
  leaves : List Nat := [2]
  /-- `(n, d, k, r)` means `n = d^k * r`, with both `d`, `r` smaller. -/
  splits : Array (Nat × Nat × Nat × Nat) := #[]
  split : Std.HashSet Nat := {}
  todo : List Nat := []
  deriving Inhabited

/-- Split n by proper nontrivial divisor d. Put the cofactor on worklist. -/
def Table.record (t : Table) (n d : Nat) : Table :=
  let (k, r) := extract n d
  { t with splits := t.splits.push (n, d, k, r), split := t.split.insert n, todo := r :: t.todo }

def overlap (n : Nat) : List Nat → Option (Nat × Nat)
| [] => none
| m :: ms =>
  let d := n.gcd m
  if d == 1 then overlap n ms else some (m, d)

def Table.insert (t : Table) (n : Nat) : Table := Id.run do
  if n ≤ 1 || t.split.contains n then return t
  let some (m, d) := overlap n t.leaves
    | return { t with leaves := n :: t.leaves }
  if n == m then return t
  if m == d then return t.record n d
  let t := t.record m d
  let t := if d == n then t else t.record n d
  return { t with todo := d :: t.todo, leaves := t.leaves.erase m }

partial def Table.finish (t : Table) : Table :=
  if t.splits.size > 500 then t
  else
    match t.todo with
    | [] => t
    | n :: ns => (Table.insert { t with todo := ns } n).finish

def pred (n : Nat) := mkRawNatLit (n - 1)

def bounds (L : Lin) (n : Nat) (ln : Lin) (db : Array Rule) : Array Rule :=
  if n ≤ 2 || n.log2 > 100000 then db
  else
    let k := max 1 (min 4096 (40000 / n.log2))
    let j := (n ^ k).log2
    let pf := fun a b u v => mkApp5 (mkConst ``powBound) (pred a) (pred b)
      (mkRawNatLit u) (mkRawNatLit v) rflTrue
    let kn := Lin.mul k ln
    let db := db.push (.unit (.le (.mul j L) kn) (pf 2 n j k))
    db.push (.unit (.le kn (.mul (j + 1) L)) (pf n 2 k (j + 1)))

def log (n : Nat) : Build Lin := do
  let x ← Build.rat (n : Rat)
  return Lin.var (← Build.mk (.log x.id)).id

/-- Log rules and aux variable allocation. Aux vars need no other constraints. -/
def facts (ports : Array Port) (L : Lin) : Build (Array Rule) := do
  let one := Lin.var 1
  let mut rules := #[Rule.unit (.eq (← log 1) 0) (mkConst ``Real.log_one)]
  let z := Lin.mul 10000 L
  rules := rules.push (.unit (.lt (.mul 6931 one) z) (mkConst ``lower))
  rules := rules.push (.unit (.lt z (.mul 6932 one)) (mkConst ``upper))
  let mut todo := []
  for p in ports do
    if let .const q := (← get).op p.x then
      let n := q.num.natAbs
      let d := q.den
      if n.log2 > 100000 || d.log2 > 100000 then continue
      todo := n :: todo
      if d != 1 then
        todo := d :: todo
        let rhs := (← log n) + -(← log d)
        rules := rules.push (.unit (.eq (.var p.l) rhs)
          (mkApp2 (mkConst ``ratLog) (pred n) (pred d)))
  let t := Table.finish { todo }
  for (n, d, k, r) in t.splits do
    rules := rules.push (.unit (.eq (← log n) (.add (.mul k (← log d)) (← log r)))
      (mkApp5 (mkConst ``splitLog) (pred n) (pred d) (mkRawNatLit k) (pred r) rflTrue))
  for n in t.leaves do rules := bounds L n (← log n) rules
  return rules

end
end LogConst

/-- Core static rule database. Returns updated `World` with any auxiliary
variables added to the arena. -/
meta def World.database (w : World) : World × DB :=
  let db := ((DB.basic w).run {}).2
  if !w.logs then (w, db)
  else
    let (more, a) := LogConst.facts w.ports (.var w.L) w.arena
    ({ w with arena := a },
      { db with rules := db.rules ++ more, rows := db.rows ++ more.map (·.out) })

end OAI.NumberTheory.HeckeWeil.Money
