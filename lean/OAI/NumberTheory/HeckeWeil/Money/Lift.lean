module
public import OAI.NumberTheory.HeckeWeil.Money.Products

/-!
# Lifting

Transport linear rules by multiplication. Used for distributivity,
propagating equalities through products, and some nonlinear positivity.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money.Lift

theorem plus (m a b x y : ℝ) (p : m * a = x) (q : m * b = y) : m * (a + b) = x + y := by
  rw [mul_add, p, q]

theorem neg (m a x : ℝ) (p : m * a = x) : m * (-a) = -x := by rw [mul_neg, p]

theorem times (m : ℝ) (k : ℕ) (a x : ℝ) (p : m * a = x) :
    m * (scale k a) = scale k x := by
  unfold scale
  rw [mul_left_comm, p]

section
variable (m a b x y : ℝ) (p : m * a = x) (q : m * b = y)
include p q

theorem equal : a = b → x = y := by subst x y; rintro rfl; rfl

theorem le : a ≤ b → 0 ≤ m → x ≤ y := by
  subst x y
  exact fun h hm => mul_le_mul_of_nonneg_left h hm

theorem le' : a ≤ b → m ≤ 0 → y ≤ x := by
  subst x y
  exact fun h hm => mul_le_mul_of_nonpos_left h hm

theorem lt : a < b → 0 < m → x < y := by
  subst x y
  exact fun h hm => mul_lt_mul_of_pos_left h hm

theorem lt' : a < b → m < 0 → y < x := by
  subst x y
  exact fun h hm => mul_lt_mul_of_neg_left h hm

end

meta section
open Lean Closure

/-- `transport m l` produces an expression for `m * l` by interning products at the leaves. -/
def transport (m : Term) (l : Lin) : Build (Lin × Expr) := do
  match l with
  | .zero => return (0, mkApp (mkConst ``NormLemma.ti0) m.e)
  | .var i =>
    let r ← Build.mul m (← Build.term i)
    return (.ofId r.id, r.proof)
  | .add a b =>
    let (x, p) ← transport m a
    let (y, q) ← transport m b
    let v := (← get).v
    return (x + y, mkApp7 (mkConst ``plus) m.e (a.expr v) (b.expr v) (x.expr v) (y.expr v) p q)
  | .neg a =>
    let (x, p) ← transport m a
    let v := (← get).v
    return (-x, mkApp4 (mkConst ``neg) m.e (a.expr v) (x.expr v) p)
  | .mul k a =>
    let (x, p) ← transport m a
    let v := (← get).v
    return (.mul k x, mkApp5 (mkConst ``times) m.e (mkRawNatLit k) (a.expr v) (x.expr v) p)

/-- Add a rule to Closure. Mentioned terms in conclusion and premises get
activated (which may include implicit log terms from a prior world). -/
def add (r : Rule) : M Unit := do
  for (x, _) in r.out.vec do need x
  for f in r.deps do for (x, _) in f.vec do need x
  modify fun s => { s with extra := s.extra.push r }

/-- Lift a rule, multiplying both sides of the conclusion (for inequalities,
producing forward and reverse directions under sign hypotheses on `m`).
Source rule premises must be inequalities, for use as splitters. -/
def rule (m : Term) (r : Rule) : M Unit := do
  let ⟨rel, a, b⟩ := r.out
  let (x, p) ← build (transport m a)
  let (y, q) ← build (transport m b)
  let args := let v := (← get).arena.v; #[m.e, a.expr v, b.expr v, x.expr v, y.expr v, p, q]
  let e := (DB.head · args)
  if rel == .eq then
    add { out := .eq x y, deps := r.deps
          pf := fun hs => mkApp (e ``equal) (r.pf hs) }
  else
    let pos := if rel == .le then ``le else ``lt
    let neg := if rel == .le then ``le' else ``lt'
    let pf := fun name (hs : Array Expr) =>
      mkApp2 (e name) (r.pf hs.pop) hs.back!
    add { out := ⟨rel, x, y⟩, deps := r.deps.push ⟨rel, 0, .ofId m.id⟩, pf := pf pos }
    add { out := ⟨rel, y, x⟩, deps := r.deps.push ⟨rel, .ofId m.id, 0⟩, pf := pf neg }

/-- Multiply an input comparison. -/
def input (m : Term) (f : Input) : M Unit := do
  let x := Lin.ofId f.x
  let y := Lin.ofId f.y
  if let some rel := f.rel then
    rule m (.unit ⟨rel, x, y⟩ f.pf)
  else
    for h in [Fact.lt x y, Fact.lt y x] do
      rule m { out := h, deps := #[h], pf := fun hs => hs[0]! }

end
end OAI.NumberTheory.HeckeWeil.Money.Lift
