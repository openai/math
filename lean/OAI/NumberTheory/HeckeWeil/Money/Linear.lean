module
public import OAI.NumberTheory.HeckeWeil.Money.Saturation

/-!
# Inputs to `money`; linear and piecewise-linear terms

Direct rule generation for the core linear fragment (`abs`, `max` with
piecewise definition by cases). Some rows such as the easy direction of
`max` and the basic controls on `floor` are worth adding eagerly as
unconditional LP constraints. We also provide some redundant rules
for propagation, especially to infer signs.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money.DB

open NormLemma

theorem qVal (a b : ℕ) :
    scale b.succ (qp a b) = scale a.succ 1 := by
  unfold scale
  rw [qp_def, mul_one, mul_div_cancel₀ _ (by positivity)]

theorem onePos : (0 : ℝ) < 1 := zero_lt_one
theorem zeroNN : (0 : ℝ) ≤ 0 := le_rfl

theorem negLe (x : ℝ) : x ≤ 0 → 0 ≤ -x := neg_nonneg.mpr
theorem negLt (x : ℝ) : x < 0 → 0 < -x := neg_pos.mpr
theorem negGe (x : ℝ) : 0 ≤ x → -x ≤ 0 := neg_nonpos.mpr
theorem negGt (x : ℝ) : 0 < x → -x < 0 := neg_neg_of_pos

theorem addNN (x y : ℝ) : 0 ≤ x → 0 ≤ y → 0 ≤ x + y := add_nonneg
theorem addPN (x y : ℝ) : 0 < x → 0 ≤ y → 0 < x + y := add_pos_of_pos_of_nonneg
theorem addNP (x y : ℝ) : 0 ≤ x → 0 < y → 0 < x + y := add_pos_of_nonneg_of_pos

theorem absA (x : ℝ) : x ≤ |x| := le_abs_self _
theorem absB (x : ℝ) : -x ≤ |x| := neg_le_abs _
theorem absC (x : ℝ) : 0 ≤ |x| := abs_nonneg _
theorem absPos (x : ℝ) : 0 ≤ x → |x| = x := abs_of_nonneg
theorem absNeg (x : ℝ) : x ≤ 0 → |x| = -x := abs_of_nonpos

theorem maxA (x y : ℝ) : x ≤ max x y := le_max_left _ _
theorem maxB (x y : ℝ) : y ≤ max x y := le_max_right _ _
theorem maxL (x y : ℝ) : y ≤ x → max x y = x := max_eq_left
theorem maxR (x y : ℝ) : x ≤ y → max x y = y := max_eq_right

theorem floorA (x : ℝ) : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
theorem floorB (x : ℝ) : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
theorem floorNN (x : ℝ) : 0 ≤ x → 0 ≤ (⌊x⌋ : ℝ) := by
  intro h; exact_mod_cast Int.floor_nonneg.mpr h

theorem logPosLe (x y : ℝ) : 0 < x → x ≤ y → Real.log x ≤ Real.log y := Real.log_le_log
theorem logPosLt (x y : ℝ) : 0 < x → x < y → Real.log x < Real.log y := Real.log_lt_log

meta section
open Lean
open Lin (ofId)

def one := Lin.var 1

def constRules (z : Lin) (q : Rat) : M Unit := do
  if q == 1 then
    tell (mkConst ``onePos) (.lt 0 z)
  else
    -- Not a row: bags prefer keeping literal factors as-is for comparisons
    tell (head ``qVal (qpArgs q)) (.eq (.mul q.den z) (.mul q.num.natAbs one))
    red (head ``qp_pos (qpArgs q)) #[] (.lt 0 z)

def negRules (z : Lin) (i : Nat) : M Unit := do
  let x := ofId i
  let e := (← read).arena.v i
  base (head ``rr #[mkApp negE e]) (.eq z (-x))
  clause (head ``negLe #[e]) #[.le x 0] (.le 0 z) true
  clause (head ``negLt #[e]) #[.lt x 0] (.lt 0 z) true
  clause (head ``negGe #[e]) #[.le 0 x] (.le z 0) true
  clause (head ``negGt #[e]) #[.lt 0 x] (.lt z 0) true

def addRules (z : Lin) (i j : Nat) : M Unit := do
  let v := (← read).arena.v
  let x := ofId i
  let y := ofId j
  let h := (head · #[v i, v j])
  base (head ``rr #[mkApp2 plusE (v i) (v j)]) (.eq z (x + y))
  red (h ``addNN) #[.le 0 x, .le 0 y] (.le 0 z)
  red (h ``addPN) #[.lt 0 x, .le 0 y] (.lt 0 z)
  red (h ``addNP) #[.le 0 x, .lt 0 y] (.lt 0 z)

/-- Syntactic positive sign propagation through x ≤ y. -/
def positive (x y : Lin) (lt := false) : M Unit := do
  if x == 0 || y == 0 then return
  let v := (← read).arena.v
  let h := (head · #[zeroE, x.expr v, y.expr v])
  red (h ``stepTL) #[.lt 0 x, .le x y] (.lt 0 y)
  red (h ``stepLL) #[.le 0 x, .le x y] (.le 0 y)
  if lt then red (h ``stepLT) #[.le 0 x, .lt x y] (.lt 0 y)

def absRules (z : Lin) (i : Nat) : M Unit := do
  let x := ofId i
  let v := (← read).arena.v
  let h := (head · #[v i])
  base (h ``absA) (.le x z)
  base (h ``absB) (.le (-x) z)
  red (h ``absC) #[] (.le 0 z)
  imp (h ``absPos) #[.le 0 x] (.eq z x) true
  imp (h ``absNeg) #[.le x 0] (.eq z (-x)) true
  positive x z

def maxRules (z : Lin) (i j : Nat) : M Unit := do
  let x := ofId i
  let y := ofId j
  let v := (← read).arena.v
  let h := (head · #[v i, v j])
  base (h ``maxA) (.le x z)
  base (h ``maxB) (.le y z)
  imp (h ``maxL) #[.le y x] (.eq z x) true
  imp (h ``maxR) #[.le x y] (.eq z y) true
  positive x z
  positive y z

def floorRules (z : Lin) (i : Nat) : M Unit := do
  let x := ofId i
  let v := (← read).arena.v
  let h := (head · #[v i])
  base (h ``floorA) (.le z x)
  base (h ``floorB) (.lt x (z + one))
  imp (h ``floorNN) #[.le 0 x] (.le 0 z) true

/-- Local integrality. `Whole` tags from parsing (unless disabled) give us
unit gaps near zero. -/
def units : M Unit := do
  let w ← read
  if w.whole.isEmpty then return
  for i in w.live do
    if let some p := w.whole[i]? then
      let x := ofId i
      let h := (head · #[w.arena.v i, p])
      imp (h ``Translate.unitP) #[.lt 0 x] (.le one x) true
      imp (h ``Translate.unitN) #[.lt x 0] (.le x (-one)) true
      imp (h ``Translate.twoP) #[.lt one x] (.le (one + one) x)
      imp (h ``Translate.twoN) #[.lt x (-one)] (.le x (-(one + one)))

def gap (x y : Lin) (g : Option Expr) : M Unit := do
  if let some pf := g then imp pf #[.lt x y] (.le (x + one) y) true

def compareRules (i j : Nat) (lt : Bool) : M Unit := do
  if i == 0 || j == 0 || i == j then return
  let x := ofId i
  let y := ofId j
  positive x y lt
  let w ← read
  if let (some a, some b) := (w.l? i, w.l? j) then
    let e := #[w.arena.v i, w.arena.v j]
    if lt then
      imp (head ``logPosLt e) #[.lt 0 x, .lt x y] (.lt (ofId a) (ofId b)) true
    else
      imp (head ``logPosLe e) #[.lt 0 x, .le x y] (.le (ofId a) (ofId b)) true

/-- Process one comparison input. Equations/inequalities directly give
an unconditional rule; for a disequality, split on the direction.
If a unit gap is provided, use it to strengthen strict inequalities.
For speed, also add some propagation and log monotonicity rules if applicable. -/
def inputRules (f : Input) : M Unit := do
  let x := ofId f.x
  let y := ofId f.y
  if let some r := f.rel then
    base f.pf ⟨r, x, y⟩
    if r == .lt then gap x y f.gap?
    compareRules f.x f.y (r == .lt)
    if r == .eq then compareRules f.y f.x false
  else
    let v := (← read).arena.v
    let h := (head · #[v f.x, v f.y, f.pf])
    let r₁ : Rule := { out := .lt x y, deps := #[.le x y], pf := mkAppN (h ``Translate.ne_lt) }
    let r₂ : Rule := { out := .lt y x, deps := #[.le y x], pf := mkAppN (h ``Translate.ne_gt) }
    post r₁ true (urgent := f.focus)
    post r₂ true false -- equivalent
    gap x y f.gap?
    gap y x f.gapRev?
    compareRules f.x f.y true
    compareRules f.y f.x true

end
end OAI.NumberTheory.HeckeWeil.Money.DB
