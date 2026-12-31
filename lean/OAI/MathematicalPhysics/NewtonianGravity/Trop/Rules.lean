module

public import OAI.MathematicalPhysics.NewtonianGravity.Trop.Search
import Mathlib.Algebra.Field.Rat

/-!
# The tropical rules

The arithmetic encoding lives here.
To make the abstraction accurate while still cheap to reason with:

* A term has a sign (represented by three bits: positive, negative,
  nonzero), and a degree (variable in each LP).
  The degree is meaningful for nonzero terms; technically we define
  the degree of zero to be the degree of `1`.
* We encode exact inequalities/equalities, and those up to gauge, as
  constraints on signs and degrees. At the LP level, these correspond
  to the `fine` and `coarse` cones respectively.
* For the monomial operations we have exact rules on signs and on
  (meaningful) degrees; e.g., for a nonzero product its degree must
  equal the sum of its factors' degrees.
* A sum `x + y = z` is approximated: each of the terms `x, y, -z`, if
  nonzero, needs an opposing-sign "witness" among the other two terms,
  with magnitude at least half as large.
* We use disjunctions only sparingly, and let many sign deductions go
  through by unit propagation. The search prefers splitting on sum
  witnesses to splitting on signs (`NZ → P ∨ N`).

Proof lemmas and meta code (translation to guarded LP and clauses) are
side by side. `Source` is a proof under literal assumptions. To read the
code:

* On a Source, `.left` and `.right` project from a conjunction.
  `.atLit` applies an implication to an additional literal assumption;
  `.mp` applies it to another Source.
* `.give`, `.imp`, `.split` emit clauses with specified conclusion
  literal, implication or disjunction.
* `.lp` emits a degree constraint. It defaults to the fine cone; the
  search automatically transfers it to coarser cones.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Trop

/-- Bundled inequalities for use as a `trop` hypothesis;
useful for the triangle inequalities for norms. -/
@[expose]
def Triangle {K : Type*} [Field K] [LinearOrder K] (x y z : K) : Prop :=
  (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∧ x ≤ y+z ∧ y ≤ z+x ∧ z ≤ x+y

namespace Rules

open Lean LP
open scoped Gauge

variable {K : Ground}

/-! ## Sign -/

@[expose] def NZ (x : K) : Prop := x ≠ 0
@[expose] def P (x : K) : Prop := 0 < x
@[expose] def N (x : K) : Prop := x < 0

lemma sign (x : K) :
    ((P x → NZ x) ∧ (N x → NZ x)) ∧
    (P x → ¬ N x) ∧
    (NZ x → P x ∨ N x) :=
  ⟨⟨ne_of_gt, ne_of_lt⟩, lt_asymm, fun h => (lt_or_gt_of_ne h).symm⟩

meta structure Node where
  expr : Expr
  idx : Nat
  nz : Lit
  pos : Lit
  neg : Lit
  deriving Inhabited

meta def fresh (k : GroundExpr) (x : Expr) (idx : Nat) : Build Node := do
  let nz ← atom (mkApp (k.mkApp ``NZ) x)
  let pos ← atom (mkApp (k.mkApp ``P) x)
  let neg ← atom (mkApp (k.mkApp ``N) x)
  let s := pureSrc (mkApp (k.mkApp ``sign) x)
  s.left.left.imp pos nz
  s.left.right.imp neg nz
  s.right.left.imp pos (flipLit neg)
  (s.right.right.atLit nz).split pos neg 100000
  return { expr := x, idx, nz, pos, neg }

/-! ## Interpreting rows -/

-- Ratio x / y, or degree of x minus degree of y.
local notation "ratio(" x ", " y ")" =>
  cell x 1 (cell y (-1) (nil _))

lemma ratio_val (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    (ratio(x,y) : K) = x / y := by
  rw [cell, cell, nil, mul_one, zpow_neg, zpow_one, zpow_one, Units.val_mul,
    Units.val_inv_eq_inv_val, val_gen x hx, val_gen y hy, div_eq_mul_inv]

lemma fine_ge {r : Kˣ} (h : 1 ≤ |(r : K)|) : (fine K).ge r := h

lemma fine_gt {r : Kˣ} (h : 1 < |(r : K)|) : (fine K).gt r := by
  refine ⟨h.le, ?_⟩
  change ¬ (1 ≤ |((r⁻¹ : Kˣ) : K)|)
  rwa [Units.val_inv_eq_inv_val, abs_inv, not_le,
    inv_lt_one₀ (zero_lt_one.trans h)]

lemma fine_eq {r : Kˣ} (h : |(r : K)| = 1) : (fine K).eq r :=
  ⟨h.ge, fine_ge (by rw [Units.val_inv_eq_inv_val, abs_inv, h, inv_one])⟩

lemma fine_of_one {r : Kˣ} (h : (r : K) = 1) : (fine K).eq r :=
  fine_eq (by rw [h, abs_one])

meta def ratio (x y : Node) : Vec := [(x.idx,1), (y.idx,-1)]

/-! ## Inequalities -/

lemma gaugeLe (g : Gauge K) (x y : K) (h : x ≼⟦g⟧ y) (hx : NZ x) :
    NZ y ∧ (coarse g).ge ratio(y,x) := by
  have hy := h.ne_zero hx
  refine ⟨hy, ?_⟩
  change 1 ≼⟦g⟧ (ratio(y,x) : K)
  rw [ratio_val y x hy hx, ← Gauge.mul_le_mul_iff_left hx, one_mul, div_mul_cancel₀ _ hx]
  exact h

lemma gaugeLt (g : Gauge K) (x y : K) (h : x ≺⟦g⟧ y) :
    NZ y ∧ (NZ x → (coarse g).gt ratio(y,x)) := by
  have hy := h.ne_zero
  refine ⟨hy, fun hx => ⟨(gaugeLe g x y h.le hx).2, ?_⟩⟩
  change ¬ 1 ≼⟦g⟧ ((ratio(y,x)⁻¹ : Kˣ) : K)
  rw [Units.val_inv_eq_inv_val, ratio_val y x hy hx, inv_div,
    ← Gauge.mul_le_mul_iff_left hy, one_mul, div_mul_cancel₀ _ hy]
  exact h

meta def onGaugeLe (k : GroundExpr) (g : Expr) (x y : Node) (h : Source) : Build Unit := do
  let f := mkApp3 (k.mkApp ``gaugeLe) g x.expr y.expr
  let s := ((pureSrc f).mp h).atLit x.nz
  s.left.give y.nz
  s.right.lp .ge (ratio y x) g

meta def onGaugeLt (k : GroundExpr) (g : Expr) (x y : Node) (h : Source) : Build Unit := do
  let f := mkApp3 (k.mkApp ``gaugeLt) g x.expr y.expr
  let s := (pureSrc f).mp h
  s.left.give y.nz
  (s.right.atLit x.nz).lp .gt (ratio y x) g

lemma orderLe (x y : K) (h : x ≤ y) :
    (P x → P y ∧ (fine K).ge ratio(y,x)) ∧ (N y → N x ∧ (fine K).ge ratio(x,y)) := by
  constructor
  · intro (hx : 0 < x)
    have hy := hx.trans_le h
    exact ⟨hy, fine_ge (by
      rw [ratio_val y x hy.ne' hx.ne', abs_div, abs_of_pos hx, abs_of_pos hy]
      exact (one_le_div hx).mpr h)⟩
  · intro (hy : y < 0)
    have hx := h.trans_lt hy
    exact ⟨hx, fine_ge (by
      rw [ratio_val x y hx.ne hy.ne, abs_div, abs_of_neg hx, abs_of_neg hy]
      exact (one_le_div (neg_pos.mpr hy)).mpr (neg_le_neg h))⟩

lemma orderLt (x y : K) (h : x < y) :
    (N x ∨ P y) ∧
    (P x → P y ∧ (fine K).gt ratio(y,x)) ∧ (N y → N x ∧ (fine K).gt ratio(x,y)) := by
  refine ⟨(lt_or_ge x 0).imp_right (fun hx => hx.trans_lt h), ?_, ?_⟩
  · intro (hx : 0 < x)
    have hy := hx.trans h
    exact ⟨hy, fine_gt (by
      rw [ratio_val y x hy.ne' hx.ne', abs_div, abs_of_pos hx, abs_of_pos hy]
      exact (one_lt_div hx).mpr h)⟩
  · intro (hy : y < 0)
    have hx := h.trans hy
    exact ⟨hx, fine_gt (by
      rw [ratio_val x y hx.ne hy.ne, abs_div, abs_of_neg hx, abs_of_neg hy]
      exact (one_lt_div (neg_pos.mpr hy)).mpr (neg_lt_neg h))⟩

meta section

private def encodeOrder (rel : Rel) (x y : Node) (s : Source) : Build Unit := do
  let p := s.left.atLit x.pos
  p.left.give y.pos
  p.right.lp rel (ratio y x)
  let n := s.right.atLit y.neg
  n.left.give x.neg
  n.right.lp rel (ratio x y)

private def binary (k : GroundExpr) (name : Name) (x y : Node) : Source :=
  pureSrc (mkApp2 (k.mkApp name) x.expr y.expr)

def onLe (k : GroundExpr) (x y : Node) (h : Source) : Build Unit :=
  encodeOrder .ge x y ((binary k ``orderLe x y).mp h)

def onLt (k : GroundExpr) (x y : Node) (h : Source) : Build Unit := do
  let s := (binary k ``orderLt x y).mp h
  s.left.split x.neg y.pos
  encodeOrder .gt x y s.right

end

/-! ## Unary operations -/

@[expose] section

def nzPair (x y : K) : Prop := (NZ x → NZ y) ∧ (NZ y → NZ x)

def same (x y : K) : Prop :=
  nzPair x y ∧ (P x → P y) ∧ (N x → N y)

def folded (x y : K) : Prop :=
  nzPair x y ∧ ¬ N y

end

lemma equal (x y : K) (h : x = y) : same x y ∧ (fine K).eq ratio(y,x) := by
  subst y
  refine ⟨⟨⟨id,id⟩,id,id⟩, fine_of_one ?_⟩
  rw [cell, cell, nil, mul_one, zpow_neg, mul_inv_cancel]
  rfl

private lemma of_abs_eq (x y : K) (h : |y| = |x|) : (fine K).eq ratio(y,x) := by
  by_cases hx : x = 0
  · subst x
    rw [abs_zero, abs_eq_zero] at h
    exact (equal 0 y h.symm).2
  have hx' := abs_pos.mpr hx
  have hy := abs_pos.mp (h.symm ▸ hx')
  exact fine_eq (by rw [ratio_val y x hy hx, abs_div, h, div_self hx'.ne'])

lemma negate (x y : K) (h : y = -x) :
    (nzPair x y ∧ (P x → N y) ∧ (N x → P y)) ∧ (fine K).eq ratio(y,x) := by
  subst y
  exact ⟨⟨⟨neg_ne_zero.mpr, neg_ne_zero.mp⟩, neg_neg_of_pos, neg_pos.mpr⟩,
    of_abs_eq _ _ (abs_neg x)⟩

lemma absolute (x y : K) (h : y = |x|) :
    folded x y ∧ (fine K).eq ratio(y,x) := by
  subst y
  exact ⟨⟨⟨abs_ne_zero.mpr, abs_ne_zero.mp⟩, not_lt.mpr (abs_nonneg _)⟩,
    of_abs_eq _ _ (abs_abs x)⟩

lemma invert (x y : K) (h : y = x⁻¹) :
    same x y ∧ (fine K).eq (cell y 1 (cell x 1 (nil K))) := by
  subst y
  refine ⟨⟨⟨inv_ne_zero, mt inv_eq_zero.mpr⟩, inv_pos.mpr, inv_neg''.mpr⟩, fine_of_one ?_⟩
  rw [cell, cell, nil, mul_one, zpow_one, zpow_one]
  by_cases hx : x = 0
  · subst x
    rw [inv_zero, gen, dite_eq_right (not_not.mpr rfl), mul_one]
    rfl
  · rw [Units.val_mul, val_gen _ (inv_ne_zero hx), val_gen x hx, inv_mul_cancel₀ hx]

meta section

private def pair (x y : Node) (s : Source) : Build Unit := do
  s.left.imp x.nz y.nz
  s.right.imp y.nz x.nz

def onSame (x y : Node) (s : Source) : Build Unit := do
  pair x y s.left
  s.right.left.imp x.pos y.pos
  s.right.right.imp x.neg y.neg

def onFolded (x y : Node) (s : Source) : Build Unit := do
  pair x y s.left
  s.right.give (flipLit y.neg)

def onEq (k : GroundExpr) (x y : Node) (h : Source) : Build Unit := do
  let s := (binary k ``equal x y).mp h
  onSame x y s.left
  s.right.lp .eq (ratio y x)

def onNeg (k : GroundExpr) (x y : Node) (h : Source) : Build Unit := do
  let s := (binary k ``negate x y).mp h
  onSame x { y with pos := y.neg, neg := y.pos } s.left
  s.right.lp .eq (ratio y x)

def onAbs (k : GroundExpr) (x y : Node) (h : Source) : Build Unit := do
  let s := (binary k ``absolute x y).mp h
  onFolded x y s.left
  s.right.lp .eq (ratio y x)

def onInv (k : GroundExpr) (x y : Node) (h : Source) : Build Unit := do
  let s := (binary k ``invert x y).mp h
  onSame x y s.left
  s.right.lp .eq [(y.idx,1),(x.idx,1)]

end

/-! ## Products -/

@[expose]
def mulSign (x y z : K) : Prop :=
  ((NZ z → NZ x ∧ NZ y) ∧ (NZ x → NZ y → NZ z)) ∧
  (P x → (P y → P z) ∧ (N y → N z)) ∧
  (N x → (P y → N z) ∧ (N y → P z))

lemma val_cell (x : K) (hx : x ≠ 0) (i : ℤ) (r : Kˣ) :
    (cell x i r : K) = x ^ i * (r : K) := by
  rw [cell, Units.val_mul, Units.val_zpow_eq_zpow_val, val_gen x hx]

lemma val_nil (K : Ground) : (nil K : K) = 1 := rfl

lemma product (x y z : K) (h : z = x*y) :
    mulSign x y z ∧
    (NZ z → (fine K).eq (cell z (-1) (cell x 1 (cell y 1 (nil K))))) := by
  subst z
  constructor
  · exact ⟨⟨mul_ne_zero_iff.mp, mul_ne_zero⟩,
      fun h => ⟨mul_pos h, mul_neg_of_pos_of_neg h⟩,
      fun h => ⟨mul_neg_of_neg_of_pos h, mul_pos_of_neg_of_neg h⟩⟩
  · intro hz
    have ⟨hx, hy⟩ := mul_ne_zero_iff.mp hz
    apply fine_of_one
    rw [val_cell _ hz, val_cell _ hx, val_cell _ hy, val_nil, mul_one,
      zpow_neg, zpow_one, zpow_one, zpow_one]
    exact inv_mul_cancel₀ hz

lemma quotient (x y z : K) (h : z = x/y) :
    mulSign x y z ∧
    (NZ z → (fine K).eq (cell z (-1) ratio(x,y))) := by
  subst z
  constructor
  · exact ⟨⟨div_ne_zero_iff.mp, div_ne_zero⟩,
      fun h => ⟨div_pos h, div_neg_of_pos_of_neg h⟩,
      fun h => ⟨div_neg_of_neg_of_pos h, div_pos_of_neg_of_neg h⟩⟩
  · intro hz
    have ⟨hx, hy⟩ := div_ne_zero_iff.mp hz
    apply fine_of_one
    rw [val_cell _ hz, ratio_val _ _ hx hy, zpow_neg, zpow_one]
    exact inv_mul_cancel₀ hz

meta section

private def ternary (k : GroundExpr) (name : Name) (x y z : Node) : Source :=
  pureSrc (mkApp3 (k.mkApp name) x.expr y.expr z.expr)

/-- Input: `z = x*y` (or `z = x/y` if div is set) -/
def onProduct (k : GroundExpr) (div : Bool) (x y z : Node) (h : Source) : Build Unit := do
  let name := if div then ``quotient else ``product
  let s := (ternary k name x y z).mp h
  let nz := s.left.left.left.atLit z.nz
  nz.left.give x.nz
  nz.right.give y.nz
  (s.left.left.right.atLit x.nz).imp y.nz z.nz
  let p := s.left.right.left.atLit x.pos
  p.left.imp y.pos z.pos
  p.right.imp y.neg z.neg
  let n := s.left.right.right.atLit x.neg
  n.left.imp y.pos z.neg
  n.right.imp y.neg z.pos
  (s.right.atLit z.nz).lp .eq [(z.idx,-1), (x.idx,1), (y.idx, if div then -1 else 1)]

end

/-! ## Max and min -/

@[expose] def eqAtom (x y : K) : Prop := x = y

lemma maximum (x y z : K) (h : z = max x y) :
    (eqAtom z x ∨ eqAtom z y) ∧ x ≤ z ∧ y ≤ z := by
  subst z
  exact ⟨max_choice x y, le_max_left .., le_max_right ..⟩

lemma minimum (x y z : K) (h : z = min x y) :
    (eqAtom z x ∨ eqAtom z y) ∧ z ≤ x ∧ z ≤ y := by
  subst z
  exact ⟨min_choice x y, min_le_left .., min_le_right ..⟩

meta def onMaxMin (k : GroundExpr) (min : Bool) (x y z : Node) (h : Source) : Build Unit := do
  let s := (ternary k (if min then ``minimum else ``maximum) x y z).mp h
  if min then
    onLe k z x s.right.left
    onLe k z y s.right.right
  else
    onLe k x z s.right.left
    onLe k y z s.right.right
  let l ← atom (mkApp2 (k.mkApp ``eqAtom) z.expr x.expr)
  let r ← atom (mkApp2 (k.mkApp ``eqAtom) z.expr y.expr)
  s.left.split l r (z.idx + 1)
  onEq k z x (assumeLit l)
  onEq k z y (assumeLit r)

/-! ## Sums -/

/-- y has the same sign as x and witnesses its magnitude,
up to one factor of two. -/
def Witness (x y : K) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧
  (0 < x → 0 < y) ∧ (x < 0 → y < 0) ∧ |x| ≤ 2 * |y|

private lemma positive {x y : K} (hx : 0 < x) (h : x ≤ y+y) : Witness x y := by
  have hy : 0 < y := lt_of_not_ge fun h' => hx.not_ge (h.trans (add_nonpos h' h'))
  exact ⟨hx.ne', hy.ne', fun _ => hy, fun h => (hx.asymm h).elim,
    by rw [abs_of_pos hx, abs_of_pos hy, two_mul]; exact h⟩

private lemma negative {x y : K} (hx : x < 0) (h : y+y ≤ x) : Witness x y := by
  have hy : y < 0 := lt_of_not_ge fun h' => hx.not_ge ((add_nonneg h' h').trans h)
  exact ⟨hx.ne, hy.ne, fun h => (hx.asymm h).elim, fun _ => hy,
    by rw [abs_of_neg hx, abs_of_neg hy, two_mul, ← neg_add, neg_le_neg_iff]; exact h⟩

private lemma either {x y z : K} (h : z = x+y) (hz : NZ z) : Witness z x ∨ Witness z y := by
  subst z
  rcases le_total x y with h|h <;> rcases lt_or_gt_of_ne hz with hn|hp
  · exact .inl (negative hn (add_le_add le_rfl h))
  · exact .inr (positive hp (add_le_add h le_rfl))
  · exact .inr (negative hn (add_le_add h le_rfl))
  · exact .inl (positive hp (add_le_add le_rfl h))

private lemma triWitness {x y z : K} (hx : 0 ≤ x) (h : x ≤ y+z) (nz : NZ x) :
    Witness x y ∨ Witness x z := by
  have pos := lt_of_le_of_ne hx (Ne.symm nz)
  rcases le_total z y with hy|hz
  · exact .inl (positive pos (h.trans (add_le_add le_rfl hy)))
  · exact .inr (positive pos (h.trans (add_le_add hz le_rfl)))

lemma triangle (x y z : K) (h : Triangle x y z) :
    (¬ N x ∧ ¬ N y ∧ ¬ N z) ∧
    (NZ x → Witness x y ∨ Witness x z) ∧
    (NZ y → Witness y z ∨ Witness y x) ∧
    (NZ z → Witness z x ∨ Witness z y) :=
  let ⟨⟨hx,hy,hz⟩,a,b,c⟩ := h
  ⟨⟨not_lt.mpr hx, not_lt.mpr hy, not_lt.mpr hz⟩,
    triWitness hx a, triWitness hy b, triWitness hz c⟩

def Opp (x y : K) : Prop := Witness x (-y)

lemma sum (x y z : K) (h : z = x+y) :
    (NZ z → Witness z x ∨ Witness z y) ∧
    (NZ x → Witness x z ∨ Opp x y) ∧
    (NZ y → Witness y z ∨ Opp y x) :=
  ⟨either h,
    either (show x = z + -y by rw [h, add_neg_cancel_right]),
    either (show y = z + -x by rw [h, add_comm x, add_neg_cancel_right])⟩

lemma difference (x y z : K) (h : z = x-y) : x = z+y := by
  rw [h, sub_add_cancel]

private lemma witness_lp {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : |x| ≤ 2 * |y|) :
    (fine K).ge (cell 2 1 ratio(y,x)) := by
  apply fine_ge
  rw [val_cell _ (ne_of_gt zero_lt_two), zpow_one, ratio_val y x hy hx,
    abs_mul, abs_of_pos zero_lt_two, abs_div, ← mul_div_assoc]
  exact (one_le_div (abs_pos.mpr hx)).mpr h

lemma edge (x y : K) (h : Witness x y) :
    (P x → P y) ∧ (N x → N y) ∧
    NZ y ∧ (fine K).ge (cell 2 1 ratio(y,x)) :=
  let ⟨hx,hy,hp,hn,h⟩ := h
  ⟨hp, hn, hy, witness_lp hx hy h⟩

lemma edgeOpp (x y : K) (h : Opp x y) :
    (P x → N y) ∧ (N x → P y) ∧
    NZ y ∧ (fine K).ge (cell 2 1 ratio(y,x)) := by
  obtain ⟨hx,hy,hp,hn,h⟩ := h
  rw [abs_neg] at h
  have hy := neg_ne_zero.mp hy
  exact ⟨fun h => neg_pos.mp (hp h), fun h => neg_neg_iff_pos.mp (hn h),
    hy, witness_lp hx hy h⟩

meta section

variable (k : GroundExpr) (two : Node)

-- For a potential witness: allocate the witness atom, and encode
-- what it means (with clauses and LP fact guarded by that atom).
private def witness (x y : Node) (opp : Bool) : Build Lit := do
  let pred := if opp then ``Opp else ``Witness
  let i ← atom (mkApp2 (k.mkApp pred) x.expr y.expr)
  let s := (binary k (if opp then ``edgeOpp else ``edge) x y).atLit i
  s.left.imp x.pos (if opp then y.neg else y.pos)
  s.right.left.imp x.neg (if opp then y.pos else y.neg)
  s.right.right.left.give y.nz
  s.right.right.right.lp .ge ((two.idx,1) :: ratio y x)
  return i

private def choose (s : Source) (x y z : Node) (opp : Bool) : Build Unit := do
  let i ← witness k two x y false
  let j ← witness k two x z opp
  (s.atLit x.nz).split i j (x.idx + 1)

def onTriangle (x y z : Node) (h : Source) : Build Unit := do
  let s := (ternary k ``triangle x y z).mp h
  s.left.left.give (flipLit x.neg)
  s.left.right.left.give (flipLit y.neg)
  s.left.right.right.give (flipLit z.neg)
  choose k two s.right.left x y z false
  choose k two s.right.right.left y z x false
  choose k two s.right.right.right z x y false

def onAdd (x y z : Node) (h : Source) : Build Unit := do
  let s := (ternary k ``sum x y z).mp h
  choose k two s.left z x y false
  choose k two s.right.left x z y true
  choose k two s.right.right y z x true

def onSub (x y z : Node) (h : Source) : Build Unit :=
  onAdd k two z y x ((ternary k ``difference x y z).mp h)

end

/-! ## Powers and numerals -/

lemma zeroRule (K : Ground) : ¬ NZ (0 : K) := fun h => h rfl

@[expose]
def IsOne (x : K) : Prop := P x ∧ (fine K).eq (cell x 1 (nil K))

lemma oneRule (K : Ground) : IsOne (1 : K) :=
  ⟨zero_lt_one, fine_of_one (by rw [val_cell _ one_ne_zero, val_nil, zpow_one, one_mul])⟩

lemma twoRule (K : Ground) :
    P (2 : K) ∧ (fine K).gt (cell 2 1 (nil K)) := by
  refine ⟨zero_lt_two, fine_gt ?_⟩
  rw [val_cell _ (ne_of_gt zero_lt_two), val_nil, zpow_one, mul_one,
    abs_of_pos zero_lt_two]
  exact one_lt_two

lemma twoCoarse (g : Gauge K) : (coarse g).eq (cell 2 1 (nil K)) := by
  refine ⟨fine_sub g _ (twoRule K).2.1, ?_⟩
  change 1 ≼⟦g⟧ ((cell 2 1 (nil K))⁻¹ : Kˣ)
  have nz : (2 : K) ≠ 0 := ne_of_gt zero_lt_two
  rw [Units.val_inv_eq_inv_val, val_cell _ nz, val_nil, zpow_one, mul_one,
    ← Gauge.mul_le_mul_iff_left nz, one_mul, inv_mul_cancel₀ nz]
  exact Gauge.le_one.mpr g.two_mem

meta section

def onZero (k : GroundExpr) (zero : Node) : Build Unit :=
  (pureSrc (k.mkApp ``zeroRule)).give (flipLit zero.nz)

private def isOne (x : Node) (s : Source) : Build Unit := do
  s.left.give x.pos
  s.right.lp .eq [(x.idx,1)]

def onOne (k : GroundExpr) (one : Node) : Build Unit :=
  isOne one (pureSrc (k.mkApp ``oneRule))

def onTwo (k : GroundExpr) (two : Node) : Build Unit := do
  let s := pureSrc (k.mkApp ``twoRule)
  s.left.give two.pos
  s.right.lp .gt [(two.idx,1)]

def onTwoCoarse (k : GroundExpr) (two : Node) (g : Expr) : Build Unit :=
  (pureSrc (mkApp (k.mkApp ``twoCoarse) g)).lp .eq [(two.idx,1)] g

end

lemma powZero (x y : K) (h : y = x ^ 0) : IsOne y := (h.trans (pow_zero x)).symm ▸ oneRule K

lemma power (x y : K) (n : ℕ) (h : y = x ^ n) :
    (fine K).eq (cell y (-1) (cell x n (nil K))) := by
  subst y
  have hg : gen (x^n) = gen x ^ n := by
    by_cases hx : x = 0
    · subst x
      by_cases hn : n = 0
      · subst n
        ext
        rw [pow_zero, pow_zero, val_gen _ one_ne_zero]
        rfl
      · rw [zero_pow hn, gen, dite_eq_right (not_not.mpr rfl), one_pow]
    · ext
      rw [val_gen _ (pow_ne_zero n hx), Units.val_pow_eq_pow_val, val_gen _ hx]
  rw [cell, cell, nil, mul_one, zpow_neg, zpow_one, zpow_natCast, hg, inv_mul_cancel]
  exact fine_of_one rfl

private lemma powPair (x : K) (n : ℕ) (hn : n ≠ 0) : nzPair x (x^n) :=
  ⟨(pow_ne_zero_iff hn).mpr, (pow_ne_zero_iff hn).mp⟩

lemma powOdd (x y : K) (k : ℕ) (h : y = x ^ (2*k+1)) : same x y := by
  subst y
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  exact ⟨powPair x _ (Nat.succ_ne_zero _), (pow_pos · _), odd.pow_neg⟩

lemma powEven (x y : K) (k : ℕ) (h : y = x ^ ((k+1)+(k+1))) : folded x y := by
  subst y
  have even : Even ((k+1)+(k+1)) := ⟨k+1,rfl⟩
  exact ⟨powPair x _ (Nat.succ_ne_zero _), not_lt.mpr (even.pow_nonneg _)⟩

meta def onPow (k : GroundExpr) (x y : Node) (n : Nat) (h : Source) : Build Unit := do
  if n == 0 then
    isOne y ((binary k ``powZero x y).mp h)
  else
    let result (name : Name) (m : Nat) :=
      (pureSrc (mkApp3 (k.mkApp name) x.expr y.expr (mkRawNatLit m))).mp h
    if n % 2 == 1 then onSame x y (result ``powOdd (n / 2))
    else onFolded x y (result ``powEven (n / 2 - 1))
    (result ``power n).lp .eq [(y.idx,-1), (x.idx,n)]

lemma dyadic (x : K) (n k : ℕ) (ok : decide (n = 2 ^ k) = true) (h : x = n) :
    P x ∧ (fine K).eq (cell x (-1) (cell 2 k (nil K))) := by
  rw [of_decide_eq_true ok, Nat.cast_pow, Nat.cast_ofNat] at h
  exact ⟨h.symm ▸ (show P ((2:K)^k) from pow_pos zero_lt_two _), power 2 x k h⟩

lemma range (x : K) (n k : ℕ)
    (ok : decide (2 ^ k < n ∧ n < 2 ^ (k+1)) = true) (h : x = n) :
    P x ∧
    (fine K).gt (cell x 1 (cell 2 (-(k:ℤ)) (nil K))) ∧
    (fine K).gt (cell x (-1) (cell 2 (↑(k+1 : ℕ)) (nil K))) := by
  have lo : (2:K)^k < x := by
    rw [h, ← Nat.cast_ofNat, ← Nat.cast_pow]
    exact Nat.cast_lt.mpr (of_decide_eq_true ok).1
  have hi : x < (2:K)^(k+1) := by
    rw [h, ← Nat.cast_ofNat, ← Nat.cast_pow]
    exact Nat.cast_lt.mpr (of_decide_eq_true ok).2
  have hk : (0:K) < 2^k := pow_pos zero_lt_two _
  have hx := hk.trans lo
  have nz : (2:K) ≠ 0 := ne_of_gt zero_lt_two
  refine ⟨hx, fine_gt (lt_of_lt_of_le ?_ (le_abs_self _)),
    fine_gt (lt_of_lt_of_le ?_ (le_abs_self _))⟩
  · rw [val_cell _ hx.ne', val_cell _ nz, val_nil, mul_one, zpow_neg, zpow_natCast, zpow_one,
      ← div_eq_mul_inv]
    exact (one_lt_div hk).mpr lo
  · rw [val_cell _ hx.ne', val_cell _ nz, val_nil, mul_one, zpow_neg, zpow_natCast, zpow_one,
      mul_comm, ← div_eq_mul_inv]
    exact (one_lt_div hx).mpr hi

lemma trueEq : true = true := Eq.refl _

/-- Bound a positive nat literal in terms of powers of 2. -/
meta def onNumeral (k : GroundExpr) (two x : Node) (n : Nat) (h : Source) : Build Unit := do
  let m := n.log2
  let result (name : Name) :=
    let f := mkApp4 (k.mkApp name) x.expr (mkRawNatLit n) (mkRawNatLit m) (mkConst ``trueEq)
    (pureSrc f).mp h
  if n == Nat.pow 2 m then
    let s := result ``dyadic
    s.left.give x.pos
    s.right.lp .eq [(x.idx,-1), (two.idx,m)]
  else
    let s := result ``range
    s.left.give x.pos
    s.right.left.lp .gt [(x.idx,1), (two.idx,-(m:Int))]
    s.right.right.lp .gt [(x.idx,-1), (two.idx,((m+1 : Nat) : Int))]

/-! ## Rational scales -/

variable (s : Gauge.Scale K)

private lemma scale_zpow (q : ℚ) (n : ℤ) : (s q)^n = s (q*n) := by
  have h := (s.pos q).ne'
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, Int.cast_zero, mul_zero, s.zero]
  | succ i ih =>
    rw [zpow_add₀ h, zpow_one, ih, Int.cast_add, Int.cast_one, mul_add, mul_one, s.add]
  | pred i ih =>
    rw [zpow_sub₀ h, zpow_one, ih, div_eq_iff h, ← s.add, Int.cast_sub, Int.cast_one,
      mul_sub, mul_one, sub_add_cancel]

lemma scalePos (q : ℚ) : P (s q) := s.pos q

lemma scaleRow (q : ℚ) :
    (fine K).eq (cell (s q) q.den (cell (s 1) (-q.num) (nil K))) := by
  have h : q * ↑q.den = ↑q.num :=
    (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp
      ((Rat.cast_id q).symm.trans (Rat.cast_def q))
  apply fine_of_one
  rw [val_cell _ (s.pos q).ne', val_cell _ (s.pos 1).ne', val_nil, mul_one,
    scale_zpow, scale_zpow, ← s.add, one_mul, Int.cast_natCast, Int.cast_neg,
    h, add_neg_cancel, s.zero]

meta def onScale (k : GroundExpr) (s q : Expr) (x : Node)
    (data : Option (Rat × Node)) : Build Unit := do
  (pureSrc (mkApp2 (k.mkApp ``scalePos) s q)).give x.pos
  if let some (r, anchor) := data then
    -- For small literal rational expressions; uses definitional equality
    -- on num and den (in the row indices).
    (pureSrc (mkApp2 (k.mkApp ``scaleRow) s q)).lp .eq
      [(x.idx,r.den), (anchor.idx,-r.num)]

end Rules
end OAI.MathematicalPhysics.NewtonianGravity.Trop
