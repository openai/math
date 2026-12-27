module
public import Mathlib.SetTheory.Cardinal.Finite
public meta import Lean.Elab.Tactic.Basic

/-!
# Sizes and cost tiers for the planner

Between the lane-row count and the planner budget we have many
polynomial factors available. We use a "board" weight bookkeeping.
The grading W has in mind
  W i = H^i * A^(i/128),
where H is a polynomial in h (about bit length), A chosen so
A^128 is roughly S/Q. Thus

* H is polynomial,
* K := W 128 is big enough for the low lane space (2^q),
* M := W 16384 fits base counts and row counts,
* L := W 16511 = M H^127 (ROM/table size limit).

Products charge summed weights. `board_size` tactic handles such bounds.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
namespace BSD.Flat.Dim.Compress

structure Board where
  W : ℕ → ℕ
  unit : W 0 = 1
  base : 2^20 ≤ W 1
  mono : Monotone W
  mul : ∀ i j, W i * W j ≤ W (i+j)
  low : W 127 = (W 1)^127
  bits : W 16511 < 2^(W 1)

namespace Board
variable (b : Board)

abbrev H := b.W 1
abbrev K := b.W 128
abbrev M := b.W 16384
abbrev L := b.W 16511

lemma one (i : ℕ) : 1 ≤ b.W i := b.unit ▸ b.mono (Nat.zero_le i)
lemma H_big : 2 ≤ b.H := le_trans (by decide) b.base

variable {b} {x y i j : ℕ}
lemma cast (hx : x ≤ b.W i) (hij : i ≤ j) : x ≤ b.W j := hx.trans (b.mono hij)

lemma bounds_mul (hx : x ≤ b.W i) (hy : y ≤ b.W j) : x*y ≤ b.W (i+j) :=
  (Nat.mul_le_mul hx hy).trans (b.mul i j)

lemma bounds_max (hx : x ≤ b.W i) (hy : y ≤ b.W j) : max x y ≤ b.W (max i j) :=
  max_le (cast hx (le_max_left ..)) (cast hy (le_max_right ..))

lemma bounds_add (hx : x ≤ b.W i) (hy : y ≤ b.W j) : x+y ≤ b.W (max i j + 1) :=
  le_trans (show x+y ≤ max x y * 2 by omega)
    (bounds_mul (bounds_max hx hy) b.H_big)

lemma bounds_pow (n : ℕ) (hx : x ≤ b.W i) : x^n ≤ b.W (i*n) := by
  induction n with
  | zero => simpa using b.one 0
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact bounds_mul ih hx

lemma bounds_const (hx : x ≤ 2^20) : x ≤ b.H := hx.trans b.base

lemma bounds_unity (hx : x ≤ 1) : x ≤ b.W 0 := hx.trans (b.one _)

lemma bounds_self : b.W i ≤ b.W i := le_rfl

variable {α β : Type}


lemma card_prod (h : Nat.card α ≤ b.W i) (h' : Nat.card β ≤ b.W j) :
    Nat.card (α × β) ≤ b.W (i+j) := by rw [Nat.card_prod]; exact bounds_mul h h'

lemma card_sum [Finite α] [Finite β] (h : Nat.card α ≤ b.W i) (h' : Nat.card β ≤ b.W j) :
    Nat.card (α ⊕ β) ≤ b.W (max i j + 1) := by rw [Nat.card_sum]; exact bounds_add h h'

lemma card_fin (h : x ≤ b.W i) : Nat.card (Fin x) ≤ b.W i := by rw [Nat.card_fin]; exact h

lemma card_bool : Nat.card Bool ≤ b.W 1 := by
  simpa [Nat.card_eq_fintype_card] using b.H_big

lemma card_unit : Nat.card Unit ≤ b.W 0 := by
  simpa [Nat.card_eq_fintype_card] using b.one 0

lemma card_option [Finite α] (h : Nat.card α ≤ b.W i) : Nat.card (Option α) ≤ b.W (i+1) := by
  let := Fintype.ofFinite α
  have := bounds_add h (b.one 0)
  simpa [Nat.card_eq_fintype_card] using this

lemma card_as_nat [Fintype α] (h : Nat.card α ≤ b.W i) : Fintype.card α ≤ b.W i :=
  by rwa [← Nat.card_eq_fintype_card]
end Board

end BSD.Flat.Dim.Compress
end

public meta section
namespace BSD.Flat.Dim.Compress
open Lean Meta Elab Tactic


private def isW (e : Expr) : Bool :=
  e.isAppOf ``Board.W ||
  match e.getAppFn with
  | .proj s 0 _ => s == ``Board
  | _ => false

private def boardReduce : Nat → MVarId → MetaM (List MVarId)
  | 0, _ => throwError "board depth"
  | n+1, g => do
    if ← g.isAssigned then return []
    let ty ← instantiateMVars (← g.getType)
    let .app (.app _ lhs) rhs := ty | return [g]
    let rhs ← whnf rhs
    if !isW rhs then return [g]
    let lhs := lhs.consumeMData
    if let some a := lhs.nat? then
      return ← g.applyConst (if a ≤ 1 then ``Board.bounds_unity else ``Board.bounds_const)
    if ← g.assumptionCore then return []
    let rule? (l : Expr) : MetaM (Option Name) := do
      if isW l then return some ``Board.bounds_self
      if l.isAppOf ``HAdd.hAdd || l.isAppOf ``Nat.add then return some ``Board.bounds_add
      if l.isAppOf ``HMul.hMul || l.isAppOf ``Nat.mul then return some ``Board.bounds_mul
      if l.isAppOf ``Max.max then return some ``Board.bounds_max
      if l.isAppOf ``HPow.hPow then return some ``Board.bounds_pow
      if l.isAppOf ``Fintype.card then return some ``Board.card_as_nat
      if l.isAppOf ``Nat.card then
        let type ← whnf l.appArg!
        if type.isAppOf ``Prod then return some ``Board.card_prod
        if type.isAppOf ``Sum then return some ``Board.card_sum
        if type.isAppOf ``Bool then return some ``Board.card_bool
        if type.isAppOf ``Option then return some ``Board.card_option
        if type.isAppOf ``Fin then return some ``Board.card_fin
        if type.isAppOf ``PUnit then return some ``Board.card_unit
      return none
    let mut r? ← rule? lhs
    if r?.isNone then r? ← rule? (← whnf lhs)
    let some r := r? | throwError "board: need a hypothesis for {lhs}"
    let mut todo := #[]
    for h in ← g.applyConst r do
      for k in ← boardReduce n h do
        todo := todo.push k
    return todo.toList

/-- Prove a goal `n ≤ b.W i` using local (last wins)
bounds of the same form, charging weights through
+,*,^,max, and Nat.card of simple types. See module docs. -/
elab "board_size" : tactic => focus do
  liftMetaTactic fun g => g.withContext <| withReducibleAndInstances do
    let h::rest ← g.applyConst ``Board.cast | throwError "cast"
    let todo ← boardReduce 200 h
    return ← (todo ++ rest).filterM fun j => return !(← j.isAssigned)
  evalTactic (← `(tactic| all_goals decide))

example (b : Board) (A : Type) (n : Nat) (h : Nat.card A ≤ b.M) (hn : n ≤ b.H) :
    Nat.card (A × Fin n × Bool) + b.K^3 ≤ b.L := by board_size

end BSD.Flat.Dim.Compress
end

@[expose] public section
namespace BSD.Flat.Dim.Compress.Board

def wide (b : Board) := 2^(b.H^4)

lemma wide_gt (b : Board) : b.L < b.wide :=
  b.bits.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _))

def tier (b : Board) (k : ℕ) := b.L * (b.H^10000)^(k+1)

lemma tier_zero (b : Board) : b.tier 0 = b.L * b.H^10000 := by
  simp [tier]

lemma tier_step (b : Board) (k : ℕ) : b.tier (k+1) = b.tier k * b.H^10000 := by
  unfold tier; rw [pow_succ (b.H^10000) (k+1), Nat.mul_assoc]

lemma tier_mono (b : Board) : Monotone b.tier := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [tier_step]
  exact Nat.le_mul_of_pos_right _ (by exact pow_pos (show 0 < b.H from b.one 1) _)

section
variable (h d a : ℕ)

/-- Constructor from an elementary grading. -/
def ofDiv (hb : 2^20 ≤ h) (dd : 128 ≤ d) (ap : 1 ≤ a)
    (bits : h^16511 * a^(16511/d) < 2^h) : Board where
  W i := h^i * a^(i/d)
  unit := by simp
  base := by simpa [Nat.div_eq_of_lt (show 1 < d by omega)]
  low := by simp [Nat.div_eq_of_lt (show 127 < d from dd), Nat.div_eq_of_lt (show 1 < d by omega)]
  bits := by simpa [Nat.div_eq_of_lt (show 1 < d by omega)]
  mono := fun _ _ hij =>
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hij)
      (Nat.pow_le_pow_right ap (Nat.div_le_div_right hij))
  mul i j := by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ap (Nat.div_add_div_le_add_div ..))

variable (hb : 2^20 ≤ h) (dd : 128 ≤ d) (ap : 1 ≤ a)
variable (bits : h^16511 * a^(16511/d) < 2^h)

theorem ofDiv_W (i : ℕ) : (ofDiv h d a hb dd ap bits).W i = h^i * a^(i/d) := rfl

theorem ofDiv_H : (ofDiv h d a hb dd ap bits).H = h := by
  simp [H, ofDiv_W, Nat.div_eq_of_lt (show 1 < d by omega)]

end

/-! ## Tier weakening tactic

Small max-plus expressions occur in inferred levels; weaken to
an explicit upper bound `max t₁ ... + n`. Proof via computing
cost over this base, charging additions on the right.

This tactic expects goals `x ≤ y` on Nat, where y is
`base + Y` with Y closed numeric and base a max-tree. It
tries to compute a bound `base + X` on x by propagating
offsets from base. Expressions built by max, additions of constants
on the right, and leaves closed or occurring under base. -/

namespace Tier
variable {a b d n m : ℕ}
theorem root (h : a ≤ d + n) (h' : n ≤ m) : a ≤ d + m :=
  h.trans (Nat.add_le_add_left h' _)
theorem leaf (a d : ℕ) : a ≤ d + a := Nat.le_add_left ..
theorem found (h : a ≤ d) : a ≤ d+0 := h
theorem maxRule (ha : a ≤ d+n) (hb : b ≤ d+m) : max a b ≤ d + max n m :=
  max_le (root ha (le_max_left ..)) (root hb (le_max_right ..))
theorem addRule (ha : a ≤ d+n) (b : ℕ) : a+b ≤ d+(n+b) := by
  rw [← Nat.add_assoc]; exact Nat.add_le_add_right ha _
theorem baseLeft (h : a ≤ d) (b : ℕ) : a ≤ max d b := h.trans (le_max_left ..)
theorem baseRight (h : a ≤ d) (b : ℕ) : a ≤ max b d := h.trans (le_max_right ..)
end Tier
end BSD.Flat.Dim.Compress.Board
end

public meta section
namespace BSD.Flat.Dim.Compress.Board.Tier
open Lean Meta Elab Tactic

private def subMax (x : Expr) : Nat → Expr → MetaM (Option Expr)
  | 0, _ => throwError "tier depth"
  | n+1, y => do
    if x == y then return some (← mkAppM ``Nat.le_refl #[x])
    if y.isAppOf ``Max.max then
      let l := y.appFn!.appArg!
      let r := y.appArg!
      if let some pf ← subMax x n l then
        return some (← mkAppM ``baseLeft #[pf, r])
      if let some pf ← subMax x n r then
        return some (← mkAppM ``baseRight #[pf, l])
    return none

private def reduce (base : Expr) : Nat → Expr → StateT (Std.HashMap Expr Expr) MetaM Expr
  | 0, _ => throwError "tier depth"
  | n+1, x => do
    let x := x.consumeMData
    if let some pf := (←get)[x]? then return pf
    let pf ←
      if !x.hasFVar then mkAppM ``leaf #[x, base]
      else if let some pf ← subMax x 128 base then mkAppM ``found #[pf]
      else if x.isAppOf ``Max.max then do
        mkAppM ``maxRule #[←reduce base n x.appFn!.appArg!, ←reduce base n x.appArg!]
      else if x.isAppOf ``HAdd.hAdd then do
        mkAppM ``addRule #[←reduce base n x.appFn!.appArg!, x.appArg!]
      else throwError "tier leaf {x}"
    modify fun m => m.insert x pf
    return pf


elab "tier_reduce_aux" : tactic => do
  liftMetaTactic fun g => g.withContext <| withReducibleAndInstances do
    let .app (.app _ x) y ← instantiateMVars (← g.getType)
      | throwError "not inequality"
    if !x.hasFVar && !y.hasFVar then return [g]
    unless y.isAppOf ``HAdd.hAdd do throwError "not addition rhs"
    let pf ← (reduce y.appFn!.appArg! 256 x).run' {}
    let h::rest ← g.applyConst ``root | throwError "tier"
    let more ← h.apply pf
    (more ++ rest).filterM fun j => return !(← j.isAssigned)

macro "tier_le" : tactic =>
  `(tactic| first
    | (tier_reduce_aux; decide)
    | omega)

example (k j : ℕ) : max (max (k+1000) (j+1)+1) (k+5)+1 ≤ max k j + 2000 := by
  tier_reduce_aux; decide

end BSD.Flat.Dim.Compress.Board.Tier
end
end OAI.NumberTheory.BirchSwinnertonDyer
