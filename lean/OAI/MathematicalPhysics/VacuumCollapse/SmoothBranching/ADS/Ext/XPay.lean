module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Interval arithmetic on real prices with several menus

`xpay` proves inequalities in ℝ between expressions in (possibly
more than one menu of) slots. For example

    xpay w [pageStep, xRate]

can use `w : 0 < x`, a relation `a.Next b`, and a definition
`y = x * a.ratio` to compare homogeneous expressions.

* `xpay w [..]` with `w` proving positivity of the weight (atom).
  Or just `xpay [..]` (scalar case with no weights).
* Goals: ≤ or <, or conjunctions of such.
* Hints:
  * `a.Next b` or `a=b` relating menus. Can use chains, either direction.
  * Extra **atoms**: supply `x=t` or `t≤x ∧ x≤u` (real). When the tactic
    meets `x`, it bounds it by recursing on these hints.
* Expressions can use slots of these menus. With no menu hints, can
  still use a single menu. Can also always use coarse slots (`c`).
* Arithmetic: +, -, *, / (denominators must be positive),
  inverse, numeral natural powers, max and min. Decimal literals
  with negative powers of ten (e.g. `0.99`).
* Homogeneous expressions only: scalars, or prices all of the form
  weight × scalar. Addition and comparisons require the same weight;
  multiplication or division by scalars only. Zero has either weight.

This is interval arithmetic, not LP (`eprice`). Besides atoms
supplied with intervals, intervals can arise due to using a **single
slot index in multiple menus**. In such cases we pick a representative
and have simple bounds on ratios. Prefer to arrange your arithmetic
so the slots accessed have different indices; the tactic can then
try to do exact comparisons.

Syntax driven (unfolds abbreviations and `price_def` at head as
in `dprice`; atom forms and menus should be consistent, even after
this unfolding). Exposed declarations, no metavariables. Keep powers,
sizes of slot polynomials and coefficients modest.

Width bounds between menus: a slot and its counterpart are compared
by ≤ (along Next) and simple factors 0.999/1.001. The search keeps
closed intervals. Uses order of encounter to pick representatives. Can
fail if dealing with the same slots in both menus, e.g., monotonicity
of ratio inequalities when you'd need correlated differences. Menu
hints must form a connected graph. See examples at end.

The implementation uses the same basic price comparison as
`dprice` (but none of the K-valuation layer). We reuse its certificate
lemmas; parts of this metaprogram are adapted from there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Ultra Ultra.Auction DPrice

/-! ## Facts for the mixed slot hierarchy -/

public section
open Bazaar

variable [Request] [Design]

theorem coarse_low (p : ℚ) (hp : Slot.Coarse p) :
    BigOver (coin light p) Two :=
  let r := rung light p hp
  big_trans _ _ _ (Market.gap_one _ r)
    (big_trans _ _ _ (Market.gap_two _ r)
      (big_trans _ _ _ (Market.gap_base _ r) Market.anchor_gap))

theorem coarse_gap (p q : ℚ) (hp : Slot.Coarse p) (hq : Slot.Coarse q) (lt : p < q) :
    BigOver (coin light q) (coin light p) :=
  let r := rung light q hq
  big_trans _ _ _ (Market.gap_one _ r)
    (big_trans _ _ _ (Market.gap_two _ r) (Bazaar.gap light p q hp hq lt))

omit [Request] [Design] in
theorem coarse_key (p : ℚ) (hp : Slot.Valid p) (h : decide (p ≤ 200) = true) :
    Slot.Coarse p := ⟨hp, of_decide_eq_true h⟩

variable [Forecast]

theorem cross (a : Menu) (p q : ℚ) (hp : Slot.Coarse p) (hq : Menu.Valid q) (lt : p < q) :
    BigOver (coin (localSrc a) q) (coin light p) :=
  let r := rung (localSrc a) q hq
  big_trans _ _ _ (Market.gap_one _ r)
    (big_trans _ _ _ (Market.gap_two _ r) (gap_light (localSrc a) p q hp hq lt))

def Step (a b : Menu) (d : ℕ) : Prop :=
  ∀ q, a.v q ≤ b.v q + d

namespace Step
variable (a b : Menu)

theorem fwd (h : a.Next b) : Step a b 0 := h.le

theorem bwd (h : a.Next b) : Step b a 1 := h.small

theorem refl : Step a a 0 := fun _ => le_rfl

theorem eq (h : a = b) : Step a b 0 := h ▸ refl a

theorem qe (h : a = b) : Step b a 0 := eq b a h.symm

theorem trans (c : Menu) (d e : ℕ) (h : Step a b d) (k : Step b c e) :
    Step a c (d + e) := by
  intro q; have := h q; have := k q; omega

variable (d : ℕ) (h : Step a b d) (hd : decide (d ≤ 1024) = true)
include h hd

set_option exponentiation.threshold 4096 in
private theorem small (q : ℚ) (hq : Menu.Valid q) :
    a.v q * 1000 ≤ b.v q * 1001 := by
  have m := Nat.pow_le_pow_right (n := 2) (by decide) (show 20 ≤ 4096 by decide)
  have h₁ : 2^20 ≤ b.v q :=
    m.trans ((Slot.base_step Request.k).le.trans (b.start hq))
  have := of_decide_eq_true hd
  have := h q
  omega

theorem gap (p q : ℚ) (hp : Menu.Valid p) (hq : Menu.Valid q) (lt : p < q) :
    BigOver (coin (localSrc b) q) (coin (localSrc a) p) := by
  have r := rung (localSrc b) q hq
  refine big_trans _ _ _ (Market.gap_one _ r) (big_trans _ _ _ (Market.gap_two _ r) ?_)
  refine Market.looseLink _ _ (a.one_lt hp) (Ev.of_forall ?_)
  intro _
  change _ ≤ (b.v q : ℝ) * 2
  have := small a b d h hd q hq
  have e : Slot.step (a.v p) ≤ b.v q * 2 :=
    (a.step hp hq lt).trans (by omega)
  exact_mod_cast e

theorem upper (q : ℚ) (hq : Menu.Valid q) :
    (a.v q : ℝ) ≤ 1.001 * (b.v q : ℝ) := by
  have e : (a.v q : ℝ) * 1000 ≤ (b.v q : ℝ) * 1001 := by
    exact_mod_cast small a b d h hd q hq
  linarith only [e]

theorem lower (q : ℚ) (hq : Menu.Valid q) :
    0.999 * (a.v q : ℝ) ≤ (b.v q : ℝ) := by
  linarith only [upper a b d h hd q hq, Nat.cast_nonneg (α := ℝ) (b.v q)]

end Step

theorem le (a b : Menu) (h : Step a b 0) (q : ℚ) :
    (a.v q : ℝ) ≤ (b.v q : ℝ) := Nat.cast_le.mpr (h q)

theorem coarse_slot (a : Menu) (q : ℚ) (hq : Slot.Coarse q) :
    (a.v q : ℝ) = (c q : ℝ) := by rw [a.agree hq]

end

/-! ## Elementary interval facts -/

public section

abbrev Pair (x y z : ℝ) := y ≤ x ∧ x ≤ z

namespace Pair

theorem mk (x a b : ℝ) (p : a ≤ x) (q : x ≤ b) : Pair x a b := ⟨p, q⟩

theorem exact (x : ℝ) : Pair x x x := ⟨le_rfl, le_rfl⟩

section
variable (x a b y c d : ℝ) (h : Pair x a b) (k : Pair y c d)
include h k

theorem glue (z : ℝ) (l : x ≤ z ∧ z ≤ y) :
    Pair z a d := ⟨h.1.trans l.1, l.2.trans k.2⟩

theorem le (l : b ≤ c) : x ≤ y := h.2.trans (l.trans k.1)

theorem lt (l : b < c) : x < y := h.2.trans_lt (l.trans_le k.1)

theorem add : Pair (x+y) (a+c) (b+d) :=
  ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

omit h k in
private theorem side (l u : ℝ) (p : Pair x a b) (q : Pair (a*y) l u) (r : Pair (b*y) l u) :
    Pair (x*y) l u := by
  rcases le_total 0 y with t|t
  · exact ⟨q.1.trans (mul_le_mul_of_nonneg_right p.1 t),
      (mul_le_mul_of_nonneg_right p.2 t).trans r.2⟩
  · exact ⟨r.1.trans (mul_le_mul_of_nonpos_right p.2 t),
      (mul_le_mul_of_nonpos_right p.1 t).trans q.2⟩

theorem product (l u : ℝ)
    (l₀ : l ≤ a*c) (u₀ : a*c ≤ u) (l₁ : l ≤ a*d) (u₁ : a*d ≤ u)
    (l₂ : l ≤ b*c) (u₂ : b*c ≤ u) (l₃ : l ≤ b*d) (u₃ : b*d ≤ u) :
    Pair (x*y) l u := by
  apply side x a b y l u h
  · rw [mul_comm]
    exact side y c d a l u k (by rw [mul_comm]; exact ⟨l₀, u₀⟩)
      (by rw [mul_comm]; exact ⟨l₁, u₁⟩)
  · rw [mul_comm]
    exact side y c d b l u k (by rw [mul_comm]; exact ⟨l₂, u₂⟩)
      (by rw [mul_comm]; exact ⟨l₃, u₃⟩)

theorem mx (l u : ℝ) (p : max a c = l) (q : max b d = u) :
    Pair (max x y) l u := by
  subst l u
  exact ⟨max_le_max h.1 k.1, max_le_max h.2 k.2⟩

theorem mn (l u : ℝ) (p : min a c = l) (q : min b d = u) :
    Pair (min x y) l u := by
  subst l u
  exact ⟨min_le_min h.1 k.1, min_le_min h.2 k.2⟩

end

variable (x a b : ℝ)

theorem neg (h : Pair x a b) : Pair (-x) (-b) (-a) :=
  ⟨neg_le_neg h.2, neg_le_neg h.1⟩

theorem inv (h : Pair x a b) (p : 0 < a) : Pair x⁻¹ b⁻¹ a⁻¹ := by
  rw [← one_div x, ← one_div b, ← one_div a]
  exact ⟨one_div_le_one_div_of_le (p.trans_le h.1) h.2,
   one_div_le_one_div_of_le p h.1⟩

theorem ofEq (h : Pair x a b) (y : ℝ) (e : y = x) : Pair y a b :=
  e.symm ▸ h

end Pair

variable (x y : ℝ)

theorem refl : x ≤ x := le_rfl
theorem ofEq (h : x = y) : x ≤ y := h.le
theorem ofLt (h : x < y) : x ≤ y := h.le

theorem maxL (h : y ≤ x) : max x y = x := max_eq_left h
theorem maxR (h : x ≤ y) : max x y = y := max_eq_right h
theorem minL (h : x ≤ y) : min x y = x := min_eq_left h
theorem minR (h : y ≤ x) : min x y = y := min_eq_right h

theorem sub : x-y = x + -y := sub_eq_add_neg x y
theorem div : x/y = x * y⁻¹ := div_eq_mul_inv x y
theorem pow0 : x^0 = 1 := pow_zero x
theorem pow1 : x^1 = x := pow_one x
theorem powAdd (m n : ℕ) : x^(m+n) = x^m * x^n := pow_add x m n

namespace E

noncomputable abbrev pow (x : ℝ) (n : ℕ) := x^n
noncomputable abbrev mx (x y : ℝ) := max x y
noncomputable abbrev mn (x y : ℝ) := min x y
abbrev le (x y : ℝ) := x ≤ y
abbrev lt (x y : ℝ) := x < y

end E
end

/-! ## Endpoints of intervals

As in the `dprice` implementation, but we have to use the mixed hierarchy.
-/

meta section

open Lean Meta
open Ultra.Grow (call num)

structure Weight where
  x : Expr := mkConst ``r1
  pos : Expr := mkConst ``p1
  /-- False if default (one) -/
  set : Bool := false
  deriving Inhabited

-- A real expression `x`, its canonical form (weight and integer
-- polynomial numerator/denominator), and a proof of `Rate`.

structure Cash where
  x : Expr
  w : Weight := {}
  p : H
  d : H := H.one
  pf : Expr
  deriving Inhabited

namespace Cash

def zero : Cash := ⟨mkConst ``r0, {}, .int 0, .int 1, mkConst ``Rate.zero⟩
def one : Cash := ⟨mkConst ``r1, {}, .int 1, .int 1, mkConst ``Rate.one⟩

def neg (a : Cash) : CoreM Cash := do
  let (p, hp) ← a.p.opposite
  return ⟨call ``rneg #[a.x], a.w, p, a.d,
    call ``Rate.neg #[a.x, a.w.x, a.p.e, a.d.e, p.e, a.pf, hp]⟩

/-- If zero. -/
def rescale (a : Cash) (w : Weight) : Cash :=
  { a with w, pf := call ``Rate.scale #[a.x, a.w.x, a.d.e, w.x, w.pos, a.pf] }

def checkH : H → CoreM Unit
  | .int n =>
    if n.natAbs.log2 >= 4096 then throwError "xpay: coefficient too large"
    else pure ()
  | .node _ _ a b _ => do
    checkSystem "xpay coefficient"
    checkH a
    checkH b

def check (a : Cash) : CoreM Unit := do checkH a.p; checkH a.d

def add (a b : Cash) : CoreM Cash := do
  a.check
  b.check
  let mut a := a
  let mut b := b
  if a.w.set != b.w.set then
    if a.p.isZero then a := a.rescale b.w
    else if b.p.isZero then b := b.rescale a.w
    else throwError "xpay: prices not all at the same weight"
  let x := call ``radd #[a.x, b.x]
  let args := #[a.x, a.w.x, a.p.e, a.d.e, b.x, b.p.e]
  if a.d.e == b.d.e then
    let (p, hp) ← a.p.add b.p
    return ⟨x, a.w, p, a.d, call ``Rate.add' (args ++ #[p.e, a.pf, b.pf, hp])⟩
  let (d, hd) ← a.d.mul b.d
  let (u, hu) ← a.p.mul b.d
  let (v, hv) ← b.p.mul a.d
  let (p, hp) ← u.add v
  return ⟨x, a.w, p, d, call ``Rate.add (args ++
    #[b.d.e, u.e, v.e, p.e, d.e, a.pf, b.pf, hu, hv, hp, hd])⟩

def wrap (c : Cash) (name : Name) (x y t : Expr) : Cash :=
  { c with x := t, pf := call name #[x, c.w.x, c.p.e, c.d.e, y, c.pf] }

def mul (a b : Cash) (t : Expr) : CoreM Cash := do
  a.check
  b.check
  let swap := b.w.set
  let (a, b) := if swap then (b, a) else (a, b)
  if b.w.set then throwError "xpay: multiplied the weight twice"
  let (d, hd) ← a.d.mul b.d
  let (p, hp) ← a.p.mul b.p
  let pf := call ``Rate.mul
    #[a.x, a.w.x, a.p.e, a.d.e, b.x, b.p.e, b.d.e, p.e, d.e, a.pf, b.pf, hp, hd]
  let c : Cash := ⟨t, a.w, p, d, pf⟩
  if swap then return c.wrap ``Rate.swap b.x a.x t
  return c

def inv (s : Hierarchy) (a : Cash) : CoreM Cash := do
  if a.w.set then throwError "xpay: inverting the weight"
  return ⟨call ``rinv #[a.x], {}, a.d, a.p,
    call ``Rate.inv #[a.x, a.p.e, a.d.e, a.pf, ← a.p.good s]⟩

def sign : H → Ordering
  | .int n => compare n 0
  | .node _ _ r _ _ => sign r

/-- true: strict, false: equal -/
def cert (s : Hierarchy) (a b : Cash) : CoreM (Bool × Expr) := do
  let c ← b.add (← a.neg)
  if c.p.isZero then
    return (false, call ``Rate.eq #[a.x, c.w.x, c.d.e, b.x, c.pf])
  else
    return (true, call ``Rate.lt
      #[a.x, c.w.x, c.p.e, c.d.e, b.x, c.pf, ← c.p.good s])

def nat (n : Nat) : Cash :=
  ⟨call ``rnat #[num n], {}, .int n, H.one, call ``Rate.nat #[num n]⟩

def sci (i k : Nat) : Cash :=
  ⟨call ``rsci #[num i, num k], {}, .int i, .int (10^k),
   call ``Rate.sci #[num i, num k]⟩

end Cash

partial def head (e : Expr) : MetaM Expr := withIncRecDepth do
  let e := Build.head e
  let some n := e.getAppFn.constName? | return e
  if n == ``c then return e
  let env ← getEnv
  let ab := match env.find? n with
  | some (.defnInfo d) => d.hints.isAbbrev && !env.isProjectionFn n
  | _ => false
  if ab || (unfoldExt.getState env).contains n then
    if let some e' ← delta? e then return ← head e'
  return e

/-! ## Building the hierarchy -/

-- Reasoning about slopes: shortest paths for Step on menu nodes.

structure Hop where
  d : Nat
  pf : Expr
  deriving Inhabited

structure Net where
  -- Request, Design (if using coarse slots), Forecast (if using menus)
  cfg : Array Expr := #[]
  menus : Array Expr := #[]
  hops : Std.HashMap (Nat × Nat) Hop := {}
  deriving Inhabited

namespace Net

def base (s : Net) := s.cfg.extract 0 2

def find? (s : Net) (x : Expr) : MetaM (Option Nat) := do
  if let some i := s.menus.idxOf? x then return some i
  withReducible <| s.menus.findIdxM? fun y => isDefEq x y

def setup (s : Net) (cfg : Array Expr) : MetaM Net := do
  for x in s.cfg, y in cfg do
    unless ← isDefEq x y do throwError "xpay: inconsistent configuration"
  if s.cfg.size ≥ cfg.size then return s
  return {s with cfg}

def put (s : Net) (i j : Nat) (h : Hop) : Net :=
  if s.hops[(i, j)]?.any (fun g => g.d ≤ h.d) then s
  else {s with hops := s.hops.insert (i, j) h}

def add (s : Net) (x : Expr) : MetaM (Nat × Net) := do
  if let some i ← s.find? x then return (i, s)
  let i := s.menus.size
  if i ≥ 32 then throwError "xpay: too many menus"
  let s := {s with menus := s.menus.push x}
  return (i, s.put i i ⟨0, call ``Step.refl (s.cfg.push x)⟩)

def edge (s : Net) (cfg : Array Expr) (x y pf : Expr) (step : Bool) : MetaM Net := do
  let s ← s.setup cfg
  let (i, s) ← s.add x
  let (j, s) ← s.add y
  let args := s.cfg ++ #[x, y, pf]
  let s := s.put i j ⟨0, call (if step then ``Step.fwd else ``Step.eq) args⟩
  return s.put j i ⟨if step then 1 else 0, call (if step then ``Step.bwd else ``Step.qe) args⟩

def close (s : Net) : MetaM Net := do
  let m := s.menus.size
  let mut s := s
  for k in [:m] do
    for i in [:m] do
      if let some h := s.hops[(i, k)]? then
        for j in [:m] do
          if let some g := s.hops[(k, j)]? then
            s := s.put i j ⟨h.d+g.d, call ``Step.trans
              (s.cfg ++ #[s.menus[i]!, s.menus[k]!, s.menus[j]!,
                num h.d, num g.d, h.pf, g.pf])⟩
  unless s.hops.size == m*m do throwError "xpay: menu hints must form a connected graph"
  return s

def hop (s : Net) (i j : Nat) : Hop := s.hops[(i, j)]!

end Net

/-- A slot used as an atom by the polynomial solver. -/
structure SlotAtom where
  q : Rat
  id? : Option Nat  -- none for coarse
  deriving Inhabited

structure Purse where
  net : Net := {}
  slots : Std.HashMap Nat SlotAtom := {}
  w : Weight := {}
  deriving Inhabited

-- Order embedding for admissible keys.

def rank (q : Rat) : Nat :=
  (q.num.toNat <<< 131075) / q.den + 1

def yes := mkConst ``Ultra.Grow.rflTrue

def valid (q : Rat) : Expr :=
  call (if q ≤ 200 then ``coarse_key else ``Bazaar.menu_valid)
    #[Market.keyExpr q, Market.validProof q, yes]

def hierarchy (s : Purse) : Hierarchy where
  size := 0
  gap x y :=
    let n := s.net
    let ⟨q, j⟩ := s.slots[x.id]!
    if y.id == 0 then
      match j with
      | none => call ``coarse_low (n.base ++ #[Market.keyExpr q, valid q])
      | some j => call ``DPrice.lower
          (n.cfg ++ #[n.menus[j]!, Market.keyExpr q, valid q])
    else
      let ⟨p, i⟩ := s.slots[y.id]!
      let args := #[Market.keyExpr p, Market.keyExpr q, valid p, valid q, Market.ltProof p q]
      match j, i with
      | none, _ => call ``coarse_gap (n.base ++ args)
      | some j, none => call ``cross (n.cfg ++ #[n.menus[j]!] ++ args)
      | some j, some i =>
        if i == j then call ``DPrice.gap (n.cfg ++ #[n.menus[j]!] ++ args)
        else
          let h := n.hop i j
          call ``Step.gap (n.cfg ++ #[n.menus[i]!, n.menus[j]!, num h.d, h.pf, yes] ++ args)

/-! ## Interval certificates -/

structure Interval where
  x : Expr
  lo : Cash
  hi : Cash
  pf : Expr -- Pair x lo hi
  deriving Inhabited

/-- Extra atom readings: equality or lower and upper. -/
structure Hint where
  x : Expr
  a : Expr
  b : Option Expr
  pf : Expr

structure State extends Purse where
  keys : Std.HashMap Expr Rat := {}
  quot : Std.HashMap Expr Interval := {}
  active : Std.HashSet Expr := {}
  hints : Std.HashMap Expr Hint := {}
  -- Also a shape index into hints.
  shaped : Std.HashMap Expr (Array Expr) := {}
  -- Memoize endpoint arithmetic that can occur at several corners.
  times : Std.HashMap (Expr × Expr) Cash := {}
  compared : Std.HashMap (Expr × Expr) (Bool × Expr) := {}

abbrev M := StateRefT State MetaM

namespace Cash

def times (a b : Cash) : M Cash := do
  if let some r := (← get).times[(a.x, b.x)]? then return r
  let c ← a.mul b (call ``rmul #[a.x, b.x])
  modify fun s => {s with times := s.times.insert (a.x, b.x) c}
  return c

def cmp (a b : Cash) : CoreM Ordering := do
  if a.x == b.x then return .eq
  return sign (← a.add (← b.neg)).p

def rel (a b : Cash) (strict := false) : M Expr := do
  if !strict && a.x == b.x then return call ``refl #[a.x]
  let (lt, h) ← match (← get).compared[(a.x, b.x)]? with
    | some k => pure k
    | none => do
      let r ← cert (hierarchy (← get).toPurse) a b
      modify fun s => {s with compared := s.compared.insert (a.x, b.x) r}
      pure r

  if strict then
    unless lt do throwError "xpay: expected strict gap"
    return h
  return call (if lt then ``ofLt else ``ofEq) #[a.x, b.x, h]

def choose (a b : Cash) (mx : Bool) : M (Cash × Expr) := do
  if (← a.cmp b) == .gt then
    return (if mx then a else b,
      call (if mx then ``maxL else ``minR) #[a.x, b.x, ← b.rel a])
  else
    return (if mx then b else a,
      call (if mx then ``maxR else ``minL) #[a.x, b.x, ← a.rel b])

end Cash

namespace Interval

-- Interval arithmetic; for products the range is spanned by
-- corner products. Comparison is exact *on these endpoints*
-- by our choice of a slot hierarchy.

def val (a : Cash) : Interval :=
  ⟨a.x, a, a, call ``Pair.exact #[a.x]⟩

def args (a : Interval) := #[a.x, a.lo.x, a.hi.x]
def unary (a : Interval) := a.args.push a.pf
def binary (a b : Interval) := a.args ++ b.args ++ #[a.pf, b.pf]

def congr (a : Interval) (x pf : Expr) : Interval :=
  ⟨x, a.lo, a.hi, call ``Pair.ofEq (a.unary ++ #[x, pf])⟩

def neg (a : Interval) : M Interval := do
  let l ← a.hi.neg
  let u ← if a.hi.x == a.lo.x then pure l else a.lo.neg
  return ⟨call ``rneg #[a.x], l, u, call ``Pair.neg a.unary⟩

def inv (a : Interval) : M Interval := do
  let s := hierarchy (← get).toPurse
  let l ← a.hi.inv s
  let u ← if a.hi.x == a.lo.x then pure l else a.lo.inv s
  return ⟨call ``rinv #[a.x], l, u,
    call ``Pair.inv (a.unary.push (← Cash.zero.rel a.lo true))⟩

def add (a b : Interval) : M Interval := do
  let l ← a.lo.add b.lo
  let u ← if a.lo.x == a.hi.x && b.lo.x == b.hi.x then pure l else a.hi.add b.hi
  return ⟨call ``radd #[a.x, b.x], l, u, call ``Pair.add (a.binary b)⟩

def mul (a b : Interval) : M Interval := do
  let p ← a.lo.times b.lo
  let rest := #[← a.lo.times b.hi, ← a.hi.times b.lo, ← a.hi.times b.hi]
  let mut l := p
  let mut u := p
  for c in rest do
    if (← c.cmp l) == .lt then l := c
    if (← c.cmp u) == .gt then u := c
  let mut args := a.binary b ++ #[l.x, u.x]
  for c in (#[p] ++ rest) do
    args := args ++ #[← l.rel c, ← c.rel u]
  return ⟨call ``rmul #[a.x, b.x], l, u, call ``Pair.product args⟩

def order (a b : Interval) (mx : Bool) : M Interval := do
  let (l, p) ← a.lo.choose b.lo mx
  let (u, q) ← a.hi.choose b.hi mx
  return ⟨call (if mx then ``E.mx else ``E.mn) #[a.x, b.x], l, u,
    call (if mx then ``Pair.mx else ``Pair.mn) (a.binary b ++ #[l.x, u.x, p, q])⟩

partial def pow (a : Interval) (n : Nat) : M Interval := withIncRecDepth do
  if n > 4096 then throwError "xpay: power too large"
  let x := call ``E.pow #[a.x, num n]
  if n == 0 then return (val Cash.one).congr x (call ``pow0 #[a.x])
  if n == 1 then return a.congr x (call ``pow1 #[a.x])
  let half := n % 2 == 0
  let k := if half then n/2 else n-1
  let p ← pow a k
  let q ← if half then pure p else pow a 1
  return (← p.mul q).congr x (call ``powAdd #[a.x, num k, num (n-k)])

end Interval

/-! ## Reading slots -/

def modifyNet {α} (f : Net → MetaM (α × Net)) : M α := do
  let (a, n) ← f (← get).net
  modify fun s => {s with net := n}
  return a

/-- Resolve a fine slot's menu in the graph, possibly starting a
one-vertex graph. -/
def menuId (args : Array Expr) : M Nat := modifyNet fun n => do
  let n ← n.setup (args.extract 0 3)
  let (i, n') ← n.add args[3]!
  if n.menus.size != n'.menus.size && !n.menus.isEmpty then
    throwError "xpay: need hint relating menus (at {args[3]!})"
  return (i, n')

def coarseCfg (args : Array Expr) : M Unit := modifyNet fun n =>
  return ((), ← n.setup (args.extract 0 2))

def fineNat (args : Array Expr) (q : Rat) : Expr :=
  call ``Menu.v (args.push (Market.keyExpr q))

def fine (n : Net) (i : Nat) (q : Rat) : Expr :=
  call ``rnat #[fineNat (n.cfg.push n.menus[i]!) q]

def pivot (q : Rat) (id? : Option Nat) : M (Cash × SlotAtom) := do
  let r := rank q
  let s ← get
  let atom := s.slots[r]?.getD ⟨q, id?⟩
  if atom.q != q then throwError "xpay: slot key collision"
  let x := match atom.id? with
    | some i => fine s.net i q
    | none => call ``rnat #[call ``c (s.net.base.push (Market.keyExpr q))]
  set {s with slots := s.slots.insert r atom}
  let p := H.var ⟨r, mkLambda `i .default (mkConst ``UIdx) x⟩
  return (⟨x, {}, p, H.one, call ``Rate.atom #[x]⟩, atom)

def coarse (args : Array Expr) (q : Rat) : M Interval := do
  if q > 200 then throwError "xpay: not a coarse key"
  coarseCfg args
  return .val (← pivot q none).1

def menu (args : Array Expr) (q : Rat) : M Interval := do
  if q ≤ 200 then
    return (← coarse args q).congr (call ``rnat #[fineNat args q])
      (call ``coarse_slot (args ++ #[Market.keyExpr q, valid q]))
  if q > 245 then throwError "xpay: not a menu key"
  let i ← menuId args
  let (p, key) ← pivot q (some i)
  let some j := key.id? | throwError "xpay: missing pivot"
  if i == j then return .val p
  let n := (← get).net

  let side (a b : Nat) (low : Bool) : M (Cash × Expr) := do
    let args := n.cfg ++ #[n.menus[a]!, n.menus[b]!]
    let h := n.hop a b
    if h.d == 0 then
      return (p, call ``le (args ++ #[h.pf, Market.keyExpr q]))
    return (← (Cash.sci (if low then 999 else 1001) 3).times p,
      call (if low then ``Step.lower else ``Step.upper)
        (args ++ #[num h.d, h.pf, yes, Market.keyExpr q, valid q]))
  let (l, lh) ← side j i true
  let (u, uh) ← side i j false
  let x := fine n i q
  return ⟨x, l, u, call ``Pair.mk #[x, l.x, u.x, lh, uh]⟩

/-! ## Frontend -/

def check (x y : Expr) : MetaM Unit :=
  unless ← fitsDefEq x y do throwError "xpay: unexpected {x} (expected {y})"

def key (e : Expr) : M Rat := do
  if let some q := (← get).keys[e]? then return q
  let some q ← Market.readKey? e | throwError "xpay: invalid slot key"
  modify fun s => {s with keys := s.keys.insert e q}
  return q

def addHint (pf : Expr) : M Unit := do
  let ty ← inferType pf >>= instantiateMVars
  if pf.hasMVar || ty.hasMVar then throwError "xpay: hint has metavariables"
  match_expr (meta := false) ← head ty with
  | Menu.Next r d f a b => edge #[r, d, f] a b true
  | Eq α x y =>
    let α ← head α
    if α.isAppOfArity ``Menu 3 then
      edge α.getAppArgs x y false
    else
      check α (mkConst ``Real)
      add ⟨x, y, none, pf⟩
  | And a b =>
    unless a.isAppOfArity ``LE.le 4 && b.isAppOfArity ``LE.le 4 do
      throwError "xpay: expected lower and upper"
    check (a.getArg! 0) (mkConst ``Real)
    check (b.getArg! 0) (mkConst ``Real)
    let x := a.appArg!
    let l := a.getArg! 2
    let u := b.appArg!
    check a (call ``E.le #[l, x])
    check b (call ``E.le #[x, u])
    add ⟨x, l, some u, pf⟩
  | _ => throwError "xpay: unexpected hint {pf}"
where
  edge cfg x y step : M Unit := modifyNet fun n =>
    return ((), ← n.edge cfg x y pf step)

  add (h : Hint) : M Unit := do
    let x ← head h.x
    modify fun s => {s with
      hints := s.hints.insert x h
      shaped := s.shaped.insert x.getAppFn (((s.shaped.get? x.getAppFn).getD #[]).push x)}

/-- Only tries defeq on candidates with same head. -/
def hint? (x : Expr) : M (Option Hint) := do
  let s ← get
  if let some h := s.hints[x]? then return some h
  if let some xs := s.shaped[x.getAppFn]? then
    for y in xs do
      if ← withReducible (isDefEq x y) then return s.hints[y]?
  return none

-- Consult hints first; otherwise use interval arithmetic on
-- supported operations; otherwise try to recognize the weight.

partial def parse (e : Expr) : M Interval := withIncRecDepth do
  if let some c := (← get).quot[e]? then return c
  check (← inferType e) (mkConst ``Real)
  let x ← head e
  let c ← if let some h ← hint? x then hinted h else arith x
  withTransparency .all <| check e c.x
  let c := {c with x := e}
  modify fun s => {s with quot := s.quot.insert e c}
  return c
where
  hinted (h : Hint) : M Interval := do
    if (← get).active.contains h.x then throwError "xpay: cyclic hint"
    modify fun s => {s with active := s.active.insert h.x}
    let a ← parse h.a
    let c ← if let some y := h.b then do
      let b ← parse y
      pure ⟨h.x, a.lo, b.hi, call ``Pair.glue (a.binary b ++ #[h.x, h.pf])⟩
    else pure (a.congr h.x h.pf)
    modify fun s => {s with active := s.active.erase h.x}
    return c

  arith (x : Expr) : M Interval := do
    match_expr (meta := false) x with
    | HAdd.hAdd _ _ _ _ a b => return ← (← parse a).add (← parse b)
    | HSub.hSub _ _ _ _ a b =>
      return (← (← parse a).add (← (← parse b).neg)).congr
        (call ``rsub #[a, b]) (call ``sub #[a, b])
    | Neg.neg _ _ a => return ← (← parse a).neg
    | HMul.hMul _ _ _ _ a b => return ← (← parse a).mul (← parse b)
    | HDiv.hDiv _ _ _ _ a b =>
      return (← (← parse a).mul (← (← parse b).inv)).congr
        (call ``rdiv #[a, b]) (call ``div #[a, b])
    | Inv.inv _ _ a => return ← (← parse a).inv
    | HPow.hPow _ _ _ _ a n =>
      if let some i := n.nat? then return ← (← parse a).pow i
      if let some i := n.rawNatLit? then return ← (← parse a).pow i
    | Max.max _ _ a b => return ← (← parse a).order (← parse b) true
    | Min.min _ _ a b => return ← (← parse a).order (← parse b) false
    | Nat.cast _ _ n =>
      let n ← head n
      if n.isAppOfArity ``Menu.v 5 then
        return ← menu n.appFn!.getAppArgs (← key n.appArg!)
      if n.isAppOfArity ``c 3 then
        return ← coarse n.appFn!.getAppArgs (← key n.appArg!)
      if let some i := n.nat? then return .val (.nat i)
      if let some i := n.rawNatLit? then return .val (.nat i)

    | OfNat.ofNat _ n _ =>
      if let some i := n.rawNatLit? then
        return .val (if i == 0 then .zero else if i == 1 then .one else .nat i)
    | OfScientific.ofScientific _ _ n b d =>
      if let (some i, some k) := (n.rawNatLit?, d.rawNatLit?) then
        if b.isConstOf ``Bool.true && k ≤ 256 then return .val (.sci i k)
    | _ => pure ()
    let w := (← get).w
    if w.set && (← withReducible (isDefEq e w.x)) then
      return .val ⟨w.x, w, H.one, H.one, call ``Rate.wt #[w.x, w.pos]⟩
    throwError "xpay: cannot price {e}"

partial def solve (goal : Expr) : M Expr := withIncRecDepth do
  match_expr (meta := false) ← head goal with
  | And a b => return call ``And.intro #[a, b, ← solve a, ← solve b]
  | LE.le _ _ a b => cmp a b false
  | LT.lt _ _ a b => cmp a b true
  | GE.ge _ _ b a => cmp a b false
  | GT.gt _ _ b a => cmp a b true
  | _ => throwError "xpay: expected real inequality"
where
  cmp (a b : Expr) (lt : Bool) : M Expr := do
    let l ← parse a
    let r ← parse b
    check goal (call (if lt then ``E.lt else ``E.le) #[a, b])
    return call (if lt then ``Pair.lt else ``Pair.le)
      ((l.binary r).push (← l.hi.rel r.lo lt))

open Elab Tactic

def setup (w : Term) : TacticM Weight := do
  let pf ← elabTerm w none >>= instantiateMVars
  let t ← inferType pf >>= instantiateMVars
  unless t.isAppOfArity ``LT.lt 4 && !pf.hasMVar && !t.hasMVar do
    throwError "xpay: expected proof of positive weight"
  check (t.getArg! 0) (mkConst ``Real)
  let x := t.appArg!
  check t (call ``E.lt #[mkConst ``r0, x])
  return ⟨x, pf, true⟩

def run (w : Option Term) (hs : Array Term) : TacticM Unit :=
  closeMainGoalUsing `xpay fun goal _ => do
    let w ← if let some t := w then setup t else pure {}
    let hs ← hs.mapM fun h => elabTerm h none >>= instantiateMVars
    let goal ← instantiateMVars goal
    if goal.hasMVar then throwError "xpay: goal has metavariables"
    let act : M Expr := do
      hs.forM addHint
      modifyNet fun n => return ((), ← n.close)
      solve goal
    act.run' {w}

end

public meta section

scoped elab &"xpay" " [" hs:term,* "]" : tactic =>
  run none hs.getElems

scoped elab &"xpay" w:term:max " [" hs:term,* "]" : tactic =>
  run (some w) hs.getElems

end

/-! ## Examples -/

example : 7.2 < max (-1 : ℝ) (9 / 1) ∧ min (3 : ℝ) 4 ≤ 3 := by xpay []

variable [Request] [Design] [Forecast] (a b : Menu) {x : ℝ}

example : (a.v 140 : ℝ) ≤ c 140 ∧ 1 + (c 140 : ℝ) < a.v 240 := by xpay []

example (h : 0 < x) (s : a.Next b) :
    x / (b.v 240.2 : ℝ)^3 < x / ((a.v 240.2 : ℝ)^2 * c 140) := by
  xpay h [s]

example (h : 0 < x) {y d : ℝ} (s : a.Next b)
    (hy : y = x * a.v 240)
    (hd : 0 ≤ d ∧ d ≤ y / a.v 240.3) :
    x * c 140 < y / b.v 235 - max d 0 := by
  xpay h [s, hy, hd]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
