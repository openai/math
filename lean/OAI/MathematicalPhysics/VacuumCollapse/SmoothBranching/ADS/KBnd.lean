module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# `kbnd`: closed rational interval arithmetic on K

For numerical estimates with zoom coordinates.
See tactic docstring below for syntax, capabilities and limitations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KBnd

set_option autoImplicit false

open ZoomCalc
open KArith (Code)

@[expose] public section
noncomputable section
open scoped KArith

variable [Zoom]

abbrev ground : KArith.Ground := .mk K

abbrev v : Code → K := @Code.val ground

local notation "Z" => (⟨0,0,0⟩ : Code)
local notation "O" => (⟨1,0,0⟩ : Code)

theorem zero : 0 = v Z := @KArith.zero ground
theorem one : 1 = v O := @KArith.one ground

theorem lit (n : ℕ) : (n : K) = v ⟨n,0,0⟩ := @Code.ofNat ground n

-- Proof helpers for rational endpoints.

def le (a b : Code) :=
  Nat.ble (a.p * b.b + b.n * a.b) (a.n * b.b + b.p * a.b) = true

def lt (a b : Code) :=
  Nat.ble (a.p * b.b + b.n * a.b + 1) (a.n * b.b + b.p * a.b) = true

def add (a b c : Code) :=
  Nat.beq ((a.p * b.b + b.p * a.b) * c.b + c.n * (a.b * b.b))
    ((a.n * b.b + b.n * a.b) * c.b + c.p * (a.b * b.b)) = true

def prod (a b : Code) : Code :=
  ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p, a.b * b.b - 1⟩

private theorem bpos (a : Code) : 0 < (a.b : K) :=
  Nat.cast_pos.mpr (Nat.succ_pos _)

theorem leV {a b : Code} (h : le a b) : v a ≤ v b := by
  have t := (Nat.cast_le (α := K)).mpr (Nat.le_of_ble_eq_true h)
  push_cast at t
  apply (div_le_div_iff₀ (bpos a) (bpos b)).mpr
  karith [t]

theorem ltV {a b : Code} (h : lt a b) : v a < v b := by
  have t := (Nat.cast_lt (α := K)).mpr (show _ < _ from Nat.le_of_ble_eq_true h)
  push_cast at t
  apply (div_lt_div_iff₀ (bpos a) (bpos b)).mpr
  karith [t]

theorem addV {a b c : Code} (h : add a b c) : v a + v b = v c :=
  @Code.add ground a b c h

theorem prodV (a b : Code) : v (prod a b) = v a * v b := by
  refine (@Code.mul ground a b _ ?_).symm
  have hd : (prod a b).b = a.b * b.b :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  rw [hd, Nat.add_comm]
  exact Nat.beq_refl _

theorem transK (x y z : K) : x ≤ y → y ≤ z → x ≤ z := le_trans
theorem eqL (x y : K) : x = y → x ≤ y := Eq.le
theorem eqU (x y : K) : x = y → y ≤ x := Eq.ge
theorem ltK (x y : K) : x < y → x ≤ y := le_of_lt

theorem finishLE (x y : K) (a b : Code) (h : x ≤ v a) (g : v b ≤ y)
    (e : le a b) : x ≤ y := h.trans ((leV e).trans g)
theorem finishLT (x y : K) (a b : Code) (h : x ≤ v a) (g : v b ≤ y)
    (e : lt a b) : x < y := h.trans_lt ((ltV e).trans_le g)
theorem finishEQ (x y : K) : x ≤ y → y ≤ x → x = y := le_antisymm
theorem finishNE (x y : K) : x < y → x ≠ y := ne_of_lt
theorem finishNE' (x y : K) : y < x → x ≠ y := ne_of_gt

section
variable (x y z : K) (a b c : Code)

theorem addComm : x + y = z → y + x = z := (add_comm y x).trans

theorem addL (e : x+y = z) (h : v a ≤ x) (g : v b ≤ y) (k : add a b c) :
    v c ≤ z := (addV k).symm.le.trans ((add_le_add h g).trans e.le)
theorem addU (e : x+y = z) (h : x ≤ v a) (g : y ≤ v b) (k : add a b c) :
    z ≤ v c := e.ge.trans ((add_le_add h g).trans (addV k).le)
theorem subL (e : x+y = z) (h : v a ≤ z) (g : y ≤ v b) (k : add c b a) :
    v c ≤ x := by karith [e, h, g, (addV k)]
theorem subU (e : x+y = z) (h : z ≤ v a) (g : v b ≤ y) (k : add c b a) :
    x ≤ v c := by karith [e, h, g, (addV k)]

theorem maxU (h : x ≤ v a) (g : y ≤ v b) (k : le a c) (l : le b c) :
    max x y ≤ v c := max_le (h.trans (leV k)) (g.trans (leV l))
theorem minL (h : v a ≤ x) (g : v b ≤ y) (k : le c a) (l : le c b) :
    v c ≤ min x y := le_min ((leV k).trans h) ((leV l).trans g)
end

section
variable {a b x y z : K}

private theorem atLower (h : a ≤ x) (g : x ≤ b) (k : z ≤ a * y) (l : z ≤ b * y) :
    z ≤ x * y :=
  (le_total 0 y).elim
    (fun p => k.trans (mul_le_mul_of_nonneg_right h p))
    (fun p => l.trans (mul_le_mul_of_nonpos_right g p))

private theorem atUpper (h : a ≤ x) (g : x ≤ b) (k : a * y ≤ z) (l : b * y ≤ z) :
    x * y ≤ z :=
  (le_total 0 y).elim
    (fun p => (mul_le_mul_of_nonneg_right g p).trans l)
    (fun p => (mul_le_mul_of_nonpos_right h p).trans k)
end

section
variable (x y : K) (a b c d r : Code)

theorem mulL
    (ax : v a ≤ x) (bx : x ≤ v b) (cy : v c ≤ y) (dy : y ≤ v d)
    (h : le r (prod a c)) (g : le r (prod a d))
    (k : le r (prod b c)) (m : le r (prod b d)) :
    v r ≤ x * y := by
  rw [mul_comm]
  apply atLower cy dy <;> rw [mul_comm] <;> apply atLower ax bx <;>
    rw [← prodV] <;> apply leV <;> assumption

theorem mulU
    (ax : v a ≤ x) (bx : x ≤ v b) (cy : v c ≤ y) (dy : y ≤ v d)
    (h : le (prod a c) r) (g : le (prod a d) r)
    (k : le (prod b c) r) (m : le (prod b d) r) :
    x * y ≤ v r := by
  rw [mul_comm]
  apply atUpper cy dy <;> rw [mul_comm] <;> apply atUpper ax bx <;>
    rw [← prodV] <;> apply leV <;> assumption

end

def sameSign (a b : Code) :=
  (Nat.ble (a.n + 1) a.p || Nat.ble (b.p + 1) b.n) = true

section

private theorem invPair {x : K} {a b : Code}
    (h : v a ≤ x) (g : x ≤ v b) (k : sameSign a b) :
    (v b)⁻¹ ≤ x⁻¹ ∧ x⁻¹ ≤ (v a)⁻¹ := by
  rcases Bool.or_eq_true_iff.mp k with l | r
  · have m : 0 < v a :=
      div_pos (sub_pos_of_lt (Nat.cast_lt.mpr (Nat.le_of_ble_eq_true l))) (bpos _)
    exact ⟨inv_anti₀ (m.trans_le h) g, inv_anti₀ m h⟩
  · have m : v b < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr (Nat.cast_lt.mpr (Nat.le_of_ble_eq_true r))) (bpos _)
    have n := g.trans_lt m
    exact ⟨(inv_le_inv_of_neg m n).mpr g, (inv_le_inv_of_neg n (h.trans_lt n)).mpr h⟩

private theorem invV {a r : Code} (h : le O (prod a r)) (g : le (prod a r) O) :
    (v a)⁻¹ = v r :=
  inv_eq_of_mul_eq_one_right ((prodV _ _).symm.trans
    (((leV g).antisymm (leV h)).trans one.symm))

variable (x : K) (a b r : Code)

theorem invL (h : v a ≤ x) (g : x ≤ v b) (k : sameSign a b)
    (l : le O (prod b r)) (m : le (prod b r) O) : v r ≤ x⁻¹ := by
  rw [← invV l m]
  exact (invPair h g k).1
theorem invU (h : v a ≤ x) (g : x ≤ v b) (k : sameSign a b)
    (l : le O (prod a r)) (m : le (prod a r) O) : x⁻¹ ≤ v r := by
  rw [← invV l m]
  exact (invPair h g k).2

theorem sqrtL (h : v a ≤ x) (k : le (prod r r) a) : v r ≤ x.sqrt := by
  apply (le_abs_self _).trans
  rw [← K.sqrt_sq_eq_abs]
  apply K.sqrt_mono
  rw [pow_two, ← prodV]
  exact (leV k).trans h

theorem sqrtU (h : x ≤ v a) (k : le a (prod r r)) (l : le Z r) :
    x.sqrt ≤ v r := by
  apply (K.sqrt_le_left (zero.le.trans (leV l))).mpr
  rw [pow_two, ← prodV]
  exact h.trans (leV k)
end

section
variable (x y : K)

-- aliases and initial constraints, also used to construct K expressions

theorem addAlias : x+y = x+y := rfl
theorem subAlias : x-y + y = x := sub_add_cancel x y
theorem negAlias : -x + x = 0 := neg_add_cancel x
theorem divAlias : x/y = x * y⁻¹ := div_eq_mul_inv x y
theorem absAlias : |x| = max x (-x) := rfl
theorem pow0 : x ^ 0 = 1 := pow_zero _
theorem pow1 : x ^ 1 = x := pow_one _
theorem twice (n : ℕ) : x ^ (n+n) = x^n * x^n := pow_add ..
theorem twice' : x ^ 2 = x*x := pow_two _
theorem odd (n : ℕ) : x ^ (n+1) = x^n * x := pow_succ ..

theorem maxX : x ≤ max x y := le_max_left ..
theorem maxY : y ≤ max x y := le_max_right ..
theorem minX : min x y ≤ x := min_le_left ..
theorem minY : min x y ≤ y := min_le_right ..
theorem abs0 : 0 ≤ |x| := abs_nonneg _
theorem mul0 : 0 ≤ x*x := mul_self_nonneg _
theorem sqrt0 : 0 ≤ x.sqrt := K.sqrt_nonneg _

theorem sinL : -1 ≤ x.sin := (abs_le.mp x.abs_sin_le_one).1
theorem sinU : x.sin ≤ 1 := (abs_le.mp x.abs_sin_le_one).2
theorem sinL' : -|x| ≤ x.sin := by
  simpa using (abs_le.mp (K.abs_sin_sub_sin_le x 0)).1
theorem sinU' : x.sin ≤ |x| := by
  simpa using (abs_le.mp (K.abs_sin_sub_sin_le x 0)).2
theorem cosL : -1 ≤ x.cos := (abs_le.mp x.abs_cos_le_one).1
theorem cosU : x.cos ≤ 1 := (abs_le.mp x.abs_cos_le_one).2
theorem cosL' : 1 - |x| ≤ x.cos := by
  rw [sub_le_comm]
  simpa using (abs_le.mp (K.abs_cos_sub_cos_le 0 x)).2

abbrev kZero : K := 0
abbrev kOne : K := 1
abbrev kNat (n : ℕ) : K := n
abbrev kSci : ℕ → Bool → ℕ → K := OfScientific.ofScientific
abbrev kAdd := x+y
abbrev kSub := x-y
abbrev kNeg := -x
abbrev kMul := x*y
abbrev kDiv := x/y
abbrev kInv := x⁻¹
abbrev kPow (n : ℕ) := x^n
abbrev kAbs := |x|
abbrev kMax := max x y
abbrev kMin := min x y
abbrev kLE := x ≤ y
abbrev kLT := x < y
abbrev kEQ := x = y
abbrev kNE := x ≠ y

end
end
end

/-!
## Engine

Generate a list of update procedures while parsing the hints and goal.
Each updates a node's rational bound based on neighboring nodes'
bounds (and the operation or hint linking them), emitting a proof
using the helpers above. We do a few passes through these procedures
in alternating directions.
No need for convergence; every improvement is certified.
-/

meta section
open Lean Meta Elab Tactic

abbrev App := Name → Array Expr → Expr
def rflBool : Expr :=
  mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (toExpr true)
def litCode (q : Rat) : Expr :=
  mkApp3 (mkConst ``Code.mk)
    (mkRawNatLit q.num.toNat) (mkRawNatLit (-q.num).toNat) (mkRawNatLit (q.den-1))

-- Node for a K expression; expressions built using kAdd etc.,
-- so instances etc. are canonical, except within atomic leaves.

structure Var where
  e : Expr
  i : Nat
deriving Inhabited
instance : Coe Var Expr := ⟨Var.e⟩

-- Bind the best rational lower and upper bounds known at each variable.

inductive Side where | lo | hi

-- pf : v code ≤ x (lower bound) or x ≤ v code (upper bound).
-- v code represents q.

structure Bound where
  q : Rat
  code : Expr
  pf : Expr
instance : Coe Bound Expr := ⟨Bound.code⟩

structure Table where
  data : Array (Option Bound)
  dirty : Bool := false

abbrev Engine := StateM Table

open Side

def idx (x : Var) (s : Side) : Nat := 2*x.i + (match s with | lo => 0 | hi => 1)

def Table.at? (t : Table) (s : Side) (x : Var) : Option Bound := t.data[idx x s]!

def getB (s : Side) (x : Var) : Engine (Option Bound) := do return (← get).at? s x

def offer (s : Side) (x : Var) (q : Rat) (pf : Expr → Expr) : Engine Unit := do
  if let some a ← getB s x then
    if (match s with | lo => q ≤ a.q | hi => q ≥ a.q : Bool) then return
  -- modest size cap (e.g. for iterated squaring)
  if q.num.natAbs.log2 > 4096 || q.den.log2 > 4096 then return
  let e := litCode q
  modify fun t => ⟨t.data.set! (idx x s) (some ⟨q,e,pf e⟩), true⟩

structure Build where
  keys : Std.HashMap Expr Var := {}
  memo : Std.HashMap Expr Var := {}
  atoms : Array Var := #[]
  rules : Array (Engine Unit) := #[]

abbrev M := StateT Build MetaM

def rule (r : Engine Unit) : M Unit :=
  modify fun s => { s with rules := s.rules.push r }

def node (e : Expr) (init : Var → M Unit) : M Var := do
  if let some x := (← get).keys[e]? then return x
  let x : Var := ⟨e, (← get).keys.size⟩
  modify fun s => { s with keys := s.keys.insert e x }
  init x
  return x

section
variable (K : App)

def exactB (e : Expr) (q : Rat) (pf : Expr) : M Var :=
  node e fun x => rule do
    offer lo x q fun c => K ``eqU #[e, K ``v #[c], pf]
    offer hi x q fun c => K ``eqL #[e, K ``v #[c], pf]

def numV (n : Nat) : M Var :=
  match n with
  | 0 => exactB K (K ``kZero #[]) 0 (K ``zero #[])
  | 1 => exactB K (K ``kOne #[]) 1 (K ``one #[])
  | _ => exactB K (K ``kNat #[mkRawNatLit n]) n (K ``lit #[mkRawNatLit n])

def sciV (n : Nat) (b : Bool) (e : Nat) : M Var :=
  let a := mkRawNatLit n
  let j := mkRawNatLit e
  let z := K ``kSci #[a,toExpr b,j]
  let g := K ``ground #[]
  if b then
    let q := (n : Rat) / 10^e
    exactB K z q (mkApp6 (mkConst ``Code.sciTrue) g a j
      (mkRawNatLit q.num.toNat) (mkRawNatLit (q.den-1)) rflBool)
  else exactB K z ((n : Rat) * 10^e) (mkApp3 (mkConst ``Code.sciFalse) g a j)

def relate (x y : Var) (pf : Expr) : M Unit := rule do
  if let some a ← getB lo x then
    offer lo y a.q fun _ => K ``transK #[K ``v #[a], x,y,a.pf,pf]
  if let some b ← getB hi y then
    offer hi x b.q fun _ => K ``transK #[x,y,K ``v #[b],pf,b.pf]

def equate (x y : Var) (pf : Expr) : M Unit := do
  relate K x y (K ``eqL #[x,y,pf])
  relate K y x (K ``eqU #[x,y,pf])

def sums (x y z : Var) (eqn : Expr) : M Unit := rule do
  let pair x y pf i j k s t f op : Engine Unit := do
    let some a ← getB s i | return
    let some b ← getB t j | return
    offer s k (op a.q b.q) fun c => K f #[x,y,z,a,b,c,pf,a.pf,b.pf,rflBool]
  pair x y eqn x y z lo lo ``addL (·+·)
  pair x y eqn x y z hi hi ``addU (·+·)
  pair x y eqn z y x lo hi ``subL (·-·)
  pair x y eqn z y x hi lo ``subU (·-·)
  let sym := K ``addComm #[x,y,z,eqn]
  pair y x sym z x y lo hi ``subL (·-·)
  pair y x sym z x y hi lo ``subU (·-·)

def addVar (x y : Var) : M Var :=
  node (K ``kAdd #[x,y]) fun z => sums K x y z (K ``addAlias #[x,y])
def subVar (x y : Var) : M Var :=
  node (K ``kSub #[x,y]) fun z => sums K z y x (K ``subAlias #[x,y])
def negVar (x : Var) : M Var :=
  node (K ``kNeg #[x]) fun z => do sums K z x (← numV K 0) (K ``negAlias #[x])

def mulVar (x y : Var) : M Var :=
  node (K ``kMul #[x,y]) fun z => do
    if x.i == y.i then relate K (← numV K 0) z (K ``mul0 #[x])
    rule do
      let some a ← getB lo x | return
      let some b ← getB hi x | return
      let some c ← getB lo y | return
      let some d ← getB hi y | return
      let u := a.q * c.q
      let v := a.q * d.q
      let w := b.q * c.q
      let h := b.q * d.q
      let pf f r := K f #[x,y,a,b,c,d,r,a.pf,b.pf,c.pf,d.pf,rflBool,rflBool,rflBool,rflBool]
      offer lo z (min (min u v) (min w h)) (pf ``mulL)
      offer hi z (max (max u v) (max w h)) (pf ``mulU)

def invVar (x : Var) : M Var :=
  node (K ``kInv #[x]) fun z => rule do
    let some a ← getB lo x | return
    let some b ← getB hi x | return
    unless a.q ≤ b.q && (a.q > 0 || b.q < 0) do return
    let pf f r := K f #[x,a,b,r,a.pf,b.pf,rflBool,rflBool,rflBool]
    offer lo z b.q⁻¹ (pf ``invL)
    offer hi z a.q⁻¹ (pf ``invU)

def divVar (x y : Var) : M Var :=
  node (K ``kDiv #[x,y]) fun z => do
    equate K z (← mulVar K x (← invVar K y)) (K ``divAlias #[x,y])

partial def powVar (x : Var) (n : Nat) : M Var :=
  node (K ``kPow #[x, mkRawNatLit n]) fun z => do
    match n with
    | 0 => equate K z (← numV K 1) (K ``pow0 #[x])
    | 1 => equate K z x (K ``pow1 #[x])
    | 2 => equate K z (← mulVar K x x) (K ``twice' #[x])
    | _ =>
      if n%2 == 0 then
        let y ← powVar x (n/2)
        equate K z (← mulVar K y y) (K ``twice #[x,mkRawNatLit (n/2)])
      else
        equate K z (← mulVar K (← powVar x (n-1)) x) (K ``odd #[x,mkRawNatLit (n-1)])

def maxVar (x y : Var) : M Var :=
  node (K ``kMax #[x,y]) fun z => do
    relate K x z (K ``maxX #[x,y])
    relate K y z (K ``maxY #[x,y])
    rule do
      let some a ← getB hi x | return
      let some b ← getB hi y | return
      offer hi z (max a.q b.q) fun c => K ``maxU #[x,y,a,b,c,a.pf,b.pf,rflBool,rflBool]
def minVar (x y : Var) : M Var :=
  node (K ``kMin #[x,y]) fun z => do
    relate K z x (K ``minX #[x,y])
    relate K z y (K ``minY #[x,y])
    rule do
      let some a ← getB lo x | return
      let some b ← getB lo y | return
      offer lo z (min a.q b.q) fun c => K ``minL #[x,y,a,b,c,a.pf,b.pf,rflBool,rflBool]

def absVar (x : Var) : M Var :=
  node (K ``kAbs #[x]) fun z => do
    relate K (← numV K 0) z (K ``abs0 #[x])
    equate K z (← maxVar K x (← negVar K x)) (K ``absAlias #[x])

def sinVar (x : Var) : M Var :=
  node (K ``ZoomCalc.K.sin #[x]) fun z => do
    let o ← numV K 1
    relate K (← negVar K o) z (K ``sinL #[x])
    relate K z o (K ``sinU #[x])
    let y ← absVar K x
    relate K (← negVar K y) z (K ``sinL' #[x])
    relate K z y (K ``sinU' #[x])
def cosVar (x : Var) : M Var :=
  node (K ``ZoomCalc.K.cos #[x]) fun z => do
    let o ← numV K 1
    relate K (← negVar K o) z (K ``cosL #[x])
    relate K z o (K ``cosU #[x])
    relate K (← subVar K o (← absVar K x)) z (K ``cosL' #[x])

-- 32 decimal places absolute.

def root (q : Rat) (up : Bool) : Rat :=
  let d := 10^32
  let p := q.num.toNat * d * d
  let n := (p / q.den).sqrt
  let n := if up && n*n*q.den ≠ p then n+1 else n
  (n : Rat) / d

def sqrtVar (x : Var) : M Var :=
  node (K ``ZoomCalc.K.sqrt #[x]) fun z => do
    relate K (← numV K 0) z (K ``sqrt0 #[x])
    rule do
      if let some a ← getB lo x then
        if a.q > 0 then
          offer lo z (root a.q false) fun c => K ``sqrtL #[x,a,c,a.pf,rflBool]
      if let some b ← getB hi x then
        offer hi z (root b.q true) fun c => K ``sqrtU #[x,b,c,b.pf,rflBool,rflBool]

end

def atom (k : App) (e : Expr) : M Var := do
  unless ← isDefEq (← inferType e) (k ``K #[]) do throwError "kbnd: expected K, got {e}"
  for x in (← get).atoms do
    if ← withImplicit (isDefEq x.e e) then return x
  node e fun x => modify fun s => { s with atoms := s.atoms.push x }

partial def parse (k : App) (e : Expr) : M Var := do
  let e := e.headBeta.consumeMData
  if let some x := (← get).memo[e]? then return x
  let x ← go e
  modify fun s => { s with memo := s.memo.insert e x }
  return x
where
  go (e : Expr) : M Var := do
    match_expr e with
    | HAdd.hAdd _ _ _ _ x y => addVar k (← parse k x) (← parse k y)
    | HSub.hSub _ _ _ _ x y => subVar k (← parse k x) (← parse k y)
    | HMul.hMul _ _ _ _ x y => mulVar k (← parse k x) (← parse k y)
    | HDiv.hDiv _ _ _ _ x y => divVar k (← parse k x) (← parse k y)
    | Neg.neg _ _ x => negVar k (← parse k x)
    | Inv.inv _ _ x => invVar k (← parse k x)
    | HPow.hPow _ nTy _ _ x y =>
      if ← isDefEq nTy (mkConst ``Nat) then
        if let some n := y.nat? then
          if n ≤ 128 then return ← powVar k (← parse k x) n
      atom k e
    | K.sqrt _ x => sqrtVar k (← parse k x)
    | K.cos _ x => cosVar k (← parse k x)
    | K.sin _ x => sinVar k (← parse k x)
    | Max.max _ _ x y => maxVar k (← parse k x) (← parse k y)
    | Min.min _ _ x y => minVar k (← parse k x) (← parse k y)
    | abs _ _ _ x => absVar k (← parse k x)
    | OfNat.ofNat _ n _ =>
      if let some i := n.rawNatLit? then numV k i else atom k e
    | OfScientific.ofScientific _ _ m b d =>
      if let (some i, some j) := (m.rawNatLit?, d.rawNatLit?) then
        if j ≤ 256 && (b.isConstOf ``Bool.true || b.isConstOf ``Bool.false) then
          return ← sciV k i (b.isConstOf ``Bool.true) j
      atom k e
    | _ => atom k e

inductive Cmp where | le | lt | eq | ne

inductive Form where
  | and (p q : Expr) (l r : Form)
  | rel (cmp : Cmp) (x y : Var)

partial def parseForm (k : App) (e : Expr) : M Form := do
  match_expr e.headBeta.consumeMData with
  | LE.le _ _ x y => rel .le x y
  | GE.ge _ _ x y => rel .le y x
  | LT.lt _ _ x y => rel .lt x y
  | GT.gt _ _ x y => rel .lt y x
  | Eq _ x y => rel .eq x y
  | Ne _ x y => rel .ne x y
  | _ =>
    let some (p,q) := (← whnf e).and? | throwError "kbnd: unknown proposition {e}"
    return .and p q (← parseForm k p) (← parseForm k q)
where
  rel cmp a b := do
    let x ← parse k a
    let y ← parse k b
    let nm := match cmp with
    | .le => ``kLE
    | .lt => ``kLT
    | .eq => ``kEQ
    | .ne => ``kNE
    let e' := k nm #[x,y]
    unless ← isDefEq e e' do throwError "kbnd: misparsed {e} as {e'}"
    return Form.rel cmp x y

def hint (k : App) : Form → Expr → M Unit
  | .and _ _ l r, h => do
    hint k l (.proj ``And 0 h)
    hint k r (.proj ``And 1 h)
  | .rel cmp x y, h =>
    match cmp with
    | .le => relate k x y h
    | .lt => relate k x y (k ``ltK #[x,y,h])
    | .eq => equate k x y h
    | .ne => throwError "kbnd: ne hints not supported"

def solve (k : App) (t : Table) : Form → Except MessageData Expr
  | .and p q l r => do
    return mkApp4 (mkConst ``And.intro) p q (← solve k t l) (← solve k t r)
  | .rel cmp x y =>
    match cmp with
    | .le => via x y false
    | .lt => via x y true
    | .eq => do return k ``finishEQ #[x,y,(← via x y false), (← via y x false)]
    | .ne => do
      if let .ok h := via x y true then return k ``finishNE #[x,y,h]
      return k ``finishNE' #[x,y, (← via y x true)]
where
  via (x y : Var) (strict : Bool) : Except MessageData Expr := do
    let some a := t.at? hi x | throw m!"no upper bound for {x.e}"
    let some b := t.at? lo y | throw m!"no lower bound for {y.e}"
    unless a.q < b.q || (!strict && a.q == b.q) do
      throw m!"bounds too weak: {x.e} ≤ {toString a.q}, {toString b.q} ≤ {y.e}"
    let nm := if strict then ``finishLT else ``finishLE
    return k nm #[x,y,a,b,a.pf,b.pf,rflBool]

def kbnd (p : Expr) (hints : Array (Expr × Expr)) : MetaM Expr := do
  let z ← synthInstance (mkConst ``Zoom)
  let k : App := fun n args => mkAppN (mkApp (mkConst n) z) args
  let job := do
    for (q,h) in hints do hint k (← parseForm k q) h
    parseForm k p
  let (target, s) ← job.run {}
  let mut t : Table := { data := Array.replicate (2 * s.keys.size) none }
  let backwards := s.rules.reverse
  for j in [:8] do
    t := { t with dirty := false }
    for f in (if j%2 == 0 then s.rules else backwards) do
      t := (f.run t).2
    if !t.dirty then break
    if let .ok pf := solve k t target then return pf
  match solve k t target with
  | .ok pf => return pf
  | .error err => throwError "kbnd: {err}"

/--
Closed rational interval estimates on K.

```lean
open ADS ZoomCalc
variable [Zoom] (x y : K)
example (h : |x-3| ≤ 0.001) :
    (x^2 - 2*x).sqrt / x ∈ Set.Icc 0.57 0.59 := by kbnd [h]
example : ((1.0e5 : K) ^ 4)⁻¹ = 1e-20 := by kbnd []
example : x.cos * y.sin ≤ 1 := by kbnd []
example (h : |x| ≤ 0.001) : |x.cos - 1| < 0.002 := by kbnd [h]
example (h : y ∈ Set.Icc (-3) (-2) ∧ x = y⁻¹) : x^7 ≠ 0 := by kbnd [h]
example (h : x ≤ 1) : min x y ≤ 2 := by kbnd [h]
```

* Goal and hints: ordinary inequalities or equalities in K; ands;
  membership in intervals like `Set.Icc`. Also ≠ goals. Explicit
  hints (proof terms); doesn't search context. Use one ambient Zoom
  instance. No metavariables.
* Forward interval estimates on arithmetic expressions:
  numerals, decimals, + − × /, inverse, small natural powers,
  min max abs, K.sqrt (approximate with absolute endpoint error
  1e−32), K.sin and K.cos (only bound by 1 and Lipschitz from 0).
  Other leaves as atoms. Use ordinary notation, consistent
  spellings, no aliases.
* Both bounds usually needed for each factor and divisor
  (with range avoiding 0 for divisors); for addition etc.
  can also use one-sided bounds. Can infer bounds backwards
  through addition, upper bounds on abs, etc.
* Limited heuristic; e.g. won't use strictness of hypotheses,
  cancel terms, split ranges, propagate through cycles to a fixed
  point, etc. Size limits; large expressions or numbers may hit them.
  For other inequalities consider `karith` or `kgrow` instead.
-/
scoped elab "kbnd" " [" hints:term,* "]" : tactic => withMainContext do
  let goal ← getMainGoal
  let p ← instantiateMVars (← goal.getType)
  if p.hasMVar then throwError "kbnd: goal has metavariables"
  let mut hs := #[]
  for h in hints.getElems do
    let pf ← instantiateMVars (← elabTerm h none)
    let q ← instantiateMVars (← inferType pf)
    if pf.hasMVar || q.hasMVar then throwError "kbnd: hint has metavariables"
    hs := hs.push (q, pf)
  goal.assign (← kbnd p hs)
  replaceMainGoal []

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KBnd
