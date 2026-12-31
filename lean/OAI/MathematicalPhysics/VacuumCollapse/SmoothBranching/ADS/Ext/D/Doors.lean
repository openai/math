module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Comparisons of lengths

Tactic `doors [ha,hb,...]`. For frequent tasks of entering nested
regions with explicit margins and halos. E.g. (all over K)

    Fuzzy x (2.5 * u)
    10^7 * u ≤ v
    0 < v
    ⊢ x < 0.1 * v

Goals/hints: conjunctions allowed; relations

* `Fuzzy`
* `≤`
* `<`
* gap (`¬Fuzzy` flipped)

on atoms or **positive literal multiples** thereof (e.g. `10^6 * u`,
`0.56e-8 * u`). Zero is also allowed. Goals/hints are parsed
syntactically; atom comparison as in tactics (instances transparency).
Open terms should be expressed consistently, with
the multiple on the left. This is essentially transitivity reasoning,
not linear arithmetic.

Searches for a path from x to y with best ratio of factors. Can also
weaken factors if there's available positivity, so supply strict
positivity of lengths when using margins. For small graphs; intended
for consistent hints, positive lengths and simple decimal factors
as above (integer factors ≥2, scientific notation and powers of ten,
exponents ≤100). See examples at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Doors

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open ZoomCalc
@[expose] public section
variable [Zoom]

inductive Strength where
  | haze | weak | lt | gap

open Strength

def Compare (r : Strength) (x y : K) : Prop :=
  match r with
  | haze => Fuzzy x y
  | weak => x ≤ y
  | lt => x < y
  | gap => ¬ Fuzzy y x

-- Composition

@[expose] meta def Strength.seq : Strength → Strength → Strength
  | gap, _ | _, gap => gap
  | haze, _ | _, haze => haze
  | lt, _ | _, lt => lt
  | _, _ => weak

theorem gap_lt {x y} (h : Compare gap x y) : x < y :=
  lt_of_not_ge (fun e => h (.of_le e))

theorem fuzzy {x y r} (h : Compare r x y) : Fuzzy x y := by
  cases r with
  | haze => exact h
  | weak => exact .of_le h
  | lt => exact .of_le (le_of_lt h)
  | gap => exact .of_le (gap_lt h).le

@[expose] meta def rank : Strength → Nat
  | haze => 0
  | weak => 1
  | lt => 2
  | gap => 3

theorem wrap {x y : K} {r s : Strength}
    (h : Compare r x y) (k : Nat.ble (rank s) (rank r) = true) :
    Compare s x y := by
  cases s with
  | haze => exact fuzzy h
  | weak =>
    cases r
    · contradiction
    · exact h
    · exact le_of_lt h
    · exact (gap_lt h).le
  | lt =>
    cases r
    · contradiction
    · contradiction
    · exact h
    · exact gap_lt h
  | gap =>
    cases r <;> first | exact h | contradiction

theorem join {x y z r s} (h : Compare r x y) (k : Compare s y z) :
    Compare (r.seq s) x z := by
  have a := fuzzy h
  have b := fuzzy k
  cases r <;> cases s
  all_goals first
    | exact a.trans b
    | exact fun e => h (b.trans e)
    | exact fun e => k (e.trans a)
    | skip
  · exact le_trans h k
  · exact lt_of_le_of_lt h k
  · exact lt_of_lt_of_le h k
  · exact lt_trans h k

private theorem mul_fuzzy (x y : K) {a} (ha : 0 < a) :
    Fuzzy (a*x) (a*y) ↔ Fuzzy x y := by
  refine ⟨fun h => ?_, fun h => h.mul_left ha.le⟩
  simpa only [inv_mul_cancel_left₀ ha.ne'] using h.mul_left (inv_pos.mpr ha).le

theorem scale {a} (ha : 0 < a) {r x y} :
    Compare r (a*x) (a*y) ↔ Compare r x y := by
  cases r
  · exact mul_fuzzy x y ha
  · exact mul_le_mul_iff_right₀ ha
  · exact mul_lt_mul_iff_right₀ ha
  · exact not_congr (mul_fuzzy y x ha)

section
omit [Zoom]

/-! ## Ratio bookkeeping -/

/-- Codes for positive rational factors. -/
structure Q where
  m : Nat
  n : Nat

@[expose] meta def Q.num (q : Q) := q.m.succ
@[expose] meta def Q.denom (q : Q) := q.n.succ

noncomputable def Q.val (q : Q) : ℝ := q.num / (q.denom : ℝ)

theorem Q.pos (q : Q) : 0 < q.val :=
  div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr (Nat.succ_pos _))

@[expose] meta def Q.one : Q := ⟨0,0⟩
@[simp] theorem Q.one_val : Q.one.val = 1 := by simp [val, num,denom,one]

@[expose] meta def Q.mul (q r : Q) : Q :=
  ⟨q.num * r.num - 1, q.denom * r.denom - 1⟩

@[expose] meta def Q.inv (q : Q) : Q := ⟨q.n,q.m⟩

@[simp] theorem Q.val_mul (q r : Q) : (q.mul r).val = q.val * r.val := by
  have pos_mul (s t : ℕ) := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos s) (Nat.succ_pos t))
  have n : (q.mul r).num = q.num * r.num := pos_mul ..
  have d : (q.mul r).denom = q.denom * r.denom := pos_mul ..
  unfold val
  rw [n,d,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

@[simp] theorem Q.val_inv (q : Q) : q.inv.val = q.val⁻¹ :=
  (inv_div ..).symm

@[expose] meta def same (q r : Q) := Nat.beq (q.num * r.denom) (r.num * q.denom)
@[expose] meta def less (q r : Q) := Nat.ble (q.num * r.denom).succ (r.num * q.denom)

private theorem den (q : Q) : 0 < (q.denom : ℝ) :=
  Nat.cast_pos.mpr (Nat.succ_pos _)

private theorem same_ok (q r : Q) (h : same q r = true) : q.val = r.val := by
  apply (div_eq_div_iff (den q).ne' (den r).ne').mpr
  rw [← Nat.cast_mul, ← Nat.cast_mul, (Nat.eq_of_beq_eq_true h)]

private theorem less_ok (q r : Q) (h : less q r = true) : q.val < r.val := by
  apply (div_lt_div_iff₀ (den q) (den r)).mpr
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_lt.mpr (Nat.le_of_ble_eq_true h)

end

/-! A node is an atom; an edge x→y with ratio q compares x with qy. -/

def Edge (x y : K) (r : Strength) (q : Q) :=
  Compare r x (K.real q.val * y)

private theorem pos (q : Q) : 0 < K.real q.val :=
  (map_zero K.real).symm.trans_lt (K.real_strictMono q.pos)

theorem idEdge (x : K) : Edge x x weak .one := by
  simp [Edge, Compare]

theorem path {x y z r s q p}
    (h : Edge x y r q) (k : Edge y z s p) :
    Edge x z (r.seq s) (q.mul p) := by
  unfold Edge
  rw [Q.val_mul, map_mul, mul_assoc]
  exact join h ((scale (pos q)).mpr k)

theorem edgeWeaken {x y r s q p}
    (h : Edge x y r q) (w : Nat.ble (rank s) (rank r) = true)
    (e : same q p = true) : Edge x y s p := by
  unfold Edge
  rw [← same_ok _ _ e]
  exact wrap h w

theorem edgeGap {x y r q p}
    (h : Edge x y r q) (e : less q p = true) (u : 0 < y) : Edge x y gap p :=
  fun v =>
    lt_irrefl _ ((v.trans (fuzzy h)).lt_coeff u (less_ok _ _ e))

theorem edgePos {x y r q}
    (h : Edge x y r q) (a : 0 < x) : 0 < y :=
  pos_of_mul_pos_right ((fuzzy h).pos a) (pos q).le

theorem edgeRoot {y r q}
    (h : Edge 0 y r q) (s : Nat.ble 2 (rank r) = true) : 0 < y :=
  pos_of_mul_pos_right (wrap (s := lt) h s) (pos q).le

theorem edgeRootGap (y : K) (p : Q) (h : 0 < y) : Edge 0 y gap p :=
  fun v => (lt_irrefl (0 : K)) (v.pos (mul_pos (pos p) h))

/-! ## Making and using edges -/

def Rep (a x : K) (q : Q) : Prop := a = K.real q.val * x

theorem single (x : K) : Rep x x .one := by simp [Rep]

def Coins (b : K) (q : Q) : Prop := b = K.real q.val

theorem multiple {c x : K} {q} (h : Coins c q) : Rep (c*x) x q :=
  congrArg (· * x) h

private theorem align {a b x y r p q} (e : Rep a x p) (f : Rep b y q) :
    Compare r a b ↔ Edge x y r (p.inv.mul q) := by
  unfold Edge
  refine Iff.trans ?_ (scale (pos p))
  unfold Rep at e f
  rw [e,f,Q.val_mul,Q.val_inv,map_mul,map_inv₀,mul_assoc (K.real p.val)⁻¹,
    mul_inv_cancel_left₀ (pos p).ne']

theorem enter {a b x y r p q} (e : Rep a x p) (f : Rep b y q)
    (h : Compare r a b) : Edge x y r (p.inv.mul q) :=
  (align e f).mp h

theorem leave {a b x y r p q} (e : Rep a x p) (f : Rep b y q)
    (h : Edge x y r (p.inv.mul q)) : Compare r a b :=
  (align e f).mpr h

/-! ## Numerals -/

theorem decimal {n e : Nat} {q : Q}
    (h : q.num = n) (d : q.denom = 10^e) :
    Coins (OfScientific.ofScientific n true e) q := by
  rw [Coins, Q.val, h, d, map_div₀, map_natCast, map_natCast,
    NNRatCast.ofScientific_eq_ite]
  simp

theorem whole {n e : Nat} {q : Q}
    (h : q.num = n * 10^e) (d : q.denom = 1) :
    Coins (OfScientific.ofScientific n false e) q := by
  rw [Coins, Q.val, h, d, map_div₀, map_natCast, map_natCast,
    NNRatCast.ofScientific_eq_ite]
  norm_num

theorem tens {e : Nat} {q : Q}
    (h : q.num = 10^e) (d : q.denom = 1) :
    Coins (10^e) q := by
  rw [Coins, Q.val, h, d, map_div₀, map_natCast, map_natCast]
  norm_num

theorem numeral {m : Nat} {q : Q}
    (h : q.num = m+2) (d : q.denom = 1) :
    Coins (OfNat.ofNat (m+2)) q := by
  rw [Coins, Q.val, h, d, Nat.cast_one, div_one, map_natCast]
  rfl

noncomputable abbrev origin : K := 0

end

meta section
open Lean Meta
open Strength

structure Node where
  i : Nat
  x : Expr
  zero : Bool

structure Arc where
  x : Node
  y : Node
  r : Strength
  q : Q
  proof : Expr

def nat := mkRawNatLit

def Strength.toExpr (r : Strength) :=
  mkConst (match r with
    | haze => ``haze
    | weak => ``weak
    | lt => ``lt
    | gap => ``gap)

def Q.toExpr (q : Q) :=
  mkApp2 (mkConst ``Q.mk) (nat q.m) (nat q.n)

def Q.from (n d : Nat) : Q := ⟨n-1,d-1⟩

def eqNum (n : Nat) :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (nat n)

def yes :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

def call (z : Expr) (n : Name) (args : Array Expr) :=
  mkAppN (mkApp (mkConst n) z) args

/-! Parsing -/

structure Table where
  z : Expr
  red : TransparencyMode
  nodes : Array Node := #[]
  edges : Array Arc := #[]

abbrev M := StateT Table MetaM

def expect (x y : Expr) : MetaM Unit :=
  unless ← isDefEq x y do
    throwError "doors: unexpected {x}"

def inK (z e : Expr) : MetaM Unit := do
  expect (← inferType e) (mkApp (mkConst ``K) z)

def node (x : Expr) : M Node := do
  let g ← get
  if let some a := g.nodes.find? (·.x == x) then return a
  for a in g.nodes do
    if ← withTransparency g.red (isDefEq a.x x) then return a
  let a := { i := g.nodes.size, x, zero := g.nodes.isEmpty }
  set {g with nodes := g.nodes.push a}
  return a

structure Point where
  a : Expr
  x : Node
  p : Q
  rep : Expr

def coins (z c : Expr) : Option (Q × Expr) := do
  let (n, a, m, d) ← which
  let q := Q.from m d
  return (q, call z n (a ++ #[q.toExpr, eqNum m, eqNum d]))
where
  nat? (e : Expr) : Option Nat :=
    let e := e.consumeMData
    if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit?
    else e.rawNatLit?
  which : Option (Name × Array Expr × Nat × Nat) := do
    match_expr (meta := false) c.consumeMData with
    | OfNat.ofNat _ i _ =>
      let m ← i.rawNatLit?
      guard (2 ≤ m)
      return (``numeral, #[nat (m-2)], m, 1)
    | OfScientific.ofScientific _ _ n b e =>
      let m ← n.rawNatLit?
      let k ← e.rawNatLit?
      guard (m > 0 && k ≤ 100)
      if b.isConstOf ``Bool.true then
        return (``decimal, #[nat m, nat k], m, 10^k)
      if b.isConstOf ``Bool.false then
        return (``whole, #[nat m, nat k], m*10^k, 1)
      none
    | HPow.hPow _ _ _ _ v e =>
      guard <| nat? v == some 10
      let k ← nat? e
      guard (k ≤ 100)
      return (``tens, #[nat k], 10^k, 1)
    | _ => none

def point (a : Expr) : M Point := do
  let z := (← get).z
  inK z a
  let u := a.consumeMData
  if u.isAppOfArity ``HMul.hMul 6 then
    let c := u.getArg! 4
    if let some (q,e) := coins z c then
      let v := u.appArg!
      inK z c; inK z v
      expect (← inferType e) (call z ``Coins #[c,q.toExpr])
      let r := call z ``multiple #[c,v,q.toExpr,e]
      expect (← inferType r) (call z ``Rep #[a,v,q.toExpr])
      return ⟨a, ← node v, q, r⟩
  return ⟨a, ← node a, .one, call z ``single #[a]⟩

structure Claim where
  l : Point
  u : Point
  r : Strength

def claim (type : Expr) : M Claim := do
  let some (a,b,r) := read? | throwError "doors: expected comparison"
  let c := {l := ← point a, u := ← point b, r}
  expect type (call (← get).z ``Compare #[r.toExpr,a,b])
  return c
where
  read? : Option (Expr × Expr × Strength) := do
    match_expr (meta := false) type.consumeMData with
    | LE.le _ _ x y => some (x,y,.weak)
    | LT.lt _ _ x y => some (x,y,.lt)
    | GE.ge _ _ x y => some (y,x,.weak)
    | GT.gt _ _ x y => some (y,x,.lt)
    | Fuzzy _ x y => some (x,y,.haze)
    | Not h =>
      match_expr (meta := false) h.consumeMData with
      | Fuzzy _ x y => some (y,x,.gap)
      | _ => none
    | _ => none

def Claim.call (c : Claim) (z : Expr) (n : Name) (h : Expr) :=
  Doors.call z n #[c.l.a,c.u.a,c.l.x.x,c.u.x.x,c.r.toExpr,c.l.p.toExpr,c.u.p.toExpr,
    c.l.rep,c.u.rep,h]

def Claim.arc (c : Claim) (proof : Expr) : Arc :=
  ⟨c.l.x,c.u.x,c.r,c.l.p.inv.mul c.u.p,proof⟩

def shape (t : Expr) : MetaM Expr :=
  whnfHeadPred t (fun e => return !(e.isAppOf ``And || e.isAppOf ``LT.lt ||
    e.isAppOf ``LE.le || e.isAppOf ``GE.ge || e.isAppOf ``GT.gt ||
    e.isAppOf ``Fuzzy || e.isAppOf ``Not))

partial def hint (proof type : Expr) : M Unit := do
  let t ← shape type
  if t.isAppOfArity ``And 2 then
    hint (.proj ``And 0 proof) (t.getArg! 0)
    hint (.proj ``And 1 proof) t.appArg!
  else
    let c ← claim t
    modify fun g => {g with edges := g.edges.push (c.arc (c.call g.z ``enter proof))}

/-! Search -/

-- Strict positivity propagated from hints of the form 0 < x.

def positive (g : Table) : Array (Option Expr) := Id.run do
  let mut found := Array.replicate g.nodes.size none
  for _ in [:g.nodes.size] do
    let mut change := false
    for a in g.edges do
      if found[a.y.i]!.isSome then continue
      let p ←
        if a.x.zero && 2 ≤ rank a.r then
          pure (call g.z ``edgeRoot #[a.y.x,a.r.toExpr,a.q.toExpr,a.proof,yes])
        else do
          let some h := found[a.x.i]! | continue
          pure (call g.z ``edgePos #[a.x.x,a.y.x,a.r.toExpr,a.q.toExpr,a.proof,h])
      found := found.set! a.y.i (some p)
      change := true
    if !change then break
  return found

-- Min-weights from one source. For each length keep the minimum ratio
-- (as appropriate on positive values), breaking ties by strength.

def paths (g : Table) (src : Node) : Array (Option Arc) := Id.run do
  let mut found := (Array.replicate g.nodes.size none).set! src.i
    (some (⟨src,src,.weak,.one,call g.z ``idEdge #[src.x]⟩ : Arc))
  for round in [:g.nodes.size] do
    let mut change := false
    let prev := found
    for b in g.edges do
      let some a := prev[b.x.i]! | continue
      let d := a.q.mul b.q
      let r := a.r.seq b.r
      if let some old := found[b.y.i]! then
        if less old.q d || (same d old.q && rank r ≤ rank old.r) then continue
      let e := if round == 0 then b
        else ⟨src, b.y, r, d, call g.z ``path #[src.x,a.y.x,b.y.x,a.r.toExpr,b.r.toExpr,
          a.q.toExpr,b.q.toExpr,a.proof,b.proof]⟩
      found := found.set! b.y.i (some e)
      change := true
    if !change then break
  return found

def search (g : Table) (t : Arc) : Option Expr := do
  let x := t.x.x
  let y := t.y.x
  if t.x.zero then
    if let some p := (positive g)[t.y.i]! then
      return weaker gap t.q (call g.z ``edgeRootGap #[y,t.q.toExpr,p])
  let a ← (paths g t.x)[t.y.i]!
  if same a.q t.q && rank t.r ≤ rank a.r then
    return weaker a.r a.q a.proof
  guard (less a.q t.q)
  let p ← (positive g)[t.y.i]!
  return weaker gap t.q (call g.z ``edgeGap
    #[x,y,a.r.toExpr,a.q.toExpr,t.q.toExpr,a.proof,yes,p])
where
  weaker (r : Strength) (q : Q) (e : Expr) : Expr :=
    if rank r == rank t.r && q.m == t.q.m && q.n == t.q.n then e
    else call g.z ``edgeWeaken #[t.x.x,t.y.x,r.toExpr,t.r.toExpr,q.toExpr,t.q.toExpr,e,yes,yes]

partial def solve (target : Expr) : M Expr := do
  if target.hasMVar then throwError "doors: goal has metavariables"
  let e ← shape target
  if e.isAppOfArity ``And 2 then
    let a := e.getArg! 0
    let b := e.appArg!
    return mkApp4 (mkConst ``And.intro) a b (← solve a) (← solve b)
  let c ← claim e
  let g ← get
  let some h := search g (c.arc target)
    | throwError "doors: no path for {target}"
  return c.call g.z ``leave h

open Elab Tactic

def run (hs : Array Term) (red : TransparencyMode) : TacticM Unit :=
  closeMainGoalUsing `doors fun goal _ => do
    let hs ← hs.mapM fun h => elabTerm h none >>= instantiateMVars
    let z ← synthInstance (mkConst ``Zoom)
    let act : M Expr := do
      let _ ← node (mkApp (mkConst ``origin) z)
      for h in hs do
        let t ← inferType h >>= instantiateMVars
        if h.hasMVar || t.hasMVar then throwError "doors: hint has metavariables"
        hint h t
      solve (← instantiateMVars goal)
    act.run' {z,red}

end

public meta section

/-- Comparison tactic over K (hints in brackets), including explicit
margins and halos; see file header for usage and limitations. -/
scoped elab &"doors" " [" hs:term,* "]" : tactic =>
  run hs.getElems .implicit

/-- Slower version allowing definitionally equal atoms. As the program
does linear search, this is recommended only for small sets of atoms
with cheap definitional inequality tests. Keep the literal multipliers
on the surface as with `doors`. -/
scoped elab &"doors!" " [" hs:term,* "]" : tactic =>
  run hs.getElems .default

end

variable [Zoom] {x y u v : K}

example (a : Fuzzy x (2.5 * u)) (b : 10^7 * u ≤ v) (c : 0 < v) :
    x < 0.1 * v := by
  doors [a, b, c]

example (a : 0 < x) (b : Fuzzy x y) : 0 < y ∧ 3 * x ≤ 3.001 * y := by
  doors [a,b]

example (a : x < y) (b : ¬ Fuzzy (3*u) y) (c : Fuzzy u (0.1*v)) :
    ¬ Fuzzy (0.3*v) x := by
  doors [a,b,c]

example (a : x ∈ ({x : K | Fuzzy u x} ∩ {x | x ≤ 3*u})) :
    Fuzzy u x ∧ x ≤ 3 * u := by
  doors [a]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Doors
