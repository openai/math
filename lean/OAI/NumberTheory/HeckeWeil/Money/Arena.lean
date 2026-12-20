module
public import OAI.NumberTheory.HeckeWeil.Money.Search
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shared term graph with light normalization

Nodes denote reals. Smart constructors fold constants, sort short products,
normalize inverses and powers, and produce explicit equality proofs.

Not aiming for canonical forms. The goal is sharing and simplifying the work
of theory reasoning, while taking advantage of the structure of input
expressions (e.g. retaining a product of sums as such).
-/

@[expose] public section
namespace OAI.NumberTheory.HeckeWeil.Money

namespace NormLemma

noncomputable section

/-- Positive rational encoded by a pair (numerator − 1, denominator − 1).
The value `1` will occur frequently enough to merit definitional equality. -/
def qp (a b : ℕ) : ℝ :=
  match a, b with
  | 0, 0 => 1
  | _, _ => (a.succ : ℝ) / b.succ

theorem qp_def (a b : ℕ) : qp a b = (a.succ : ℝ) / b.succ := by
  unfold qp
  split
  · simp
  · rfl

theorem qp_pos (a b : ℕ) : 0 < qp a b := by rw [qp_def]; positivity

theorem qp_nat (a : ℕ) : (a.succ : ℝ) = qp a 0 := by rw [qp_def]; simp

theorem qp_add (a b c d p q : ℕ)
    (ok : (((a.succ.mul d.succ).add (c.succ.mul b.succ)).mul q.succ).beq
      ((b.succ.mul d.succ).mul p.succ) = true) :
    qp a b + qp c d = qp p q := by
  have h : (((a.succ : ℝ) * d.succ + (c.succ : ℝ) * b.succ) * q.succ) =
      (b.succ : ℝ) * d.succ * p.succ := by
    exact_mod_cast Nat.eq_of_beq_eq_true ok
  rw [qp_def, qp_def, qp_def, div_add_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination h

theorem qp_mul (a b c d p q : ℕ)
    (ok : ((a.succ.mul c.succ).mul q.succ).beq ((b.succ.mul d.succ).mul p.succ) = true) :
    qp a b * qp c d = qp p q := by
  rw [qp_def, qp_def, qp_def, div_mul_div_comm,
    div_eq_div_iff (by positivity) (by positivity), mul_comm (p.succ : ℝ)]
  exact_mod_cast Nat.eq_of_beq_eq_true ok

theorem qp_inv (a b : ℕ) : (qp a b)⁻¹ = qp b a := by rw [qp_def, qp_def, inv_div]

/-- Compute small-to-medium powers in chunks (avoid Meta exponent limit). -/
def cPowStep (a n h : ℕ) : ℕ := (h.pow 256).mul (a.pow (n.mod 256))

def cPow (a n : ℕ) : ℕ := cPowStep a n
  (cPowStep a (n.div 256) (a.pow ((n.div 256).div 256)))

theorem cPowStep_eq (a n : ℕ) : cPowStep a n (a ^ (n.div 256)) = a ^ n := by
  change (a ^ (n / 256)) ^ 256 * a ^ (n % 256) = _
  rw [← pow_mul, ← pow_add, Nat.mul_comm, Nat.div_add_mod]

theorem cPow_eq (a n : ℕ) : cPow a n = a ^ n := by
  change cPowStep a n (cPowStep a (n.div 256) (a ^ ((n.div 256).div 256))) = _
  rw [cPowStep_eq, cPowStep_eq]

theorem qp_pow (a b n p q : ℕ)
    (ok : ((cPow a.succ n).beq p.succ && (cPow b.succ n).beq q.succ) = true) :
    qp a b ^ n = qp p q := by
  rw [cPow_eq, cPow_eq] at ok
  have h := Bool.and_eq_true_iff.mp ok
  have ha : a.succ ^ n = p.succ := Nat.eq_of_beq_eq_true h.1
  have hb : b.succ ^ n = q.succ := Nat.eq_of_beq_eq_true h.2
  rw [qp_def, qp_def, div_pow, ← Nat.cast_pow, ← Nat.cast_pow, ha, hb]

theorem rr (x : ℝ) : x = x := rfl
theorem tr (x y z : ℝ) : x = y → y = z → x = z := Eq.trans
theorem co (f : ℝ → ℝ) (x y : ℝ) : x = y → f x = f y := congrArg f
theorem co₂ (f : ℝ → ℝ → ℝ) (x y a b : ℝ) : x = y → a = b → f x a = f y b :=
  congrArg₂ f

theorem ne0 : -(0 : ℝ) = 0 := neg_zero
theorem nene (x : ℝ) : - -x = x := neg_neg x
theorem pl0 (x : ℝ) : x + 0 = x := add_zero x
theorem pl0' (x : ℝ) : 0 + x = x := zero_add x
theorem plcomm (x y : ℝ) : x + y = y + x := add_comm x y
theorem plboth (x y z : ℝ) : x + y = z → -x + -y = -z := by rintro rfl; ring
theorem plsub (x y z : ℝ) : z + y = x → x + -y = z := by rintro rfl; ring
theorem plsub' (x y z : ℝ) : x + z = y → x + -y = -z := by rintro rfl; ring
theorem plcancel (x : ℝ) : x + -x = 0 := add_neg_cancel _

theorem ti0 (x : ℝ) : x * 0 = 0 := mul_zero x
theorem ti0' (x : ℝ) : 0 * x = 0 := zero_mul x
theorem ti1 (x : ℝ) : x * 1 = x := mul_one x
theorem ti1' (x : ℝ) : 1 * x = x := one_mul x
theorem ticomm (x y : ℝ) : x * y = y * x := mul_comm x y
theorem tineg (x y : ℝ) : -x * y = -(x * y) := neg_mul _ _
theorem tineg' (x y : ℝ) : x * (-y) = -(x * y) := mul_neg _ _
theorem tiass (x y z : ℝ) : x * y * z = x * (y * z) := mul_assoc _ _ _
theorem tiass' (x y z : ℝ) : x * (y * z) = x * y * z := (mul_assoc _ _ _).symm

theorem iv0 : (0 : ℝ)⁻¹ = 0 := inv_zero
theorem iviv (x : ℝ) : x⁻¹⁻¹ = x := inv_inv _
theorem ivneg (x : ℝ) : (-x)⁻¹ = -x⁻¹ := inv_neg

theorem rpnat (x : ℝ) (n : ℕ) : x ^ qp n 0 = x ^ n.succ := by
  rw [← qp_nat, Real.rpow_natCast]

theorem rpnat' (x : ℝ) (n : ℕ) : x ^ (-qp n 0) = (x ^ n.succ)⁻¹ := by
  rw [← qp_nat, Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, inv_pow]

theorem poone (n : ℕ) : (1 : ℝ) ^ n = 1 := one_pow _
theorem po1 (x : ℝ) : x ^ (1 : ℕ) = x := pow_one _
theorem po0 (n : ℕ) : (0 : ℝ) ^ n.succ = 0 := zero_pow (Nat.succ_ne_zero n)
theorem ponegeven (x : ℝ) (k : ℕ) : (-x) ^ (k.add k) = x ^ (k.add k) :=
  (show Even (k.add k) from ⟨k, rfl⟩).neg_pow _
theorem ponegodd (x : ℝ) (k : ℕ) : (-x) ^ ((k.add k).succ) = -(x ^ ((k.add k).succ)) := by
  rw [pow_succ, pow_succ, ponegeven, mul_neg]

end
end NormLemma

meta section
open Lean Qq NormLemma

def mulE : Expr := q(HMul.hMul : ℝ → ℝ → ℝ)
def invE : Expr := q(Inv.inv : ℝ → ℝ)
def powE : Expr := q(HPow.hPow : ℝ → ℕ → ℝ)
def rpowE : Expr := q(HPow.hPow : ℝ → ℝ → ℝ)
def absE : Expr := q(abs : ℝ → ℝ)
def logE : Expr := .const ``Real.log []
def expE : Expr := .const ``Real.exp []
def sqrtE : Expr := .const ``Real.sqrt []
def maxE : Expr := q(max : ℝ → ℝ → ℝ)
def floorE : Expr := q(fun x : ℝ => (⌊x⌋ : ℝ))

def qpArgs (q : Rat) : Array Expr :=
  #[mkRawNatLit (q.num.natAbs - 1), mkRawNatLit (q.den - 1)]

/-- Expression for a positive rational. -/
def qpE (q : Rat) : Expr :=
  if q == 1 then oneE else mkAppN (mkConst ``qp) (qpArgs q)

/-- Term DAG node key. Children are IDs (indices in `Arena`). -/
inductive Op where
| atom (e : Expr)
| zero
| const (q : Rat) -- positive
| neg (x : Nat)
| add (x y : Nat)
| mul (x y : Nat)
| inv (x : Nat)
| pow (x n : Nat) -- n literal >= 2
| rpow (x y : Nat)
| exp (x : Nat)
| log (x : Nat)
| sqrt (x : Nat)
| abs (x : Nat)
| max (x y : Nat)
| floor (x : Nat)
  deriving Inhabited, BEq, Hashable

def Op.args : Op → List Nat
| .atom _ | .zero | .const _ => []
| .neg x | .inv x | .pow x _ | .exp x | .log x | .sqrt x
| .abs x | .floor x => [x]
| .add x y | .mul x y | .rpow x y | .max x y => [x, y]

def Op.expr (v : Nat → Expr) : Op → Expr
| .atom e => e
| .zero => zeroE
| .const q => qpE q
| .neg x => mkApp negE (v x)
| .add x y => mkApp2 plusE (v x) (v y)
| .mul x y => mkApp2 mulE (v x) (v y)
| .inv x => mkApp invE (v x)
| .pow x n => mkApp2 powE (v x) (mkRawNatLit n)
| .rpow x y => mkApp2 rpowE (v x) (v y)
| .exp x => mkApp expE (v x)
| .log x => mkApp logE (v x)
| .sqrt x => mkApp sqrtE (v x)
| .abs x => mkApp absE (v x)
| .max x y => mkApp2 maxE (v x) (v y)
| .floor x => mkApp floorE (v x)

structure Term where
  id : Nat
  e : Expr
  op : Op
  /-- Number of multiplicative leaves (for cutoff). -/
  factors : Nat := 1
  deriving Inhabited

def Term.posQ? (t : Term) : Option Rat :=
  if let .const q := t.op then some q else none

/-- Hash-consed DAG. IDs `0`, `1` for zero, one. -/
structure Arena where
  terms : Array Term := #[]
  index : Std.HashMap Op Nat := {}
  deriving Inhabited

abbrev Build := StateM Arena

@[inline] def Arena.term (a : Arena) (i : Nat) := a.terms[i]!
@[inline] def Arena.op (a : Arena) (i : Nat) := (a.term i).op
@[inline] def Arena.v (a : Arena) (i : Nat) := (a.term i).e

namespace Build

@[inline] def term (i : Nat) : Build Term := return (← get).term i

def mk (op : Op) : Build Term := modifyGet fun a =>
  if let some i := a.index[op]? then (a.term i, a)
  else
    let factors := if let .mul x y := op then (a.term x).factors + (a.term y).factors else 1
    let t : Term := ⟨a.terms.size, op.expr a.v, op, factors⟩
    (t, { terms := a.terms.push t, index := a.index.insert op t.id })

end Build

def Arena.init : Arena :=
  let b : Build Unit := do
    let _ ← Build.mk .zero
    let _ ← Build.mk (.const 1)
  (b.run {}).2

def Arena.rat? (a : Arena) (i : Nat) : Option Rat :=
  match a.op i with
  | .zero => some 0
  | .const q => some q
  | .neg x => (a.term x).posQ? |>.map Neg.neg
  | _ => none

/-- Reduction of a real expression to an interned term.
`none` proof means definitional equality. -/
structure Reduction where
  term : Term
  lhs : Expr
  proof? : Option Expr
  deriving Inhabited

def Reduction.refl (t : Term) : Reduction := ⟨t, t.e, none⟩

instance : Coe Term Reduction := ⟨Reduction.refl⟩

def Reduction.e (r : Reduction) := r.term.e
def Reduction.id (r : Reduction) := r.term.id

def Reduction.proof (r : Reduction) := r.proof?.getD (mkApp (mkConst ``rr) r.e)

/-- Pre-compose equality. -/
def Reduction.via (r : Reduction) (lhs h : Expr) : Reduction :=
  let pr :=
    if let some p := r.proof? then
      mkApp5 (mkConst ``tr) lhs r.lhs r.e h p
    else h
  ⟨r.term, lhs, some pr⟩

def Reduction.cg (r : Reduction) (f : Expr) (x : Reduction) : Reduction :=
  if let some p := x.proof? then
    r.via (mkApp f x.lhs) (mkApp4 (mkConst ``co) f x.lhs x.e p)
  else r

def Reduction.cg2 (r : Reduction) (f : Expr) (x y : Reduction) : Reduction :=
  if x.proof?.isNone && y.proof?.isNone then r
  else
    r.via (mkApp2 f x.lhs y.lhs)
      (mkApp7 (mkConst ``co₂) f x.lhs x.e y.lhs y.e x.proof y.proof)

/-- Soft size heuristic for constant folding; e.g. very large powers remain symbolic. -/
def bitLimit : Nat := 12000

def manageable (q : Rat) : Bool := q.num.natAbs.log2 < bitLimit && q.den.log2 < bitLimit

namespace Build

def rat (q : Rat) : Build Term := do
  if q == 0 then term 0
  else if q < 0 then mk (.neg (← mk (.const (-q))).id)
  else mk (.const q)

def neg (x : Reduction) : Build Reduction := do
  let lhs := mkApp negE x.e
  let r : Reduction ← match x.term.op with
    | .neg i =>
      let t ← term i
      pure ⟨t, lhs, mkApp (mkConst ``nene) t.e⟩
    | .zero => pure ⟨x.term, lhs, mkConst ``ne0⟩
    | _ => pure (.refl (← mk (.neg x.id)))
  return r.cg negE x

/-- Add two positive rationals. -/
def addPP (p q : Rat) : Expr :=
  mkAppN (mkConst ``qp_add) (qpArgs p ++ qpArgs q ++ qpArgs (p + q) ++ #[rflTrue])

/-- Add positive p and negative -q. -/
def addPN (p q : Rat) : Expr :=
  if p == q then mkApp (mkConst ``plcancel) (qpE p)
  else if q < p then
    mkApp4 (mkConst ``plsub) (qpE p) (qpE q) (qpE (p - q)) (addPP (p - q) q)
  else
    mkApp4 (mkConst ``plsub') (qpE p) (qpE q) (qpE (q - p)) (addPP p (q - p))

def addCore (x y : Term) : Build Reduction := do
  let lhs := mkApp2 plusE x.e y.e
  if x.id == 0 then return ⟨y, lhs, mkApp (mkConst ``pl0') y.e⟩
  if y.id == 0 then return ⟨x, lhs, mkApp (mkConst ``pl0) x.e⟩
  if let (some p, some q) := ((← get).rat? x.id, (← get).rat? y.id) then
    if manageable (p + q) then
      let z ← rat (p + q)
      if p > 0 then
        return ⟨z, lhs, if q > 0 then some (addPP p q) else some (addPN p (-q))⟩
      if q > 0 then
        let r : Reduction := ⟨z, mkApp2 plusE y.e x.e, addPN q (-p)⟩
        return r.via lhs (mkApp2 (mkConst ``plcomm) x.e y.e)
      return ⟨z, lhs, mkApp4 (mkConst ``plboth) (qpE (-p)) (qpE (-q))
        (qpE (-p - q)) (addPP (-p) (-q))⟩
  return .refl (← mk (.add x.id y.id))

def add (x y : Reduction) : Build Reduction := do
  return (← addCore x.term y.term).cg2 plusE x y

partial def invCore (x : Term) : Build Reduction := do
  let lhs := mkApp invE x.e
  match x.op with
  | .zero => return ⟨x, lhs, mkConst ``iv0⟩
  | .const q => return ⟨← rat q⁻¹, lhs, mkAppN (mkConst ``qp_inv) (qpArgs q)⟩
  | .inv i =>
    let t ← term i
    return ⟨t, lhs, mkApp (mkConst ``iviv) t.e⟩
  | .neg i =>
    let t ← term i
    return (← neg (← invCore t)).via lhs (mkApp (mkConst ``ivneg) t.e)
  | _ => return .refl (← mk (.inv x.id))

def inv (x : Reduction) : Build Reduction := do
  return (← invCore x.term).cg invE x

def mulLeaf (x y : Term) : Build Reduction := do
  let lhs := mkApp2 mulE x.e y.e
  if x.id == 1 then return ⟨y, lhs, mkApp (mkConst ``ti1') y.e⟩
  if y.id == 1 then return ⟨x, lhs, mkApp (mkConst ``ti1) x.e⟩
  if let (some p, some q) := (x.posQ?, y.posQ?) then
    if manageable (p * q) then
      return ⟨← rat (p * q), lhs, mkAppN (mkConst ``qp_mul)
        (qpArgs p ++ qpArgs q ++ qpArgs (p * q) ++ #[rflTrue])⟩
  return .refl (← mk (.mul x.id y.id))

/-- Cons without sorting. Try merging a coefficient with a coefficient
at the head of a product. -/
def mulCons (x y : Term) : Build Reduction := do
  if let (some p, .mul i j) := (x.posQ?, y.op) then
    let b ← term i
    if let some q := b.posQ? then
      if manageable (p * q) then
        let c ← term j
        let d ← mulLeaf x b
        let r := (← mulLeaf d.term c).cg2 mulE d c
        return r.via (mkApp2 mulE x.e y.e) (mkApp3 (mkConst ``tiass') x.e b.e c.e)
  mulLeaf x y

def mulHead (t : Term) : Build Term :=
  match t.op with
  | .mul i _ => term i
  | _ => pure t

def mulBefore (x y : Term) : Bool :=
  if x.posQ?.isSome then y.posQ?.isNone
  else y.posQ?.isNone && x.id > y.id

/-- Multiply. Tries to produce right-associated products with coefficient
coming first and other factors in *decreasing* ID order (so later products
can use this as a tail if multiplied by new terms). -/
partial def mulCore (x y : Term) : Build Reduction := do
  let lhs := mkApp2 mulE x.e y.e
  if x.id == 0 then return ⟨x, lhs, mkApp (mkConst ``ti0') y.e⟩
  if y.id == 0 then return ⟨y, lhs, mkApp (mkConst ``ti0) x.e⟩
  if x.id == 1 || y.id == 1 then return ← mulLeaf x y
  if let .neg i := x.op then
    let t ← term i
    return (← neg (← mulCore t y)).via lhs (mkApp2 (mkConst ``tineg) t.e y.e)
  if let .neg j := y.op then
    let t ← term j
    return (← neg (← mulCore x t)).via lhs (mkApp2 (mkConst ``tineg') x.e t.e)
  if x.factors + y.factors > 24 then return ← mulLeaf x y
  let a ← mulHead x
  if mulBefore (← mulHead y) a then
    return (← mulCore y x).via lhs (mkApp2 (mkConst ``ticomm) x.e y.e)
  if let .mul _ i := x.op then
    let b ← term i
    let c ← mulCore b y
    return ((← mulCons a c.term).cg2 mulE a c).via lhs
      (mkApp3 (mkConst ``tiass) a.e b.e y.e)
  mulCons x y

def mul (x y : Reduction) : Build Reduction := do
  return (← mulCore x.term y.term).cg2 mulE x y

/-- n ≥ 1 -/
partial def powCore (x : Term) (n : Nat) : Build Reduction := do
  let lhs := mkApp2 powE x.e (mkRawNatLit n)
  if n == 1 then return ⟨x, lhs, mkApp (mkConst ``po1) x.e⟩
  if x.id == 0 then return ⟨x, lhs, mkApp (mkConst ``po0) (mkRawNatLit (n - 1))⟩
  if x.id == 1 then return ⟨x, lhs, mkApp (mkConst ``poone) (mkRawNatLit n)⟩
  if let some q := x.posQ? then
    if n * (max q.num.natAbs.log2 q.den.log2) <= bitLimit then
      let p := q ^ n
      return ⟨← rat p, lhs, mkAppN (mkConst ``qp_pow)
        (qpArgs q ++ #[mkRawNatLit n] ++ qpArgs p ++ #[rflTrue])⟩
  if let .neg i := x.op then
    let t ← term i
    let u ← powCore t n
    if n % 2 == 0 then
      return u.via lhs (mkApp2 (mkConst ``ponegeven) t.e (mkRawNatLit (n / 2)))
    return (← neg u).via lhs (mkApp2 (mkConst ``ponegodd) t.e (mkRawNatLit (n / 2)))
  return .refl (← mk (.pow x.id n))

def rpowCore (x y : Term) : Build Reduction := do
  let lhs := mkApp2 rpowE x.e y.e
  if y.id == 0 then return ⟨← term 1, lhs, mkApp (mkConst ``Real.rpow_zero) x.e⟩
  if x.id == 1 then return ⟨x, lhs, mkApp (mkConst ``Real.one_rpow) y.e⟩
  if let some q := (← get).rat? y.id then
    if q.den == 1 then
      let n := q.num.natAbs
      let k := mkRawNatLit (n - 1)
      let t ← powCore x n
      if q < 0 then
        return (← inv t).via lhs (mkApp2 (mkConst ``rpnat') x.e k)
      return t.via lhs (mkApp2 (mkConst ``rpnat) x.e k)
  return .refl (← mk (.rpow x.id y.id))

def rpow (x y : Reduction) : Build Reduction := do
  return (← rpowCore x.term y.term).cg2 rpowE x y

end Build
end
end OAI.NumberTheory.HeckeWeil.Money
