module

public meta import Lean.Expr

/-!
A proof-producing polynomial normalizer specialized to `ℝ`, used as a back-end by several
tactics. This file builds kernel proof expressions using the lemmas (and simple wrapper
definitions) in `OAI.MathematicalPhysics.NewtonianGravity.Est.RingCert.Ring`. It's kept separate so the metaprogram can
be precompiled easily (no dependency on Mathlib).

Public API: `RN` and its methods. These perform **eager** polynomial arithmetic carrying
along proofs, so callers should
* ensure size remains reasonable (no general powers with huge degrees unless very sparse;
  no gigantic coefficients), and
* reuse `RN` objects rather than rebuild when subexpressions are shared.

Caller is responsible for consistency of atom indices: atoms with the same index must be
defeq. The polynomial representation is a sparse Horner tree with **larger** atom indices
on the outside.

The methods `add`, `neg`, `pow`, etc. build an `RN` whose `raw` expression is definitionally
the expected operation on `ℝ`, applied to the `raw` expressions of inputs. Supplied Nat
or Int literals (including power exponents) should correspond to literal expressions where
possible, to avoid expensive definitional equality checks.
-/

public meta section

open Lean

namespace OAI.MathematicalPhysics.NewtonianGravity.Est.RN

/-- Polynomial normal form, with cached `Expr` for evaluation in ℝ.
`cons _ x n a b _` represents `x^n * a + b`. Invariant:
* `n > 0`
* `a` is nonzero and all its variables are smaller than `x`
* `b` is constant or has leading term with smaller variable, or same variable and lower degree. -/
inductive NF where
  | coeff (q : Rat) (e : Expr)
  | cons (idx : Nat) (x : Expr) (n : Nat) (a b : NF) (e : Expr)
deriving Inhabited

def NF.e : NF → Expr
  | .coeff _ e | .cons _ _ _ _ _ e => e

private def NF.constant? : NF → Option Rat
  | .coeff q _ => some q
  | .cons .. => none

private def NF.isZero (a : NF) : Bool := a.constant? == some 0
private def NF.isOne (a : NF) : Bool := a.constant? == some 1

private def NF.same : NF → NF → Bool
  | .coeff q _, .coeff r _ => q == r
  | .cons i _ n a b _, .cons j _ m c d _ => i == j && n == m && a.same c && b.same d
  | _, _ => false

private def NF.monomials (p : NF) (vars : List (Nat × Nat))
    (acc : List (Rat × List (Nat × Nat))) : List (Rat × List (Nat × Nat)) :=
  match p with
  | .coeff q _ => if q == 0 then acc else (q, vars) :: acc
  | .cons i _ n a b _ =>
    a.monomials ((i, n) :: vars) (b.monomials vars acc)

private def lit := mkRawNatLit

@[inline] private def emit (name : Name) (args : Array Expr) : Expr :=
  mkAppN (mkConst (`OAI.MathematicalPhysics.NewtonianGravity.Est.RingCert ++ name)) args

private def frac (q : Rat) : Expr :=
  -- (positive part - negative part) / (d+1)
  emit `Frac.mk #[lit q.num.toNat, lit (-q.num).toNat, lit (q.den - 1)]

private def coeff (q : Rat) : NF :=
  .coeff q (emit `C #[frac q])

private def cons (i : Nat) (x : Expr) (n : Nat) (a b : NF) : NF :=
  .cons i x n a b (emit `P #[x, lit n, a.e, b.e])

/-- `true = true`, used to discharge computational obligations (fraction arithmetic). -/
private def trueEq := emit `trueEq #[]

private def higher (i n : Nat) : NF → Bool
  | .coeff .. => true
  | .cons j _ m .. => i > j || (i == j && n > m)

/-- NF addition; also returns proof of `plus p q = result`. -/
private partial def addNF (p q : NF) : NF × Expr := Id.run do
  if p.isZero then return (q, emit `add_zero_l #[q.e])
  if q.isZero then return (p, emit `add_zero_r #[p.e])
  if let .cons i x n a b _ := p then
    if higher i n q then
      let (w, h) := addNF b q
      return (cons i x n a w, emit `add_l #[x, lit n, a.e, b.e, q.e, w.e, h])
  if let .cons i x n a b _ := q then
    if higher i n p then
      let (w, h) := addNF p b
      return (cons i x n a w, emit `add_r #[x, lit n, a.e, b.e, p.e, w.e, h])
  match p, q with
  | .coeff s _, .coeff t _ =>
    let u := s + t
    return (coeff u, emit `add_coeff #[frac s, frac t, frac u, trueEq])
  | .cons i x n a b _, .cons _ _ _ c d _ =>
    let (y, h) := addNF a c
    let (w, k) := addNF b d
    if y.isZero then
      return (w, emit `add_cancel #[x, lit n, a.e, b.e, c.e, d.e, w.e, h, k])
    return (cons i x n y w, emit `add_both #[x, lit n, a.e, b.e, c.e, d.e, y.e, w.e, h, k])
  | _, _ => return panic! "unreachable"

/-- Multiply by `x ^ n` (i at least as great as leading variable).
Proof: `P x n p 0 = result`. -/
private partial def shiftNF (i : Nat) (x : Expr) (n : Nat) (p : NF) : NF × Expr := Id.run do
  if p.isZero then
    return (p, emit `shift_zero #[x, lit n])
  if let .cons j _ m a b _ := p then
    if i == j then
      let (w, h) := shiftNF i x n b
      return (cons i x (n + m) a w, emit `shift_cons #[x, lit n, lit m, a.e, b.e, w.e, h])
  let r := cons i x n p (coeff 0)
  return (r, emit `refl #[r.e])

/-- NF multiplication; also returns proof of `times p q = result`.
Uses that in formal polynomial multiplication, a product of nonzero NFs is nonzero,
so we can `cons` without checking. -/
private partial def mulNF (p q : NF) : NF × Expr := Id.run do
  if p.isZero then return (p, emit `mul_zero_l #[q.e])
  if q.isZero then return (q, emit `mul_zero_r #[p.e])
  if p.isOne then return (q, emit `mul_one_l #[q.e])
  if q.isOne then return (p, emit `mul_one_r #[p.e])
  if let .cons i x n a b _ := p then
    if higher i 0 q then
      let (y, h) := mulNF a q
      let (w, k) := mulNF b q
      return (cons i x n y w, emit `mul_l #[x, lit n, a.e, b.e, q.e, y.e, w.e, h, k])
  if let .cons i x n a b _ := q then
    if higher i 0 p then
      let (y, h) := mulNF p a
      let (w, k) := mulNF p b
      return (cons i x n y w, emit `mul_r #[x, lit n, a.e, b.e, p.e, y.e, w.e, h, k])
  match p, q with
  | .coeff s _, .coeff t _ =>
    let u := s * t
    return (coeff u, emit `mul_coeff #[frac s, frac t, frac u, trueEq])
  | .cons i x n a b _, .cons _ _ m c d _ =>
    if b.isZero && d.isZero then
      let (y, h) := mulNF a c
      return (cons i x (n + m) y b, emit `mul_mono #[x, lit n, lit m, a.e, c.e, y.e, h])
    let (y, h) := mulNF a q
    let (w, k) := mulNF b q
    let (s, f) := shiftNF i x n y
    let (r, g) := addNF s w
    return (r, emit `mul_both #[x, lit n, a.e, b.e, q.e, y.e, w.e, s.e, r.e, h, k, f, g])
  | _, _ => return panic! "unreachable"

end OAI.MathematicalPhysics.NewtonianGravity.Est.RN

namespace OAI.MathematicalPhysics.NewtonianGravity.Est

/-- Real expression, its polynomial normal form and a proof of their equality. -/
structure RN where
  raw : Expr
  nf : RN.NF
  proof : Expr
deriving Inhabited

namespace RN

def constant? (x : RN) : Option Rat := x.nf.constant?

/-- Monomials, greatest first (lex, comparing degrees of higher-index variables first).
Inner lists `(idx, degree)` are sorted by *increasing* index, no zero degrees. -/
def monomials (x : RN) : List (Rat × List (Nat × Nat)) :=
  x.nf.monomials [] []

def same (x y : RN) : Bool := x.nf.same y.nf

/-- For two expressions with the same normal form, prove `x.raw = y.raw`. -/
def eq (x y : RN) : Expr :=
  emit `done #[x.raw, y.raw, x.nf.e, x.proof, y.proof]

/-- Given `raw = x.raw`. -/
def replace (x : RN) (raw proof : Expr) : RN :=
  ⟨raw, x.nf, emit `replace #[raw, x.raw, x.nf.e, proof, x.proof]⟩

def atom (idx : Nat) (raw : Expr) : RN :=
  ⟨raw, cons idx raw 1 (coeff 1) (coeff 0), emit `atom #[raw]⟩

def zero : RN := ⟨emit `zero #[], coeff 0, emit `norm_zero #[]⟩
def one : RN := ⟨emit `one #[], coeff 1, emit `norm_one #[]⟩

def natLit : Nat → RN
  | 0 => zero
  | 1 => one
  | n+2 => ⟨emit `ofNat #[lit n], coeff ((n + 2 : Nat) : Rat), emit `norm_ofNat #[lit n]⟩

def natCast (n : Nat) : RN :=
  ⟨emit `natCast #[lit n], coeff n, emit `norm_natCast #[lit n]⟩

def intCast : Int → RN
  | .ofNat n =>
    ⟨emit `intPos #[lit n], coeff n, emit `norm_intPos #[lit n]⟩
  | .negSucc n =>
    ⟨emit `intNeg #[lit n], coeff (Int.negSucc n), emit `norm_intNeg #[lit n]⟩

/-- Internal representation of a rational, *not* defeq to a rational cast. -/
def rat (q : Rat) : RN :=
  let c := coeff q
  ⟨c.e, c, emit `refl #[c.e]⟩

/-- Proof of `0 < (rat q).raw`, for positive q. -/
def rat_pos (q : Rat) : Expr :=
  emit `coeff_pos #[lit (q.num.toNat - 1), lit (q.den - 1)]

def add (x y : RN) : RN :=
  let (p, h) := addNF x.nf y.nf
  ⟨emit `plus #[x.raw, y.raw], p,
    emit `norm_add #[x.raw, y.raw, x.nf.e, y.nf.e, p.e, x.proof, y.proof, h]⟩

def mul (x y : RN) : RN :=
  let (p, h) := mulNF x.nf y.nf
  ⟨emit `times #[x.raw, y.raw], p,
    emit `norm_mul #[x.raw, y.raw, x.nf.e, y.nf.e, p.e, x.proof, y.proof, h]⟩

def neg (x : RN) : RN :=
  let (p, h) := mulNF (coeff (-1)) x.nf
  ⟨emit `neg #[x.raw], p,
    emit `norm_neg #[x.raw, x.nf.e, p.e, x.proof, h]⟩

def sub (x y : RN) : RN :=
  let z := y.neg
  let (p, h) := addNF x.nf z.nf
  ⟨emit `minus #[x.raw, y.raw], p,
    emit `norm_sub #[x.raw, y.raw, x.nf.e, z.nf.e, p.e, x.proof, z.proof, h]⟩

private partial def powAux (x : RN) (n : Nat) : NF × Expr :=
  if n == 0 then (coeff 1, emit `pow_zero #[x.raw])
  else if n == 1 then (x.nf, emit `pow_one #[x.raw, x.nf.e, x.proof])
  else if n % 2 == 0 then
    let m := n / 2
    let (p, h) := powAux x m
    let (q, k) := mulNF p p
    (q, emit `pow_double #[x.raw, lit m, p.e, q.e, h, k])
  else
    let m := n - 1
    let (p, h) := powAux x m
    let (q, k) := mulNF x.nf p
    (q, emit `pow_succ #[x.raw, lit m, x.nf.e, p.e, q.e, x.proof, h, k])

def pow (x : RN) (n : Nat) : RN :=
  let (p, h) := powAux x n
  ⟨emit `pow #[x.raw, lit n], p, h⟩

/-- Inversion; requires a constant normal form (including zero OK). -/
def invConst (x : RN) : RN :=
  let raw := emit `inv #[x.raw]
  match x.constant? with
  | none => panic! "expected constant"
  | some q =>
    if q == 0 then
      ⟨raw, coeff 0, emit `norm_inv_zero #[x.raw, x.proof]⟩
    else
      let p := coeff q⁻¹
      let (_, h) := mulNF x.nf p
      ⟨raw, p, emit `norm_inv #[x.raw, x.nf.e, p.e, x.proof, h]⟩

/-- Division; requires denominator of constant normal form. -/
def divConst (x y : RN) : RN :=
  let z := y.invConst
  let (p, h) := mulNF x.nf z.nf
  ⟨emit `divide #[x.raw, y.raw], p,
    emit `norm_div #[x.raw, y.raw, x.nf.e, z.nf.e, p.e, x.proof, z.proof, h]⟩

end RN
end OAI.MathematicalPhysics.NewtonianGravity.Est
