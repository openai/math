module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# `kring`: K and KC arithmetic

The tactic `kring [h₁, h₂, ...]` proves K or KC equality goals,
using ring arithmetic plus:

* Field inverses (including inverse-of-zero convention).
* Casts from K into KC, `KC.I`, real and imaginary parts, conjugation.
* Hints (optional): equalities and nonzero (`≠ 0`), of either type.

```lean
open ADS.ZoomCalc
open scoped ComplexConjugate

example [Zoom] (x y : K) (z : KC) (h : x ≠ 0) :
    x • (KC.I * conj (y • (KC.I * conj z) / x)) = y • z := by
  kring [h]
```

**Scope**

* Basic arithmetic syntax in K and KC, including powers with **small** literal
  natural exponents and scalar multiplication (also `x : K` times `z : KC`).
  Literals including ordinary decimals.
* No unfolding. Other expressions treated as independent atoms, e.g. a
  cast from ℝ, a fractional power, or `KC.phase x`. Atom comparison
  **syntactic**; or use `kring +merge [h₁, ...]` to try pairwise
  defeq comparisons at `instances` transparency.
* Use standard syntax, types and instances. Fully resolved goals
  and hints. As with many tactics, if you skirt these conditions
  the tactic may appear to succeed but produce a proof that fails
  kernel checking.

**Algorithm and limitations**

* The goal and hints are read as polynomial identities in KC;
  nonzero hints supply `x * x⁻¹ = 1`. Conjugation distributes over
  all operations; the conjugate of a KC atom is considered
  an independent atom. **No** conjugating of hints: if you want
  both a relation and its conjugate give both hints.
* Inverses distribute over products, negation, powers and numerals.
  For remaining denominators (atoms or sums), a fresh variable y
  is introduced as needed to represent the inverse of a polynomial p,
  with relations `p*p*y=p` and `p*y*y=y` (these two conditions
  characterize total inverse). This is convenient e.g. for getting
  inverses from various nonzero conditions, even indirect.
* We try proving **ideal membership**: vanishing of the target
  polynomial modulo the relations, also including `I² = -1`.
  Direct reductions (so short proofs for easy goals), then simple
  Buchberger algorithm: cancel leading monomials; add S-polynomials
  to get new facts. Note no radical: e.g., `x²=0` as a hint won't
  necessarily yield `x=0` unless `x⁻¹` is also used.
* Intended to be convenient and fast for many **small** calculations
  as in this project, even with a few inverses. Not for large or
  high-degree polynomials (avoid high powers even in subexpressions)
  or many different denominators, or hard ideal-membership problems.
  Internal search limits too. For speed one can try making the pure
  polynomial reductions more straightforward (e.g., explicitly note
  nonvanishing of atoms that appear inverted).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ComplexConjugate

variable [Zoom]

/-!
For preprocessing, use three charts: K inputs, KC inputs,
KC inputs conjugated. In all cases produce polynomials over KC.
Moreover we'll distribute inverses on products while reifying;
so allow inverted and uninverted outputs. -/

structure Chart where
  carrier : Type
  [field : Field carrier]
  read : carrier →+* KC

attribute [local instance] Chart.field

abbrev real : Chart := .mk K (algebraMap K KC)
abbrev normal : Chart := .mk KC (.id KC)
abbrev mirror : Chart := .mk KC (starRingEnd KC)

/-- Invert if the bit is set. -/
def flip : Bool → KC → KC
  | false => id
  | true => Inv.inv

/-- Optionally inverted value in KC. -/
def value (c : Chart) (i : Bool) (x : c.carrier) : KC := flip i (c.read x)

/-- Normalization relation. -/
def Norm (c : Chart) (i : Bool) (x : c.carrier) (z : KC) : Prop := value c i x = z

namespace Norm

variable (c : Chart)

theorem intro (x : c.carrier) (z : KC) (h : c.read x = z) :
    Norm c false x z := h

theorem inverse (x : c.carrier) (a b : KC) (ha : Norm c false x a)
    (h : a⁻¹ = b) : Norm c true x b := by
  subst b
  exact congrArg Inv.inv ha

theorem add (x y : c.carrier) (a b z : KC)
    (ha : Norm c false x a) (hb : Norm c false y b) (h : a + b = z) :
    Norm c false (x + y) z := by
  change c.read _ = _
  rw [map_add, ← h]
  exact congrArg₂ (·+·) ha hb

theorem sub (x y : c.carrier) (a b n z : KC)
    (ha : Norm c false x a) (hb : Norm c false y b) (hn : -b = n) (h : a + n = z) :
    Norm c false (x - y) z := by
  change c.read _ = _
  rw [map_sub, ← h, ← hn, ← sub_eq_add_neg]
  exact congrArg₂ (·-·) ha hb

variable (i : Bool)

theorem neg (x : c.carrier) (a z : KC)
    (ha : Norm c i x a) (h : -a = z) : Norm c i (-x) z := by
  unfold Norm value at *
  rw [map_neg, ← h, ← ha]
  cases i
  · rfl
  · exact inv_neg

theorem mul (x y : c.carrier) (a b z : KC)
    (ha : Norm c i x a) (hb : Norm c i y b) (h : a * b = z) :
    Norm c i (x * y) z := by
  unfold Norm value at *
  rw [map_mul, ← h, ← ha, ← hb]
  cases i
  · rfl
  · exact mul_inv _ _

theorem inv (x : c.carrier) (z : KC)
    (h : Norm c (!i) x z) : Norm c i x⁻¹ z := by
  unfold Norm value at *
  rw [map_inv₀, ← h]
  cases i
  · rfl
  · exact inv_inv _

theorem div (x y : c.carrier) (a b z : KC)
    (ha : Norm c i x a) (hb : Norm c (!i) y b) (h : a * b = z) :
    Norm c i (x / y) z := by
  rw [div_eq_mul_inv]
  exact mul _ _ _ _ _ _ _ ha (inv _ _ _ _ hb) h

theorem pow (x : c.carrier) (n : Nat) (a z : KC)
    (ha : Norm c i x a) (h : a ^ n = z) :
    Norm c i (x ^ n) z := by
  unfold Norm value at *
  rw [map_pow, ← h, ← ha]
  cases i
  · rfl
  · exact (inv_pow _ _).symm

theorem zero (z : KC) (h : 0 = z) :
    Norm c false 0 z := by
  exact intro _ _ _ ((map_zero _).trans h)

theorem one (z : KC) (h : 1 = z) :
    Norm c false 1 z := by
  exact intro _ _ _ ((map_one _).trans h)

theorem nat (n : Nat) (z : KC) (h : ↑n = z) :
    Norm c false (n : c.carrier) z :=
  intro _ _ _ ((map_natCast _ n).trans h)

theorem sci (m : Nat) (b : Bool) (e : Nat) (z : KC)
    (h : OfScientific.ofScientific m b e = z) :
    Norm c false (OfScientific.ofScientific m b e) z := by
  apply intro
  rw [← h]
  rw [NNRatCast.ofScientific_eq_ite, NNRatCast.ofScientific_eq_ite, map_nnratCast]

-- Normal applied to K casts, or to conjugates, costs no rewrite.

theorem mirror_cast (x : K) (z : KC)
    (h : Norm real i x z) : Norm mirror i (KC.ofK x) z := by
  change flip _ (conj _) = _
  rw [KC.conj_ofK]
  exact h

theorem mirror_conj (x z : KC)
    (h : Norm normal i x z) : Norm mirror i (conj x) z := by
  change flip _ (conj _) = _
  rw [starRingEnd_self_apply]
  exact h

theorem mirror_I (z : KC)
    (h : Norm normal i (-KC.I) z) : Norm mirror i KC.I z := by
  change flip _ (conj _) = _
  rw [KC.conj_I]
  exact h

theorem smul (x : K) (y : KC) :
    x • y = KC.ofK x * y := KC.smul_def ..

theorem mk (x y : K) :
    KC.mk x y = KC.ofK x + KC.ofK y * KC.I := by ext <;> simp

theorem subst (x y : c.carrier) (z : KC)
    (e : x = y) (h : Norm c i y z) : Norm c i x z := by
  rw [e]
  exact h

theorem re (x z : KC)
    (h : Norm normal i ((x + conj x)/2) z) : Norm real i x.re z := by
  have : KC.ofK x.re = (x + conj x)/2 := by
    rw [eq_div_iff (by norm_num)]
    ext <;> simp
    ring
  change Norm normal i (KC.ofK _) _
  rw [this]
  exact h

theorem im (x z : KC)
    (h : Norm normal i ((conj x - x) * KC.I / 2) z) : Norm real i x.im z := by
  have : KC.ofK x.im = (conj x - x) * KC.I / 2 := by
    rw [eq_div_iff (by norm_num)]
    ext <;> simp
    ring
  change Norm normal i (KC.ofK _) _
  rw [this]
  exact h

/-! Hints and goal -/

theorem eq (x y : c.carrier) (a : KC) (h : x = y)
    (ha : Norm c false (x - y) a) : a = 0 := by
  change c.read _ = _ at ha
  rw [← ha, h, sub_self, map_zero]

theorem close (x y : c.carrier) (a : KC)
    (ha : Norm c false (x - y) a) (h : a = 0) : x = y :=
  sub_eq_zero.mp <| (map_eq_zero c.read).mp <| show c.read (x-y) = 0 from ha.trans h

end Norm

/-! ### Facts and polynomial reductions

Every fact in the solver is the vanishing of a polynomial.
Besides the hints we insert facts characterizing total inverse.
We combine facts by linear combinations with polynomial
multipliers, and we reduce a target by adding such combinations.
-/

theorem mul_inv (c : Chart) (x : c.carrier) (h : x ≠ 0) : x * x⁻¹ = 1 :=
  mul_inv_cancel₀ h

-- a, b are polynomials repr inverse.

theorem vNR (a b c d : KC) (i : a⁻¹ = b)
    (e : a * b = c) (h : c * a = d) : d = a := by
  rw [← h, ← e, ← i]
  by_cases ha : a = 0
  · rw [ha, mul_zero]
  · rw [mul_inv_cancel₀ ha, one_mul]

theorem flip_inv (a b : KC) (h : a⁻¹ = b) : b⁻¹ = a := by subst b; rw [inv_inv]

theorem drop (a q f b r : KC) (hf : f = 0) (hb : q * f = b)
    (hr : a + b = r) : a = r := by rw [← hr, ← hb, hf, mul_zero, add_zero]

theorem mul_fact (q f r : KC) (hf : f = 0) (hr : q * f = r) : r = 0 := by
  rw [← hr, hf, mul_zero]

theorem add_fact (a b r : KC) (ha : a = 0) (hb : b = 0) (hr : a + b = r) : r = 0 := by
  rw [← hr, ha, hb, add_zero]

theorem sub_fact (a b n r : KC) (ha : a = b) (hn : -b = n) (hr : a + n = r) : r = 0 := by
  rw [← hr, ha, ← hn, add_neg_cancel]

theorem chain (a b r : KC) : a = b → b = r → a = r := Eq.trans

theorem via (a b : KC) (h : a = b) : b = a := h.symm

theorem refl (a : KC) : a = a := rfl

abbrev kcGround : KArith.Ground := .mk KC

end

end

meta section
open Lean Meta

/-! ### Certified polynomial calculations

We use `KArith`'s Horner and rational certificate lemmas.
Like `karith` we construct proofs concurrently with normalization.
Here we use KC throughout, and also track leading monomials.
-/

class Session where
  merge : Bool
  zoom : Expr

variable [Session]

def base (n : Name) := mkApp (mkConst n) Session.zoom
def useLemma (n : Name) (xs : Array Expr) := mkAppN (base n) xs
def k (n : Name) (xs : Array Expr := #[]) :=
  mkAppN (mkApp (mkConst n) (base ``kcGround)) xs

def ok : Expr :=
  mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``true)

def chainProof (a b c p q : Expr) := useLemma ``chain #[a, b, c, p, q]

/-- Atom to use as a polynomial variable. -/
structure Letter where
  idx : Nat
  val : Expr
  deriving Inhabited

/-- Leading term: coefficient of the monomial given by the list of letters,
in order of increasing indices, with repeats. Or zero. -/
structure Top where
  word : List Letter
  coeff : Rat
  deriving Inhabited

instance : Ord Letter := ⟨fun a b => compare a.idx b.idx⟩

-- Compare monomials in degree reverse lexicographic order (excluding zero).

def order (l m : List Letter) : Ordering :=
  if l.length == m.length then compare m.reverse l.reverse else compare l.length m.length

/-- Normalized polynomial with cached Expr. In a Horner node `x*a+b`,

* a is nonzero and involves only x and later variables;
* b involves only later variables. -/
inductive Poly where
  | num (q : Rat) (code val : Expr)
  | step (x : Letter) (a b : Poly) (top : Top) (val : Expr)
  deriving Inhabited

def Poly.val : Poly → Expr
  | .num _ _ e | .step _ _ _ _ e => e

def Poly.top : Poly → Top
  | .num q .. => ⟨[], q⟩
  | .step _ _ _ t .. => t

def Poly.zero : Poly → Bool
  | .num q .. => q == 0
  | _ => false

def Poly.one : Poly → Bool
  | .num q .. => q == 1
  | _ => false

def horner (x : Letter) (a b : Poly) : Poly :=
  let t := { a.top with word := x :: a.top.word }
  let t := if b.zero || order t.word b.top.word == .gt then t else b.top
  .step x a b t (k ``KArith.H #[x.val, a.val, b.val])

def code (q : Rat) : Expr :=
  mkApp3 (mkConst ``KArith.Code.mk) (mkRawNatLit q.num.toNat)
    (mkRawNatLit (-q.num).toNat) (mkRawNatLit (q.den - 1))

def num (q : Rat) : Poly :=
  let c := code q
  .num q c (k ``KArith.Code.val #[c])

structure Cert where
  poly : Poly
  proof : Expr
  deriving Inhabited

def leaf (x : Letter) : Cert := ⟨horner x (num 1) (num 0), k ``KArith.atom #[x.val]⟩

partial def negate (a : Poly) : CoreM Cert := do
  checkSystem "kring"
  match a with
  | .num q .. =>
    return ⟨num (-q), k ``KArith.Code.neg #[
      mkRawNatLit q.num.toNat, mkRawNatLit (-q.num).toNat, mkRawNatLit (q.den-1)]⟩
  | .step x p r .. =>
    let ⟨m, hm⟩ ← negate p
    let ⟨n, hn⟩ ← negate r
    return ⟨horner x m n, k ``KArith.neg_h #[x.val, p.val, r.val, m.val, n.val, hm, hn]⟩

def later (x : Letter) : Poly → Bool
  | .step y .. => y.idx > x.idx
  | _ => true

-- Avoid accidental blow-ups e.g. on nested powers.

def checkSize (q : Rat) : CoreM Unit := do
  if q.num.natAbs.log2 > 4096 || q.den.log2 > 4096 then
    throwError "kring: coefficient size limit"

partial def add (a b : Poly) : CoreM Cert := do
  checkSystem "kring"
  if a.zero then return ⟨b, k ``KArith.add_lz #[b.val]⟩
  if b.zero then return ⟨a, k ``KArith.add_rz #[a.val]⟩
  if let .step x p r .. := a then
    if later x b then
      let ⟨t, h⟩ ← add r b
      return ⟨horner x p t, k ``KArith.add_left #[x.val, p.val, r.val, b.val, t.val, h]⟩
  if let .step x q s .. := b then
    if later x a then
      let ⟨t, h⟩ ← add a s
      return ⟨horner x q t, k ``KArith.add_right #[a.val, x.val, q.val, s.val, t.val, h]⟩
  match a, b with
  | .num p u _, .num q v _ =>
    checkSize (p+q)
    return ⟨num (p+q), k ``KArith.Code.add #[u, v, code (p+q), ok]⟩
  | .step x p r .., .step _ q s .. =>
    let ⟨u, hu⟩ ← add p q
    let ⟨v, hv⟩ ← add r s
    if u.zero then
      return ⟨v, k ``KArith.add_equal_cancel #[x.val, p.val, r.val, q.val, s.val, v.val, hu, hv]⟩
    return ⟨horner x u v,
      k ``KArith.add_equal #[x.val, p.val, r.val, q.val, s.val, u.val, v.val, hu, hv]⟩
  | _, _ => unreachable!

partial def mul (a b : Poly) : CoreM Cert := do
  checkSystem "kring"
  if a.zero then return ⟨a, k ``KArith.mul_lz #[b.val]⟩
  if b.zero then return ⟨b, k ``KArith.mul_rz #[a.val]⟩
  if a.one then return ⟨b, k ``KArith.mul_lo #[b.val]⟩
  if a.top.word.length + b.top.word.length > 256 then throwError "kring: degree limit"
  if b.one then return ⟨a, k ``KArith.mul_ro #[a.val]⟩
  if let .step x p r .. := a then
    if later x b then
      let ⟨u, h⟩ ← mul p b
      let ⟨v, g⟩ ← mul r b
      return ⟨horner x u v, k ``KArith.mul_left #[x.val, p.val, r.val, b.val, u.val, v.val, h, g]⟩
  if let .step x q s .. := b then
    if later x a then
      let ⟨u, h⟩ ← mul a q
      let ⟨v, g⟩ ← mul a s
      return ⟨horner x u v, k ``KArith.mul_right #[a.val, x.val, q.val, s.val, u.val, v.val, h, g]⟩
  match a, b with
  | .num p u _, .num q v _ =>
    checkSize (p*q)
    return ⟨num (p*q), k ``KArith.Code.mul #[u, v, code (p*q), ok]⟩
  | .step x p r .., .step _ q s .. =>
    let ⟨d, h⟩ ← mul p b
    let ⟨e, g⟩ ← mul r q
    let ⟨u, i⟩ ← add d e -- nonzero: degree in x of product is sum of degrees
    let ⟨v, j⟩ ← mul r s
    return ⟨horner x u v, k ``KArith.mul_equal #[
      x.val, p.val, r.val, q.val, s.val, d.val, e.val, u.val, v.val, h, g, i, j]⟩
  | _, _ => unreachable!

partial def pow (a : Poly) (n : Nat) : CoreM Cert := do
  if n == 0 then return ⟨num 1, k ``KArith.pow_zero' #[a.val]⟩
  if n == 1 then return ⟨a, k ``KArith.pow_one' #[a.val]⟩
  if n == 2 then
    let ⟨p, h⟩ ← mul a a
    return ⟨p, k ``KArith.pow_sq #[a.val, p.val, h]⟩
  if n % 2 == 0 then
    let ⟨p, h⟩ ← pow a (n / 2)
    let ⟨b, g⟩ ← mul p p
    return ⟨b, k ``KArith.pow_twice #[a.val, mkRawNatLit (n/2), p.val, b.val, h, g]⟩
  else
    let ⟨p, h⟩ ← pow a (n - 1)
    let ⟨b, g⟩ ← mul p a
    return ⟨b, k ``KArith.pow_succ' #[a.val, mkRawNatLit (n-1), p.val, b.val, h, g]⟩

/-! ### Gröbner-style reduction to zero -/

structure Fact extends Cert

def Fact.ofEq (a b : Poly) (h : Expr) : CoreM Fact := do
  let ⟨n, hn⟩ ← negate b
  let ⟨r, hr⟩ ← add a n
  return ⟨⟨r, useLemma ``sub_fact #[a.val, b.val, n.val, r.val, h, hn, hr]⟩⟩

def Fact.mulLeft (f : Fact) (a : Poly) : CoreM Fact := do
  let ⟨r, h⟩ ← mul a f.poly
  return ⟨⟨r, useLemma ``mul_fact #[a.val, f.poly.val, r.val, f.proof, h]⟩⟩

def Fact.addFact (f g : Fact) : CoreM Fact := do
  let ⟨r, h⟩ ← add f.poly g.poly
  return ⟨⟨r, useLemma ``add_fact #[f.poly.val, g.poly.val, r.val, f.proof, g.proof, h]⟩⟩

/-- Monomial quotient, if divisible. -/
partial def quotient (l m : List Letter) : Option (List Letter) :=
  match l, m with
  | l, [] => some l
  | [], _::_ => none
  | x::t, y::u =>
    if x.idx == y.idx then quotient t u
    else if x.idx > y.idx then none
    else (quotient t m).map (x :: ·)

partial def lcm (l m : List Letter) : List Letter :=
  match l, m with
  | [], m => m
  | l, [] => l
  | x::t, y::u =>
    if x.idx == y.idx then x :: lcm t u
    else if x.idx < y.idx then x :: lcm t m
    else y :: lcm l u

def monomial (w : List Letter) (c : Rat) : Poly :=
  w.foldr (fun x p => horner x p (num 0)) (num c)

/-- Reduce while we can cancel the leading term. Certify at the end,
batching the uses of each fact into a single multiplication and addition.
We only call this with reducers `F` whose polynomials are nonzero. -/
def reducePoly (F : Array Fact) (a : Poly) : CoreM Cert := do
  let mut sums := Array.replicate F.size (num 0)
  let mut b := a
  repeat
    if b.zero then break
    let mut changed := false
    for h : i in [:F.size] do
      let f := F[i].poly
      let some w := quotient b.top.word f.top.word | continue
      changed := true
      let q := monomial w (-b.top.coeff / f.top.coeff)
      sums := sums.set! i (← add sums[i]! q).poly
      b := (← add b (← mul q f).poly).poly
      break
    if !changed then break
  let mut p := a
  let mut proof := useLemma ``refl #[a.val]
  for (f, q) in F.zip sums do
    if q.zero then continue
    let ⟨u, h⟩ ← mul q f.poly
    let ⟨r, g⟩ ← add p u
    let e := useLemma ``drop #[p.val, q.val, f.poly.val, u.val, r.val, f.proof, h, g]
    proof := chainProof a.val p.val r.val proof e
    p := r
  return ⟨p, proof⟩

def reduceFact (F : Array Fact) (f : Fact) : CoreM Fact := do
  let ⟨p, h⟩ ← reducePoly F f.poly
  let viaProof := useLemma ``via #[f.poly.val, p.val, h]
  return ⟨⟨p, chainProof p.val f.poly.val (k ``KArith.Op.zero) viaProof f.proof⟩⟩

structure Job where
  f : Fact
  g : Option Fact
  word : List Letter -- priority; LCM if pair

def earlier (a b : Job) : Bool := order a.word b.word != .gt

def pair (f g : Fact) : Option Job :=
  let x := f.poly.top.word
  let y := g.poly.top.word
  let z := lcm x y
  if z.length == x.length + y.length then none else some ⟨f, some g, z⟩

def Job.fact (j : Job) : CoreM Fact := do
  let f := j.f
  let some g := j.g | return f
  let u := f.poly.top
  let v := g.poly.top
  let f ← f.mulLeft (monomial (quotient j.word u.word).get! u.coeff⁻¹)
  let g ← g.mulLeft (monomial (quotient j.word v.word).get! (-v.coeff⁻¹))
  f.addFact g

/-- Fast path: try reducing directly. Otherwise reduce facts against
each other and add S-polynomials, while reducing the target whenever
possible. -/
def solvePoly (F : Array Fact) (a : Poly) : CoreM Cert := do
  let F := F.filter (!·.poly.zero)
  let quick ← reducePoly F a
  if quick.poly.zero then return quick
  let mut target : Cert := ⟨a, useLemma ``refl #[a.val]⟩
  let mut done := #[]
  let mut pending : List Job := F.toList.map fun f => ⟨f, none, f.poly.top.word⟩
  pending := pending.mergeSort earlier
  for _ in [:2000] do
    checkSystem "kring"
    let j :: tail := pending | return target
    pending := tail
    let f ← reduceFact done (← j.fact)
    if f.poly.zero then continue
    let done' := done.push f
    if (quotient target.poly.top.word f.poly.top.word).isSome then
      let ⟨r, h⟩ ← reducePoly done' target.poly
      target := ⟨r, chainProof a.val target.poly.val r.val target.proof h⟩
      if r.zero then return target
    if done'.size > 300 then throwError "kring: too many relations"
    let new := done.toList.filterMap (pair f)
    pending := pending.merge (new.mergeSort earlier) earlier
    done := done'
  throwError "kring: too many S-polynomials"

/-! ### Reification -/

inductive Side
  | r | c | m
  deriving Inhabited, BEq, Hashable

def chart : Side → Expr
  | .r => base ``real
  | .c => base ``normal
  | .m => base ``mirror

structure Store where
  facts : Array Fact := #[]
  letters : Array Expr := #[]
  atomLists : Std.HashMap Side (Array (Expr × Letter)) := ∅
  pairs : Array (Poly × Letter) := #[]
  inverses : Std.HashMap Expr Letter := ∅
  cache : Std.HashMap (Side × Bool × Expr) Cert := ∅

abbrev M := StateRefT Store MetaM

def new (val : Expr) : M Letter := modifyGet fun s =>
  (⟨s.letters.size, val⟩, { s with letters := s.letters.push val })

def tell (f : Fact) : M Unit :=
  modify fun s => { s with facts := s.facts.push f }

def regular (a b : Poly) (i : Expr) : M Unit := do
  let ⟨c, h⟩ ← mul a b
  let ⟨d, g⟩ ← mul c a
  let p := useLemma ``vNR #[a.val, b.val, c.val, d.val, i, h, g]
  tell (← Fact.ofEq d a p)

def inverse (a : Poly) : M Cert := do
  if a.zero then return ⟨a, k ``KArith.inv_z⟩
  if let .num q .. := a then
    let b := num q⁻¹
    return ⟨b, k ``KArith.inv_mul #[a.val, b.val, (← mul a b).proof]⟩
  if let some x := (← get).inverses[a.val]? then return leaf x
  let x ← new (k ``KArith.Op.inv #[a.val])
  modify fun s => { s with pairs := s.pairs.push (a, x), inverses := s.inverses.insert a.val x }
  return leaf x

def reduceGoal (p : Poly) : M Cert := do
  let pairs := (← get).pairs
  if !pairs.isEmpty then
    let fast ← reducePoly ((← get).facts.filter (!·.poly.zero)) p
    if fast.poly.zero then return fast
  for (a, x) in pairs do
    let ⟨b, h⟩ := leaf x
    regular a b h
    regular b a (useLemma ``flip_inv #[a.val, b.val, h])
  solvePoly (← get).facts p

def atom (s : Side) (e : Expr) : M Cert := do
  if Session.merge then
    for (e', x) in (← get).atomLists[s]?.getD #[] do
      if ← withTransparency .implicit <| isDefEq e e' then return leaf x
  let x ← new (useLemma ``value #[chart s, toExpr false, e])
  if Session.merge then modify fun st =>
    { st with atomLists := st.atomLists.alter s fun a => some ((a.getD #[]).push (e, x)) }
  return leaf x

def literal (s : Side) (n : Nat) (ofNat : Bool) : Cert :=
  let a := num n
  ⟨a, if ofNat && n == 0 then useLemma ``Norm.zero #[chart s, a.val, k ``KArith.zero]
      else if ofNat && n == 1 then useLemma ``Norm.one #[chart s, a.val, k ``KArith.one]
      else
        let e := mkRawNatLit n
        useLemma ``Norm.nat #[chart s, e, a.val, k ``KArith.Code.ofNat #[e]]⟩

def scientific (s : Side) (m : Nat) (b : Bool) (e : Nat) : Cert :=
  let q : Rat := if b then m / 10^e else m * 10^e
  let a := num q
  let x := mkRawNatLit m
  let y := mkRawNatLit e
  let h := if b then k ``KArith.Code.sciTrue #[x, y, mkRawNatLit q.num.toNat, mkRawNatLit (q.den-1), ok]
           else k ``KArith.Code.sciFalse #[x, y]
  ⟨a, useLemma ``Norm.sci #[chart s, x, toExpr b, y, a.val, h]⟩

-- Binary arithmetic

def difference (s : Side) (x y : Expr) (f g : Cert) : CoreM Cert := do
  let ⟨a, h⟩ := f
  let ⟨b, l⟩ := g
  let ⟨n, k⟩ ← negate b
  let ⟨z, m⟩ ← add a n
  return ⟨z, useLemma ``Norm.sub #[chart s, x, y, a.val, b.val, n.val, z.val, h, l, k, m]⟩

/-- Instantiate a theorem type (no coercions, no auto parameters). -/
def lemmaType (name : Name) (xs : Array Expr) : CoreM Expr := do
  let mut type := (← getConstInfo name).type
  for _ in [:xs.size+1] do
    type := type.bindingBody!
  return type.instantiateRev (#[Session.zoom] ++ xs)

/-- Overloaded conjugation input? -/
def conjugate (e : Expr) : Bool :=
  e.isAppOfArity ``Star.star 3 ||
    (e.isAppOfArity ``DFunLike.coe 6 &&
      e.appFn!.appArg!.isAppOfArity ``starRingEnd 3)

/-- Also recognize `algebraMap K KC x`. -/
def cast (e : Expr) : Bool :=
  e.isAppOfArity ``KC.ofK 2 ||
    (e.isAppOfArity ``DFunLike.coe 6 &&
      let f := e.appFn!.appArg!
      f.isAppOfArity ``algebraMap 5 && (f.getArg! 0).isAppOf ``K)

def natLit (e : Expr) : Option Nat := e.rawNatLit? <|> e.nat?

mutual

partial def read (s : Side) (i : Bool) (e : Expr) : M Cert := do
  checkSystem "kring"
  let e := e.consumeMData.headBeta.consumeMData
  if let some c := (← get).cache[(s, i, e)]? then return c
  let c ← readCore s i e
  modify fun st => { st with cache := st.cache.insert (s, i, e) c }
  return c

/-- Multiplicative structure, structural rewrites, then additive, numeral, atom.
We're recognizing standard arithmetic syntactically. -/
partial def readCore (s : Side) (i : Bool) (e : Expr) : M Cert := do
  let I := toExpr i
  let c := chart s
  if e.isAppOfArity ``Neg.neg 3 then
    let x := e.appArg!
    let ⟨a, h⟩ ← read s i x
    let ⟨n, k⟩ ← negate a
    return ⟨n, useLemma ``Norm.neg #[c, I, x, a.val, n.val, h, k]⟩
  if e.isAppOfArity ``Inv.inv 3 then
    let x := e.appArg!
    let ⟨a, h⟩ ← read s (!i) x
    return ⟨a, useLemma ``Norm.inv #[c, I, x, a.val, h]⟩
  let div := e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``Div.div 4
  if e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``Mul.mul 4 || div then
    return ← product s i div (e.appFn!.appArg!) e.appArg!
  if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 1).isConstOf ``Nat then
    let x := e.appFn!.appArg!
    if let some n := natLit e.appArg! then
      if n ≤ 256 then
        let ⟨a, h⟩ ← read s i x
        let ⟨b, k⟩ ← pow a n
        return ⟨b, useLemma ``Norm.pow #[c, I, x, mkRawNatLit n, a.val, b.val, h, k]⟩
  if e.isAppOfArity ``HSMul.hSMul 6 then
    let x := e.appFn!.appArg!
    let y := e.appArg!
    let r := e.getArg! 0
    if r.isAppOf ``K then
      if s == .r then return ← product s i false x y
      else return ← replaceTerm s i e ``Norm.smul #[x, y]
    if s != .r && r.isAppOf ``KC then return ← product s i false x y
  if s == .r then
    if e.isAppOfArity ``KC.re 2 then
      return ← replaceNorm .c i ``Norm.re #[I, e.appArg!]
    if e.isAppOfArity ``KC.im 2 then
      return ← replaceNorm .c i ``Norm.im #[I, e.appArg!]
  else
    if e.isAppOfArity ``KC.mk 3 then
      return ← replaceTerm s i e ``Norm.mk #[e.appFn!.appArg!, e.appArg!]
    if cast e then
      let x := e.appArg!
      let r ← read .r i x
      if s == .c then return r
      return ⟨r.poly, useLemma ``Norm.mirror_cast #[I, x, r.poly.val, r.proof]⟩
    if conjugate e then
      let x := e.appArg!
      if s == .c then return ← read .m i x
      let ⟨a, h⟩ ← read .c i x
      return ⟨a, useLemma ``Norm.mirror_conj #[I, x, a.val, h]⟩
    if s == .m && e.isAppOfArity ``KC.I 1 then
      return ← replaceNorm .c i ``Norm.mirror_I #[I]
  if i then
    let ⟨a, h⟩ ← read s false e
    let ⟨b, k⟩ ← inverse a
    return ⟨b, useLemma ``Norm.inverse #[c, e, a.val, b.val, h, k]⟩
  let sub := e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``Sub.sub 4
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``Add.add 4 || sub then
    let x := e.appFn!.appArg!
    let y := e.appArg!
    let f ← read s false x
    let g ← read s false y
    if sub then return ← difference s x y f g
    let ⟨z, k⟩ ← add f.poly g.poly
    return ⟨z, useLemma ``Norm.add #[c, x, y, f.poly.val, g.poly.val, z.val, f.proof, g.proof, k]⟩
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := natLit (e.getArg! 1) then return literal s n true
  if e.isAppOfArity ``Zero.zero 2 then return literal s 0 true
  if e.isAppOfArity ``One.one 2 then return literal s 1 true
  if e.isAppOfArity ``Nat.cast 3 then
    if let some n := natLit e.appArg! then return literal s n false
  if e.isAppOfArity ``OfScientific.ofScientific 5 then
    if let (some m, some d) := (natLit (e.getArg! 2), natLit e.appArg!) then
      if d ≤ 64 then
        let b := e.getArg! 3
        if b.isConstOf ``true then return scientific s m true d
        if b.isConstOf ``false then return scientific s m false d
  atom s e

partial def product (s : Side) (i div : Bool) (x y : Expr) : M Cert := do
  let ⟨a, h⟩ ← read s i x
  let ⟨b, k⟩ ← read s (i != div) y
  let ⟨z, l⟩ ← mul a b
  let n := if div then ``Norm.div else ``Norm.mul
  return ⟨z, useLemma n #[chart s, toExpr i, x, y, a.val, b.val, z.val, h, k, l]⟩

partial def replaceTerm (s : Side) (i : Bool) (e : Expr) (n : Name) (xs : Array Expr) : M Cert := do
  let y := (← lemmaType n xs).appArg!
  let ⟨a, h⟩ ← read s i y
  return ⟨a, useLemma ``Norm.subst #[chart s, toExpr i, e, y, a.val, useLemma n xs, h]⟩

partial def replaceNorm (s : Side) (i : Bool) (n : Name) (xs : Array Expr) : M Cert := do
  -- `∀ z, Norm _ _ y z → ...`, y independent of z.
  let y := (← lemmaType n xs).bindingBody!.bindingDomain!.appFn!.appArg!
  let ⟨a, h⟩ ← read s i y
  return ⟨a, useLemma n ((xs.push a.val).push h)⟩

end

def delta (s : Side) (x y : Expr) : M Cert := do
  difference s x y (← read s false x) (← read s false y)

def side (t : Expr) : MetaM Side := withReducible do
  if ← isDefEq (base ``K) t then return .r
  if ← isDefEq (base ``KC) t then return .c
  throwError "kring: expected value of type K or KC, got {t}"

def tellEq (s : Side) (x y h : Expr) : M Unit := do
  let ⟨a, n⟩ ← delta s x y
  tell ⟨⟨a, useLemma ``Norm.eq #[chart s, x, y, a.val, h, n]⟩⟩

def tellHint (h : Expr) : M Unit := do
  let t := (← instantiateMVars (← inferType h)).consumeMData.headBeta.consumeMData
  if let some (α, x, y) := t.eq? then
    tellEq (← side α) x y h
  else if let some (α, x, y) := t.ne? then
    let s ← side α
    let zero := (← lemmaType ``mul_inv #[chart s, x]).bindingDomain!.appArg!
    unless ← isDefEq y zero do throwError "kring: expected right side of ≠ to be zero"
    let xs := #[chart s, x, h]
    let r ← lemmaType ``mul_inv xs
    tellEq s r.appFn!.appArg! r.appArg! (useLemma ``mul_inv xs)
  else
    throwError "kring: expected hint ‘x = y’ or ‘x ≠ 0’, got {t}"

def topTerm (p : Poly) : String :=
  let t := p.top
  let x := (t.word.map (fun l => s!"x{l.idx}"))
  "*".intercalate (toString t.coeff :: x)

def report (p : Poly) : M MessageData := do
  let s ← get
  let mut msg := m!"leading term {topTerm p}"
  for (e, i) in (s.letters.zipIdx.extract 0 50) do
    if let some (q, _) := s.pairs.find? (·.2.idx == i) then
      msg := msg ++ m!"\nx{i} := (poly leading with {topTerm q})⁻¹"
    else
      let conj := if (e.getArg! 1).isAppOf ``mirror then "conj " else ""
      msg := msg ++ m!"\nx{i} := {conj}({e.appArg!})"
  return msg

def solveEq (s : Side) (x y : Expr) (hints : Array Expr) : M Expr := do
  tellHint (base ``KC.I_sq)
  hints.forM tellHint
  let ⟨a, h⟩ ← delta s x y
  let ⟨r, p⟩ ← reduceGoal a
  if !r.zero then throwError "kring: did not solve; remainder {← report r}"
  let z := k ``KArith.zero
  let q := useLemma ``via #[k ``KArith.Op.zero, r.val, z]
  let h' := chainProof a.val r.val (k ``KArith.Op.zero) p q
  return useLemma ``Norm.close #[chart s, x, y, a.val, h, h']

end

open Lean Meta Elab Tactic

/-- Make a proof of a K or KC equality as in `kring`, under the same
assumptions (standard arithmetic syntax etc.). Use only when the
type, hints and instances are fully resolved. Like many tactics,
we rely on the kernel, not type-checking generated terms as we go. -/
public meta def prove (type : Expr) (hints : Array Expr := #[]) (merge := false) : MetaM Expr := do
  let _ : Session := { zoom := ← synthInstance (mkConst ``Zoom), merge }
  let some (α, x, y) := type.consumeMData.headBeta.consumeMData.eq? | throwError "kring: not an equality"
  (solveEq (← side α) x y hints).run' {}

/-- Field arithmetic for K and KC; see the module docstring. -/
scoped syntax (name := kring) "kring" (atomic(" +" &"merge"))? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| kring $[+ merge%$b]? $[[$hs,*]]?) => withMainContext do
      let hints ← match hs with
        | none => pure #[]
        | some hs => hs.getElems.mapM fun h => do
          instantiateMVars (← elabTermEnsuringType h none)
      let g ← getMainGoal
      let proof ← prove (← instantiateMVars (← g.getType)) hints b.isSome
      let proof ← instantiateMVars proof
      if proof.hasExprMVar then throwError "kring: proof contains metavariables"
      g.assign proof
      replaceMainGoal []

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
