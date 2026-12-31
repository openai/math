module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Knobs
public import OAI.MathematicalPhysics.NewtonianGravity.Est.RingCert.Ring
public meta import OAI.MathematicalPhysics.NewtonianGravity.Est.Ring
public meta import Lean.Meta.Tactic.NormCast

/-!
# The `knobs` tactic

Automate simple inequalities between knobs. The tactic views them successively as sparse
polynomial inequalities at the last active knob, requiring positivity of the leading
coefficient (recursively).  See the tactic docstring.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

open Filter OAI.MathematicalPhysics.NewtonianGravity.Est
open OAI.MathematicalPhysics.NewtonianGravity.Est.RingCert (P)

/-! ## Positivity by leading coefficient -/

noncomputable def Positive (f : Knobs → ℝ) : Prop := ∀ᶠ k in hierarchy, 0 < f k

theorem positive (f : Knobs → ℝ) (h : ∀ k, 0 < f k) : Positive f :=
  Eventually.of_forall h

def Rising (i : ℕ) (x : Knobs → ℝ) :=
  ∀ k, Tendsto (fun l => x (hybrid i k l)) hierarchy atTop

theorem riseHi (i : ℕ) : Rising i (fun k => k.hi i) := by
  intro k
  simpa only [Knobs.hi, Knobs.hiq, hybrid_ge le_rfl] using tendsto_knob_hi i

theorem riseOrd (i : ℕ) : Rising i (fun k => k.ord i) := by
  intro k
  simp only [Knobs.ord, Knobs.hiq, hybrid_ge le_rfl]
  exact tendsto_atTop.2 fun r =>
    (tendsto_atTop.mp (tendsto_knob_ord i) ⌈r⌉₊).mono fun _ => Nat.ceil_le.mp

/-- On freezing earlier knobs, even a small multiple of `x^d` dominates `-f`. -/
def Lower (i : ℕ) (x : Knobs → ℝ) (d : ℕ) (f : Knobs → ℝ) : Prop :=
  Rising i x → ∀ (k : Knobs) (ε : ℝ), 0 < ε →
  ∀ᶠ l in hierarchy, -f (hybrid i k l) < x (hybrid i k l) ^ d * ε

theorem lowerBase (i : ℕ) (x : Knobs → ℝ) (d : ℕ) (f : Knobs → ℝ)
    (dep : ∀ k l, f (hybrid i k l) = f k) : Lower i x (d + 1) f := by
  intro r k ε hp
  have hx := tendsto_atTop.mp (r k) 1
  filter_upwards [hx, (r k).eventually (eventually_gt_atTop (-f k / ε))] with l hx hx'
  rw [dep]
  exact (div_lt_iff₀ hp).mp (hx'.trans_le (le_self_pow₀ hx (Nat.succ_ne_zero d)))

theorem lowerStep (i : ℕ) (x : Knobs → ℝ) (n m : ℕ) (a b : Knobs → ℝ)
    (dep : ∀ k l, a (hybrid i k l) = a k) (h : Lower i x (n + m.succ) b) :
    Lower i x (n + m.succ) (fun k => P (x k) n (a k) (b k)) := by
  intro r k ε hp
  filter_upwards [lowerBase i x m a dep r k (ε / 2) (half_pos hp),
    h r k (ε / 2) (half_pos hp), tendsto_atTop.mp (r k) 0] with l ha hb hx
  rw [P, neg_add, ← mul_neg]
  have ha' := mul_le_mul_of_nonneg_left ha.le (pow_nonneg hx n)
  rw [← mul_assoc, ← pow_add] at ha'
  exact (add_lt_add_of_le_of_lt ha' hb).trans_eq (by rw [← mul_add, add_halves])

theorem leading (i : ℕ) (x : Knobs → ℝ) (n : ℕ) (a b : Knobs → ℝ)
    (r : Rising i x) (dep : ∀ k l, a (hybrid i k l) = a k)
    (ha : Positive a) (h : Lower i x n b) :
    Positive (fun k => P (x k) n (a k) (b k)) := by
  apply (hierarchy_split i).mpr
  refine ha.mono fun k hk => (h r k _ hk).mono fun _ hl => ?_
  dsimp only [P]
  rw [dep]
  exact neg_lt_iff_pos_add.mp hl

/-! ## Fractions -/

structure Rep (x n d : ℝ) : Prop where
  eq : x = n / d
  pos : 0 < d

namespace Rep

theorem val (x : ℝ) : Rep x x 1 := ⟨(div_one _).symm, zero_lt_one⟩

theorem neg (x n d : ℝ) (h : Rep x n d) : Rep (-x) (-n) d :=
  ⟨by rw [h.eq, neg_div], h.pos⟩

theorem inv (x n d : ℝ) (h : Rep x n d) (hx : 0 < x) : Rep x⁻¹ d n :=
  ⟨by rw [h.eq, inv_div], (div_pos_iff_of_pos_right h.pos).mp (h.eq ▸ hx)⟩

theorem add (x n d y m e : ℝ) (h : Rep x n d) (hy : Rep y m e) :
    Rep (x + y) (n * e + d * m) (d * e) :=
  ⟨by rw [h.eq, hy.eq, div_add_div _ _ h.pos.ne' hy.pos.ne'], mul_pos h.pos hy.pos⟩

theorem same (x n d y m : ℝ) (h : Rep x n d) (hy : Rep y m d) :
    Rep (x + y) (n + m) d :=
  ⟨by rw [h.eq, hy.eq, add_div], h.pos⟩

theorem mul (x n d y m e : ℝ) (h : Rep x n d) (hy : Rep y m e) :
    Rep (x * y) (n * m) (d * e) :=
  ⟨by rw [h.eq, hy.eq, div_mul_div_comm], mul_pos h.pos hy.pos⟩

theorem pow (x n d : ℝ) (k : ℕ) (h : Rep x n d) : Rep (x ^ k) (n ^ k) (d ^ k) :=
  ⟨by rw [h.eq, div_pow], pow_pos h.pos k⟩

theorem lo (k : Knobs) (i : ℕ) : Rep (k.lo i) 1 (k.hi i) :=
  ⟨(k.lo_eq_inv i).trans (one_div _).symm, k.hi_pos i⟩

end Rep

theorem solved (a b n d p : Knobs → ℝ)
    (rep : ∀ k, Rep (b k + -a k) (n k) (d k))
    (eq : ∀ k, n k = p k)
    (hp : Positive p) : ∀ᶠ k in hierarchy, a k < b k :=
  hp.mono fun k hk => sub_pos.mp <|
    (div_pos (hk.trans_eq (eq k).symm) (rep k).pos).trans_eq (rep k).eq.symm

theorem same (a b n d : Knobs → ℝ)
    (rep : ∀ k, Rep (b k + -a k) (n k) (d k))
    (eq : ∀ k, n k = 0) : ∀ᶠ k in hierarchy, a k = b k :=
  Eventually.of_forall fun k => (sub_eq_zero.mp ((rep k).eq.trans (by rw [eq, zero_div]))).symm

theorem relaxPos (a b : Knobs → ℝ) (h : ∀ᶠ k in hierarchy, a k < b k) :
    ∀ᶠ k in hierarchy, a k ≤ b k := h.mono fun _ => le_of_lt

theorem relaxEq (a b : Knobs → ℝ) (h : ∀ᶠ k in hierarchy, a k = b k) :
    ∀ᶠ k in hierarchy, a k ≤ b k := h.mono fun _ => le_of_eq

noncomputable def castOrd (k : Knobs) (i : ℕ) : ℝ := k.ord i

theorem sciTrue (m e : ℕ) :
    (OfScientific.ofScientific m true e : ℝ) = (m : ℝ) / ((10 ^ e : ℕ) : ℝ) := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl, NNRat.cast_divNat]

theorem sciFalse (m e : ℕ) :
    (OfScientific.ofScientific m false e : ℝ) = ((m * 10 ^ e : ℕ) : ℝ) := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_right Bool.false_ne_true, NNRat.cast_natCast]

/-- Nonnegative, or positive if the flag is true. -/
def Good (strict : Bool) (x : ℝ) := bif strict then 0 < x else 0 ≤ x

private theorem Good.nonneg {strict : Bool} {x : ℝ} (h : Good strict x) : 0 ≤ x := by
  cases strict
  · exact h
  · exact le_of_lt h

theorem goodZero : Good false (RingCert.C ⟨0, 0, 0⟩) := by simp [Good, RingCert.C]

theorem goodP (x : ℝ) (n : ℕ) (a b : ℝ) (s t u : Bool)
    (hx : Good s x) (ha : Good t a) (hb : Good u b) :
    Good (u || (s && t)) (P x n a b) := by
  have h := mul_nonneg (pow_nonneg hx.nonneg n) ha.nonneg
  cases u
  · have h' := add_nonneg h hb.nonneg
    cases s; exact h'
    cases t; exact h'
    exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos hx n) ha) hb
  · exact add_pos_of_nonneg_of_pos h hb

inductive Cmp | lt | le | eq

def Cmp.rel {α : Type} [LE α] [LT α] : Cmp → α → α → Prop
  | .lt => (· < ·)
  | .le => (· ≤ ·)
  | .eq => (· = ·)

theorem castNat (c : Cmp) (a b : Knobs → ℕ) (x y : Knobs → ℝ)
    (hx : ∀ k, ↑(a k) = x k) (hy : ∀ k, ↑(b k) = y k)
    (h : ∀ᶠ k in hierarchy, c.rel (x k) (y k)) :
    ∀ᶠ k in hierarchy, c.rel (a k) (b k) := by
  refine h.mono fun k hk => ?_
  rw [← hx, ← hy] at hk
  cases c
  · exact Nat.cast_lt.mp hk
  · exact Nat.cast_le.mp hk
  · exact Nat.cast_inj.mp hk

theorem castRat (c : Cmp) (a b : Knobs → ℚ) (x y : Knobs → ℝ)
    (hx : ∀ k, ↑(a k) = x k) (hy : ∀ k, ↑(b k) = y k)
    (h : ∀ᶠ k in hierarchy, c.rel (x k) (y k)) :
    ∀ᶠ k in hierarchy, c.rel (a k) (b k) := by
  refine h.mono fun k hk => ?_
  rw [← hx, ← hy] at hk
  cases c
  · exact Rat.cast_lt.mp hk
  · exact Rat.cast_le.mp hk
  · exact Rat.cast_inj.mp hk

theorem conj (p q : Knobs → Prop) (hp : ∀ᶠ k in hierarchy, p k)
    (hq : ∀ᶠ k in hierarchy, q k) : ∀ᶠ k in hierarchy, p k ∧ q k :=
  eventually_and.mpr ⟨hp, hq⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
end

public meta section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

open OAI.MathematicalPhysics.NewtonianGravity.Est

open Lean Meta

/-! ## Proof-emitting fraction arithmetic
Carry numerator and denominator as `RN` expressions (which carry their own proofs of
normalization). Invariant: `Rep x n.raw d.raw`, with proof omitted for trivial denominator. -/

private structure Frac where
  x : Expr
  n : RN
  d : RN
  proof? : Option Expr
  deriving Inhabited

private def Frac.plain (n : RN) : Frac := ⟨n.raw, n, .one, none⟩

private def Frac.proof (a : Frac) : Expr :=
  if let some p := a.proof? then p else mkApp (mkConst ``Rep.val) a.x

private def Frac.doOp (a : Frac) (name : Name) : Expr :=
  mkApp3 (mkConst name) a.x a.n.raw a.d.raw

private def Frac.doBinary (a b : Frac) (name : Name) : Option Expr :=
  some (mkApp5 (a.doOp name) b.x b.n.raw b.d.raw a.proof b.proof)

private def Frac.neg (a : Frac) : Frac :=
  ⟨mkApp (mkConst ``RingCert.neg) a.x, a.n.neg, a.d,
    a.proof?.map (mkApp (a.doOp ``Rep.neg))⟩

private def Frac.inv (a : Frac) (hx : Expr) : Frac :=
  ⟨mkApp (mkConst ``RingCert.inv) a.x, a.d, a.n,
    some (mkApp2 (a.doOp ``Rep.inv) a.proof hx)⟩

private def Frac.add (a b : Frac) : Frac := Id.run do
  if a.proof?.isNone && b.proof?.isNone then return .plain (a.n.add b.n)
  let x := mkApp2 (mkConst ``RingCert.plus) a.x b.x
  if a.d.raw == b.d.raw then
    return ⟨x, a.n.add b.n, a.d,
      some (mkApp4 (a.doOp ``Rep.same) b.x b.n.raw a.proof b.proof)⟩
  return ⟨x, (a.n.mul b.d).add (a.d.mul b.n), a.d.mul b.d, a.doBinary b ``Rep.add⟩

private def Frac.mul (a b : Frac) : Frac :=
  let n := a.n.mul b.n
  if a.proof?.isNone && b.proof?.isNone then .plain n else
  ⟨mkApp2 (mkConst ``RingCert.times) a.x b.x, n, a.d.mul b.d, a.doBinary b ``Rep.mul⟩

private def Frac.pow (a : Frac) (m : Nat) : Frac :=
  let n := a.n.pow m
  if a.proof?.isNone then .plain n else
  let k := mkRawNatLit m
  ⟨mkApp2 (mkConst ``RingCert.pow) a.x k, n, a.d.pow m, some (mkApp2 (a.doOp ``Rep.pow) k a.proof)⟩

/-! ## Reification -/

-- Larger variable indices outermost in RN. Knobs outside other variables.
private def rankBase := 2 ^ 20

private def rankVar (i : Nat) (int : Bool) := rankBase + 2 * i + int.toNat

private def highK (k : Expr) (i : Nat) (int : Bool) :=
  mkApp2 (mkConst (if int then ``castOrd else ``Knobs.hi)) k (mkRawNatLit i)

private abbrev M := StateT (Std.HashMap Expr Nat) MetaM

private def opaqueAtom (x : Expr) : M Frac := do
  let s ← get
  let i := s.size
  let u := if let some j := s[x]? then j else i
  if u == i then
    if i ≥ rankBase then throwError "too many atoms"
    set (s.insert x u)
  return .plain (.atom u x)

private partial def normalizeBase (x : Expr) (i : Nat) : MetaM Expr := do
  let x ← whnfR x
  unless x.isAppOfArity ``hybrid 3 do return x
  let some j ← getNatValue? x.appFn!.appFn!.appArg! | return x
  normalizeBase (if i < j then x.appFn!.appArg! else x.appArg!) i

private def asKnob (k opaqueVal x : Expr) (int low : Bool) : M Frac := do
  let some i ← getNatValue? x.appArg! | opaqueAtom opaqueVal
  unless k == (← normalizeBase x.appFn!.appArg! i) do return ← opaqueAtom opaqueVal
  let hi := RN.atom (rankVar i int) (highK k i int)
  if low then
    let x' := mkApp2 (mkConst ``Knobs.lo) k (mkRawNatLit i)
    return ⟨x', .one, hi, some (mkApp2 (mkConst ``Rep.lo) k (mkRawNatLit i))⟩
  return .plain hi

private def asSci (x : Expr) : M Frac := do
  let some m ← getNatValue? x.appFn!.appFn!.appArg! | opaqueAtom x
  let some e ← getNatValue? x.appArg! | opaqueAtom x
  if e > 500 then return ← opaqueAtom x
  let d := x.appFn!.appArg!
  let pf (name : Name) := mkApp2 (mkConst name) (mkRawNatLit m) (mkRawNatLit e)
  if d.isConstOf ``Bool.true then
    let y := (RN.natCast m).mul (RN.natCast (10 ^ e)).invConst
    return .plain (y.replace x (pf ``sciTrue))
  if d.isConstOf ``Bool.false then
    return .plain ((RN.natCast (m * 10 ^ e)).replace x (pf ``sciFalse))
  opaqueAtom x

private def asInv (x : Expr) (a : Frac) : M Frac := do
  if a.proof?.isNone && a.n.constant?.isSome then return .plain a.n.invConst
  if let some (true, h) ← (try? (Mathlib.Meta.Positivity.bestResult x) : MetaM _) then
    return a.inv (← instantiateMVars h)
  opaqueAtom (mkApp (mkConst ``RingCert.inv) x)

/-- Size heuristic to guard against combinatorial explosions on non-sparse input. -/
private def small (x : RN) (n : Nat) : Bool :=
  if n > 10000 then false else
  let ms := x.monomials
  let k := ms.length
  k ≤ 32 && (n ≤ 1 || (n + 1) ^ (k - 1) ≤ 256 ||
    (n ≤ 10 && k ^ n ≤ 512)) &&
    ms.all fun (q, _) => (q.num.natAbs.log2 + q.den.log2) * n ≤ 20000

private def guarded (x : Frac) (n : Nat := 1) : M Frac := do
  unless small x.n n && small x.d n do
    throwError "large polynomial expansion (expected sparse input)"
  return x

private partial def parse (k x : Expr) : M Frac := do
  let e ← whnfR x
  let act : M Frac := do
    match_expr e with
    | HAdd.hAdd _ _ _ _ a b => return (← parse k a).add (← parse k b)
    | HSub.hSub _ _ _ _ a b => return (← parse k a).add (← parse k b).neg
    | HMul.hMul _ _ _ _ a b => return (← parse k a).mul (← parse k b)
    | HDiv.hDiv _ _ _ _ a b => return (← parse k a).mul (← asInv b (← parse k b))
    | Neg.neg _ _ a => return (← parse k a).neg
    | Inv.inv _ _ a => asInv a (← parse k a)
    | HPow.hPow _ β _ _ a n =>
      if ← withReducible <| isDefEq β (mkConst ``Nat) then
        if let some p ← getNatValue? n then
          return (← guarded (← parse k a) p).pow p
      opaqueAtom e
    | OfNat.ofNat _ n _ =>
      if let some p ← getNatValue? n then return .plain (.natLit p)
      opaqueAtom e
    | OfScientific.ofScientific _ _ _ _ _ => asSci e
    | Knobs.hi _ _ => asKnob k e e false false
    | Knobs.lo _ _ => asKnob k e e false true
    | NatCast.natCast _ _ a =>
      let v ← whnfR a
      if let some p ← getNatValue? v then return .plain (.natCast p)
      if v.isAppOf ``Knobs.ord then asKnob k x v true false else opaqueAtom x
    | RatCast.ratCast _ _ a =>
      let v ← whnfR a
      if v.isAppOf ``Knobs.hiq then asKnob k x v false false
      else if v.isAppOf ``Knobs.loq then asKnob k x v false true
      else opaqueAtom x
    | _ => opaqueAtom e
  guarded (← act)

/-! ## Assemble proofs of positivity of normal forms -/

private def pfGood : RN.NF → MetaM (Bool × Expr)
  | .coeff q _ =>
    if q > 0 then pure (true, RN.rat_pos q)
    else if q == 0 then pure (false, mkConst ``goodZero)
    else throwError "negative leading coefficient"
  | .cons _ x n a b _ => do
    let (s, hx) ← Mathlib.Meta.Positivity.bestResult x
    let (t, ha) ← pfGood a
    let (u, hb) ← pfGood b
    return (u || (s && t), mkAppN (mkConst ``goodP)
      #[x, mkRawNatLit n, a.e, b.e, toExpr s, toExpr t, toExpr u, ← instantiateMVars hx, ha, hb])

private def lam (k e : Expr) := mkLambda `k .default (mkConst ``Knobs) (e.abstract #[k])

/-- Check that an expression depends only on knobs strictly earlier than a given rank. -/
private def dep (k i e : Expr) : MetaM Expr := do
  withLocalDeclD `l (mkConst ``Knobs) fun l => do
    let e' := e.replaceFVar k (mkApp3 (mkConst ``hybrid) i k l)
    unless e' == e || (← isDefEq e' e) do
      throwError "coefficient not visibly independent of rank {i}:\n{e}"
    return lam k (lam l (mkApp (mkConst ``RingCert.refl) e))

-- Prove Lower for a normal form of degree < d in the leading variable.
private partial def pfLower (k i x : Expr) (v d : Nat) (p : RN.NF) : MetaM Expr := do
  if let .cons j _ n a b _ := p then
    if j == v then
      return mkApp8 (mkConst ``lowerStep) i x (mkRawNatLit n) (mkRawNatLit (d - n - 1))
        (lam k a.e) (lam k b.e) (← dep k i a.e) (← pfLower k i x v d b)
  return mkApp5 (mkConst ``lowerBase) i x (mkRawNatLit (d - 1)) (lam k p.e) (← dep k i p.e)

-- Recursively check positivity of the leading coefficient; rest is Lower.
private partial def pfPositive (k : Expr) (p : RN.NF) : MetaM Expr := do
  if let .cons v x n a b _ := p then
    if v ≥ rankBase then
      let i := mkRawNatLit ((v - rankBase) / 2)
      let r := mkApp (mkConst (if v % 2 == 0 then ``riseHi else ``riseOrd)) i
      let X := lam k x
      return mkApp9 (mkConst ``leading) i X (mkRawNatLit n) (lam k a.e) (lam k b.e) r
        (← dep k i a.e) (← pfPositive k a) (← pfLower k i X v n b)
  let (true, h) ← pfGood p | throwError "nonnegative but need positive leading coefficient"
  return mkApp2 (mkConst ``positive) (lam k p.e) (lam k h)

/-! ## Tactic -/

private def pfReal (k x y : Expr) (rel : Name) : MetaM Expr := do
  let comp : M Frac := do return (← parse k y).add (← parse k x).neg
  let f ← comp.run' {}
  let a := lam k x
  let b := lam k y
  let n := lam k f.n.raw
  let d := lam k f.d.raw
  let h := lam k f.proof
  if f.n.constant? == some 0 then
    if rel == ``Cmp.lt then throwError "both sides normalize to the same value"
    let pf := mkApp6 (mkConst ``same) a b n d h (lam k (f.n.eq .zero))
    return if rel == ``Cmp.eq then pf else mkApp3 (mkConst ``relaxEq) a b pf
  if rel == ``Cmp.eq then throwError "not an identity"
  let pf := mkApp8 (mkConst ``solved) a b n d (lam k f.n.nf.e) h (lam k f.n.proof)
    (← pfPositive k f.n.nf)
  return if rel == ``Cmp.lt then pf else mkApp3 (mkConst ``relaxPos) a b pf

private def pfGoal (k ty x y : Expr) (rel : Name) : MetaM Expr := do
  let r := mkConst ``Real
  if ← isDefEq ty r then return ← pfReal k x y rel
  let (cast, thm) ←
    if ← isDefEq ty (mkConst ``Nat) then pure (``Nat.cast, ``castNat)
    else if ← isDefEq ty (mkConst ``Rat) then pure (``Rat.cast, ``castRat)
    else throwError "expected comparison in ℝ, ℕ or ℚ"
  let ctx ← Simp.mkContext (simpTheorems := #[← NormCast.pushCastExt.getTheorems])
  let push z := do
    let (s, _) ← simp (← mkAppOptM cast #[some r, none, some z]) ctx
    return (← instantiateMVars s.expr, lam k (← instantiateMVars (← s.getProof)))
  let (a, hx) ← push x
  let (b, hy) ← push y
  return mkApp8 (mkConst thm) (mkConst rel) (lam k x) (lam k y) (lam k a) (lam k b)
    hx hy (← pfReal k a b rel)

private partial def prove (k goal : Expr) : MetaM Expr := do
  match_expr ← whnfR goal with
  | LT.lt ty _ x y => pfGoal k ty x y ``Cmp.lt
  | LE.le ty _ x y => pfGoal k ty x y ``Cmp.le
  | Eq ty x y => pfGoal k ty x y ``Cmp.eq
  | And p q => return mkApp4 (mkConst ``conj) (lam k p) (lam k q) (← prove k p) (← prove k q)
  | _ => throwError "expected comparison: {goal}"

open Elab Tactic

/--
Closes goals `∀ᶠ k in hierarchy, a < b` etc. (also conjunctions) in ℝ (also ℕ, ℚ
by casting). E.g.:

```lean
example : ∀ᶠ k in hierarchy, k.η + 100 * k.ρ / k.b * k.b < 0.1 * k.A := by knobs
```

* For simple arithmetic **sparse after expansion and clearing denominators**.
  (Size guards, e.g. some expansions limited to 32 monomials.) Inverses of constants
  or of positive terms (`positivity`). Literal knob indices; don't mix `ord` and
  `hi/lo` at the same rank. Assumes standard homogeneous operations and instances.
  Can produce invalid terms outside those assumptions (such a failure may only
  be detected at kernel checking). Use on modest inputs even with the guards.
* Recursive sign test by leading coefficient at the last knob. Can handle opaque
  terms (like a parameter, or even a function of the earlier knobs; use `positivity`
  for those in final leading coefficient); checks coefficients don't depend on
  this or later ranks via definitional equality after `hybrid`.
* Try unfolding definitions (reducible whnf is automatic to see knobs).
  In ℝ goals, use `push_cast` first if arithmetic inside casts.
-/
elab &"knobs" : tactic =>
  closeMainGoalUsing `knobs fun target _ => do
    let_expr Filter.Eventually ty p f := ← whnfR (← instantiateMVars target)
      | throwError "expected Eventually"
    unless ← isDefEq ty (mkConst ``Knobs) <&&> isDefEq f (mkConst ``hierarchy) do
      throwError "expected hierarchy"
    if p.hasExprMVar then throwError "goal contains metavariables"
    withLocalDeclD `k (mkConst ``Knobs) fun k => prove k (mkApp p k)

end OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
