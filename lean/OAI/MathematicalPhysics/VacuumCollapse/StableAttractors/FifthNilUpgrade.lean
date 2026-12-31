module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilCosts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinPolyMore
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Using integer homogeneity for real prices

The polynomial library in `Wave.Einstein` comes with homogeneity
certificates for arbitrary integer weights given to certain variables.
Here we use them at *real* weights. We upgrade the universal property
itself (preservation of graded relations), without having to unfold the
polynomial expressions.

Idea: if an operation preserves integer-graded relations at a signature
(written in terms of independent integer variables), it also preserves
relations graded by tuples of integers. On Laurent polynomials
(monomials indexed by these tuples):

* Coefficientwise relation (at matching weights) is a flat relation.
* Being supported in monomials homogeneous in one coordinate + having
  given specialization-at-ones is an integer-graded relation.

Thus, for these polynomial operations (arrays, componentwise weights
as in `polyweights`), applying the operation to monomials gives a monomial, of matching
multiweight with coefficient given by the operation on coefficients. And
applying to related inputs we get the desired relation on this
output coefficient by using the flat relation on the polynomials.

Here we realize real weights as a specialization (sending generators to
arbitrary real numbers). The metaprogram near the bottom generates
transfer lemmas with real weights.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace RateLink

variable {ι R S : Type} [CommRing R] [CommRing S]
variable [Algebra ℚ R] [Algebra ℚ S]
variable {D : Diff ι R} {E : Diff ι S} {d : ℝ}

namespace Upgrade

open ER AddMonoidAlgebra

abbrev Multi := ℝ →₀ ℤ

def val : Multi →ₗ[ℤ] ℝ := Finsupp.linearCombination ℤ id

/-- Coordinates packaged for definitional arithmetic:
`price` computes syntactically in ℝ while `coord` computes in ℤ. -/
structure Weight where
  exponent : Multi
  price : ℝ
  coord : ℝ → ℤ
  price_eq : val exponent = price
  coord_eq (j) : exponent j = coord j

namespace Weight

def generator (a : ℝ) : Weight :=
  ⟨Finsupp.single a 1, a, fun j => Finsupp.single a 1 j, by simp [val], fun _ => rfl⟩

def zero : Weight := ⟨0, 0, fun _ => 0, map_zero _, fun _ => rfl⟩

def neg (x : Weight) : Weight :=
  ⟨-x.exponent, -x.price, fun j => -x.coord j, by simp [price_eq], by simp [coord_eq]⟩

def add (x y : Weight) : Weight :=
  ⟨x.exponent + y.exponent, x.price + y.price, fun j => x.coord j + y.coord j,
    by simp [price_eq], by simp [coord_eq]⟩

def sub (x y : Weight) : Weight :=
  ⟨x.exponent - y.exponent, x.price - y.price, fun j => x.coord j - y.coord j,
    by simp [price_eq], by simp [coord_eq]⟩

def left (n : ℕ) (x : Weight) : Weight :=
  ⟨n • x.exponent, n * x.price, fun j => n * x.coord j,
    by rw [map_nsmul, price_eq, nsmul_eq_mul],
    by intro j; rw [Finsupp.smul_apply, coord_eq, nsmul_eq_mul]⟩

def leftNeg (n : ℕ) (x : Weight) : Weight :=
  ⟨-(n • x.exponent), -n * x.price, fun j => -n * x.coord j,
    by rw [map_neg, map_nsmul, price_eq, nsmul_eq_mul, neg_mul],
    by intro j; rw [Finsupp.neg_apply, Finsupp.smul_apply, coord_eq, nsmul_eq_mul, neg_mul]⟩

def right (x : Weight) (n : ℕ) : Weight :=
  ⟨n • x.exponent, x.price * n, fun j => x.coord j * n,
    by rw [map_nsmul, price_eq, nsmul_eq_mul, mul_comm],
    by intro j; rw [Finsupp.smul_apply, coord_eq, nsmul_eq_mul, mul_comm]⟩

end Weight

def mono (w : Weight) (x : R) : R[Multi] := single w.exponent x

variable (P : RateLink d D E)

def flat : PolyRel Unit R[Multi] S[Multi] where
  rel _ f y := ∀ i, P.rel (val i) ((f ()).coeff i) (y.coeff i)
  zero _ _ := P.zero'
  add h k i := (h i).add (k i)
  rat q i := by
    classical
    change P.rel (val i) ((single 0 (algebraMap ℚ R q)).coeff i)
      ((single 0 (algebraMap ℚ S q)).coeff i)
    rw [coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split
    · subst i; rw [map_zero]; exact P.rat' q
    · exact P.zero'
  mul {d e f g a b} h k i := by
    classical
    rw [coeff_mul_apply_left, coeff_mul_apply_left]
    let s := (f ()).coeff.support ∪ a.coeff.support
    rw [Finsupp.sum_of_support_subset _ (show _ ⊆ s from Finset.subset_union_left),
        Finsupp.sum_of_support_subset _ (show _ ⊆ s from Finset.subset_union_right)]
    · refine rel.sum _ fun j _ => ?_
      have := (h j).mul (k (-j+i))
      rwa [← map_add, add_neg_cancel_left] at this
    · exact fun _ _ => zero_mul _
    · exact fun _ _ => zero_mul _

lemma flat_mono (w : Weight) (x : R) (y : S) (h : P.rel w.price x y) :
    (flat P).rel (w.coord 0) (fun _ => mono w x) (mono w y) := by
  intro i
  classical
  rw [mono, mono, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split
  · subst i; rw [w.price_eq]; exact h
  · exact P.zero'

variable (R)

def aug : R[Multi] →ₐ[R] R := lift R R Multi 1

omit [Algebra ℚ R] in
lemma aug_single (e : Multi) (x : R) : aug R (single e x) = x := by
  rw [aug, lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]

def axis (j : ℝ) : PolyRel Unit R[Multi] R where
  rel d f x := aug R (f ()) = x ∧ ∀ i : Multi, i j ≠ d → (f ()).coeff i = 0
  zero _ := ⟨map_zero _, fun _ _ => rfl⟩
  add h k :=
    ⟨by rw [map_add, h.1, k.1], fun i hi =>
      (congrArg₂ (· + ·) (h.2 i hi) (k.2 i hi)).trans (zero_add _)⟩
  rat q := by
    refine ⟨aug_single R 0 _, fun i hi => ?_⟩
    change (single 0 (algebraMap ℚ R q)).coeff i = 0
    rw [coeff_single, Finsupp.single_eq_of_ne]
    rintro rfl
    exact hi rfl
  mul {d e _ _ _ _} h k := by
    refine ⟨by rw [map_mul, h.1, k.1], fun i hi => ?_⟩
    rw [coeff_mul_apply_left]
    refine Finset.sum_eq_zero fun u _ => ?_
    beta_reduce
    by_cases hd : u j = d
    · have he : (-u+i) j ≠ e := by rw [Finsupp.add_apply, Finsupp.neg_apply, hd]; omega
      rw [k.2 _ he, mul_zero]
    · rw [h.2 _ hd, zero_mul]

lemma axis_mono (j : ℝ) (w : Weight) (x : R) :
    (axis R j).rel (w.coord j) (fun _ => mono w x) x := by
  refine ⟨aug_single R _ _, fun i hi => ?_⟩
  rw [mono, coeff_single, Finsupp.single_eq_of_ne]
  rintro rfl
  exact hi (w.coord_eq j)

lemma axis_ext (w : Weight) (x : R) (p : R[Multi])
    (h : ∀ j, (axis R j).rel (w.coord j) (fun _ => p) x) :
    p.coeff w.exponent = x := by
  classical
  have e : p = single w.exponent (p.coeff w.exponent) := by
    ext i
    rw [coeff_single, Finsupp.single_apply]
    split
    · subst i; rfl
    · rename_i ne
      obtain ⟨j, hj⟩ : ∃ j, i j ≠ w.coord j := by
        by_contra! a
        exact ne (Finsupp.ext fun j => (w.coord_eq j).trans (a j).symm)
      exact (h j).2 i hj
  have := (h 0).1
  rwa [e, aug_single] at this

variable {R}

lemma upgrade (w : Weight) (x : R) (y : S) (p : R[Multi]) (q : S[Multi])
    (f : (flat P).rel (w.coord 0) (fun _ => p) q)
    (l : ∀ j, (axis R j).rel (w.coord j) (fun _ => p) x)
    (r : ∀ j, (axis S j).rel (w.coord j) (fun _ => q) y) :
    P.rel w.price x y := by
  have := f w.exponent
  rwa [w.price_eq, axis_ext _ _ _ _ l, axis_ext _ _ _ _ r] at this

end Upgrade
end RateLink
end
end

public meta section

/-! ## Produce a real-weight transfer lemma from its integer version.

We read certificates with the argument layout from `polyweights`:
base parameters, relation, weight parameters,
triples (left input, right input, hypothesis),
output indices. The indices are of fixed types.
The generated lemma uses `RateLink`, and marks left and right inputs
implicit.

We generate proof terms directly, to save repetitive elaboration. Template:

* `start`: set up three simultaneous applications of the certificate,
  for flat relation and for each axis relation (at variable coordinate j).
  For weight parameters, specialize to the appropriate coordinate of
  the generator.
* `triples`: for each argument, add binders l, r, h to the new telescope:
  left and right inputs and real-price link hypothesis. Feed corresponding
  triples to all three applications:
  * monomial-l, monomial-r, flat relation (by h)
  * monomial-l, l, axis relation
  * monomial-r, r, axis relation
* `done`: conclude by `upgrade`.

Grades used here are built syntactically from the parameters with zero,
addition/subtraction/negation and multiplication by counts (cast of a
natural determined by component index, or numeral ≥2). We can also
handle left factors with a minus sign, for negative multiplicities as
in other signatures in the polynomial library.
-/

namespace RateLink.Upgrade.Gen

open ER Lean Meta

set_option autoImplicit false

private def nr : Expr := mkConst ``Real
private def unary (f : Name) := mkApp (mkConst f)
private def binary (f : Name) := mkApp2 (mkConst f)
private def neg (x : Expr) := mkAppM ``Neg.neg #[x]

private abbrev Table := Array (Expr × Expr)

/-- Read integer grade into (multiweight, price). -/
private partial def grade (vars : Table) (expr : Expr) : MetaM (Expr × Expr) := do
  let e := expr.consumeMData
  if let some (_, a) := vars.find? (fun (v, _) => v == e) then
    return (unary ``Weight.generator a, a)
  let fail := throwError "unsupported polyrel grade: {e}"
  match_expr e with
  | OfNat.ofNat _ n _ =>
    if getRawNatValue? n == some 0 then
      return (mkConst ``Weight.zero, ← mkNumeral nr 0)
    fail
  | HAdd.hAdd _ _ _ _ x y =>
    let (a, b) ← grade vars x
    let (c, d) ← grade vars y
    return (binary ``Weight.add a c, ← mkAppM ``HAdd.hAdd #[b, d])
  | HSub.hSub _ _ _ _ x y =>
    let (a, b) ← grade vars x
    let (c, d) ← grade vars y
    return (binary ``Weight.sub a c, ← mkAppM ``HSub.hSub #[b, d])
  | Neg.neg _ _ x =>
    let (a, b) ← grade vars x
    return (unary ``Weight.neg a, ← neg b)
  | HMul.hMul _ _ _ _ x y =>
    let x := x.consumeMData
    if x.isAppOfArity ``Neg.neg 3 then
      if let some (n, m) ← factor x.appArg! then
        let (a, b) ← grade vars y
        return (binary ``Weight.leftNeg n a, ← mul (← neg m) b)
    if let some (n, m) ← factor x then
      let (a, b) ← grade vars y
      return (binary ``Weight.left n a, ← mul m b)
    if let some (n, m) ← factor y then
      let (a, b) ← grade vars x
      return (binary ``Weight.right a n, ← mul b m)
    fail
  | _ => fail
where
  mul a b := mkAppM ``HMul.hMul #[a, b]
  factor (e : Expr) : MetaM (Option (Expr × Expr)) := do
    match_expr e.consumeMData with
    | Nat.cast _ _ n =>
      return some (n, ← mkAppOptM ``Nat.cast #[nr, none, n])
    | OfNat.ofNat _ n _ =>
      let some k := getRawNatValue? n | return none
      if k < 2 then return none
      return some (n, ← mkNumeral nr k)
    | _ => return none

/-- The three simultaneous partial applications of the integer rule. -/
private structure Apps where
  pair : Expr
  left : Expr
  right : Expr

/-- Algebraic context. `base` are the first eleven binders of `upgrade`.
`point` is the coordinate variable in the axis relations. -/
private structure Ctx where
  base : Array Expr
  left : Array Expr
  right : Array Expr
  rel : Expr
  point : Expr
  vars : Table
  conclusionMulti : Expr
  conclusionPrice : Expr

private def readRel (e : Expr) : MetaM (Expr × Expr × Expr) :=
  match_expr e.consumeMData with
  | PolyRel.rel _ _ _ _ _ _ _ _ d x y => pure (d, x, y)
  | _ => throwError "expected PolyRel.rel, saw {e}"

private def constant (e : Expr) : Expr :=
  mkLambda `u .default (mkConst ``Unit) e

private def done (b : Ctx) (indices : List LocalDecl) (tel : Array Expr) (apps : Apps) :
    MetaM (Expr × Expr) := do
  let ix := indices.toArray.map (·.toExpr)
  let telescope := tel ++ ix
  let pair := mkAppN apps.pair ix
  let left := mkAppN apps.left ix
  let right := mkAppN apps.right ix
  let (_, _, x) ← readRel (← inferType left)
  let (_, _, y) ← readRel (← inferType right)
  let (_, pUnit, q) ← readRel (← inferType pair)
  let p := pUnit.beta #[mkConst ``Unit.unit]
  let pf := mkAppN (mkAppN (mkConst ``upgrade) b.base)
    #[b.conclusionMulti, x, y, p, q, pair,
      ← mkLambdaFVars #[b.point] left, ← mkLambdaFVars #[b.point] right]
  let res := mkApp3 b.rel b.conclusionPrice x y
  return (← mkForallFVars telescope res, ← mkLambdaFVars telescope pf)

private def weight (vars : Table) (e : Expr) : MetaM (Expr × Expr) := do
  grade vars (← readRel e).1

/-- Consume bound argument triples in the `polyweights` format;
when done, the remaining binders index the result. -/
private def triples (b : Ctx) (todo : List LocalDecl)
    (tel : Array Expr) (apps : Apps) : MetaM (Expr × Expr) := do
  match todo with
  | L :: R :: H :: rest =>
    unless H.type.getForallBody.consumeMData.isAppOf ``PolyRel.rel do return ← done b todo tel apps
    let .forallE _ _ lTy _ := L.type.consumeMData | throwError "expected family"
    if lTy.hasLooseBVars then throwError "expected nondependent family"
    withLocalDecl L.userName .implicit lTy fun l =>
    withLocalDecl R.userName .implicit R.type fun r =>
    forallTelescope H.type fun indices result => do
      let (w, price) ← weight b.vars result
      let x := mkAppN l indices
      let y := mkAppN r indices
      let hTy ← mkForallFVars indices (mkApp3 b.rel price x y)
      withLocalDeclD H.userName hTy fun h => do
        let lift (args : Array Expr) (z : Expr) :=
          mkLambdaFVars indices <| mkApp2 (mkAppN (mkConst ``mono) (args.take 2)) w z
        let p ← lift b.left x
        let q ← lift b.right y
        let pair ← mkLambdaFVars indices <|
          mkApp4 (mkAppN (mkConst ``flat_mono) b.base) w x y (mkAppN h indices)
        let axisPf args z := mkLambdaFVars indices <|
          mkApp3 (mkAppN (mkConst ``axis_mono) args) b.point w z
        triples b rest (tel ++ #[l, r, h]) {
          pair := mkApp3 apps.pair (constant p) q pair
          left := mkApp3 apps.left (constant p) l (← axisPf b.left x)
          right := mkApp3 apps.right (constant q) r (← axisPf b.right y) }
  | _ => done b todo tel apps

private def start (poly : Expr) (b : Ctx) : MetaM Apps := do
  let make (rel j : Expr) : MetaM Expr := do
    let params := (← inferType rel).getAppArgs
    let coords := b.vars.map fun (_, a) =>
      binary ``Weight.coord (unary ``Weight.generator a) j
    return mkAppN poly ((params.push rel) ++ coords)
  return {
    pair := ← make (mkAppN (mkConst ``flat) b.base) (← mkNumeral nr 0)
    left := ← make (mkAppN (mkConst ``axis) (b.left.push b.point)) b.point
    right := ← make (mkAppN (mkConst ``axis) (b.right.push b.point)) b.point }

private def generate (n : Name) : MetaM (Expr × Expr) := do
  let ci ← getConstInfo n
  let poly := mkConst n (List.replicate ci.levelParams.length .zero)
  forallBoundedTelescope (← getConstInfo ``upgrade).type (some 11) fun base _ => do
    let #[i, r, s, cr, cs, ar, as', D, E, d, P] := base | throwError "upgrade arity"
    let test := mkAppN poly #[mkConst ``Unit, r, s, cr, ar, cs, as']
    forallTelescope (← inferType test) fun xs out => do
      let decls ← (xs.extract 1 xs.size).mapM fun x => x.fvarId!.getDecl
      let names := decls.takeWhile fun d => d.type.isConstOf ``Int
      let todo := decls.toList.drop names.size
      withLocalDeclsD (names.map fun z => (z.userName, fun _ => pure nr)) fun real =>
      withLocalDeclD `j nr fun point => do
        let vars := Array.zip (names.map (·.toExpr)) real
        let (w, p) ← weight vars out
        let rel := mkAppN (mkConst ``rel) #[i, r, s, cr, cs, ar, as', d, D, E, P]
        let b : Ctx := ⟨base, #[r, cr, ar], #[s, cs, as'], rel, point, vars, w, p⟩
        triples b todo (base ++ real) (← start poly b)

open Elab Command

/-- Generate `...fee` rule(s) from `...polyrel`, given the operation names.
For this project's certificates; expects the precise `polyweights` layout,
weights built as in `grade` here, fixed index types distinguishable from
the weight and hypothesis types; sets universes to 0. Assumes well-formed
inputs. Optionally tag (e.g. `fee_rules [reckon_rule lift] ...`). -/
scoped syntax "fee_rules" ("[" attr "]")? ident+ : command

elab_rules : command
| `(fee_rules $[[$a:attr]]? $ns:ident*) => do
  for n in ns do withRef n do
    let op ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
    let name := op.str "fee"
    let (type, value) ← liftTermElabM (generate (op.str "polyrel"))
    if type.hasFVar || value.hasFVar then throwError "failed abstraction"
    liftCoreM <| addDecl (.thmDecl { name, levelParams := [], type, value })
    addDeclarationRangesFromSyntax name n
    if let some a := a then
      let id := mkIdent (`_root_ ++ name)
      elabCommand (← `(attribute [$a:attr] $id))

end RateLink.Upgrade.Gen
end

public section
namespace ER
open scoped RateLink.Upgrade.Gen

fee_rules Inp.F Inp.C Inp.ein Inp.stress
  Inp.linF Inp.linC Inp.linEin Inp.cF Inp.xF
  Raw.div Raw.z Raw.B Raw.J Raw.gamma Raw.physD
  Raw.stressToF Raw.FToStress
  Raw.det Raw.adj Raw.raiseBoth

end ER

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
