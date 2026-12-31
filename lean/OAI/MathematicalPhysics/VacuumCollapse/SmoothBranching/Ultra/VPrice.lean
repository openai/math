module

public import Mathlib.Analysis.Matrix.Normed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Growth and price tactics: matrix and difference norms

Optional tactic extension of `Ultra.VGrow` and `Ultra.Price`. See those files; in particular hints are **explicit**
proof terms.

* `mvbound [h₁,h₂,...]`: given hints `x ≲ r` for some real-valued `x`
  (typically `x` is a norm `‖v‖`), estimate another expression. Goal
  `y ≲ s`; also budgeted `≲[b]` (same budget or plain `≲` in hints).
  Cheap-ish: direct proof down the syntax tree, estimating a scale.
  If the resulting scale doesn't exactly match `s`, **leaves a subgoal**
  comparing scales (in the plain case, now in `Budget.base`). Use e.g.
  `ugrow` or `aprice` on this residual arithmetic.
* `mvgrow [h₁,h₂,...]`: solve via linear programming as in `vgrow`,
  with more matrix/vector rules triggered automatically.
* `avprice [h₁,h₂,...]`: solve via `aprice` with the same hook as `mvgrow`
  (including vector norm rules). Like `vgrow` it can also accept vector
  equality/non-equality at top level of a hint or right inside its
  `Ev`, turning these into norm comparisons; unlike `vgrow` no cube hints.
  `Reflect.VPrice` adds `vprice` also with slot arithmetic.
* Suffix `!` on any of these tactic names: use difference bounds where
  possible (not the `vgrow!` reverse triangles).

See examples at end. Scope and limitations:

* Vector norm rules of `vgrow`, and also dot product, matrix multiplication,
  mulVec, vecMul, transposes, diagonal, star, row/column, evaluation
  at an index of an array (heuristic, tries a last argument if no other
  rule matches). Elementwise matrix norms; matrix rules can accrue
  factors of dimensions (typically standard).
* With `!`, for `‖a-b‖` with `a`, `b` built by the same operation, tries
  for a difference upper bound instead of a triangle. E.g.
  `‖A *ᵥ x - B *ᵥ y‖` via `‖A‖ * ‖x-y‖ + ‖A-B‖ * ‖y‖` (in that
  orientation, times the inner dimension). Supports some basic algebra,
  matrix operations, projection to common entry; not powers or division.
* Like `vgrow`/`aprice`, syntax dependent and incomplete. Rules aimed at
  standard notation, types and instances, can miss; beware defeq costs.
  Use with fully elaborated hints. LP tactics can be expensive on large
  expressions / many hints. They trigger on opaque atoms, thus e.g.
  not on `‖a-b‖` for `a`, `b` real (can sometimes use `dist a b` instead).
* `mvbound`/`mvbound!` *do* trigger on real-valued norms, so e.g.
  use `‖a-b‖` there. They try to use a rule with left side the norm
  encountered, then continue down the expression. They only recurse
  at norms and real `+`, `*`, absolute value (and even some norm rules can
  produce other arithmetic); at an opaque term use that term itself as
  scale. Also shortcut to scale 1 on standard-looking values.
  To guide the estimate, supply hints with left side syntactically matching
  a term to be estimated (then that branch stops with the hinted scale).
  Prefer literal norm notation `‖v‖` (even if real-valued `v`), particularly
  for the arguments of norm-estimated operations. Head beta reduction,
  no unfolding of definitions or lets. This tactic doesn't look at the
  goal scale during the estimate at all; try it and see that last
  comparison before deciding what arithmetic to use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice

set_option autoImplicit false

open scoped Grow

open Matrix
open scoped Matrix.Norms.Elementwise

section

/-! ## Matrix entries and norms -/

public section

variable {R l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

section
variable [SeminormedAddCommGroup R]

lemma row (A : Matrix m n R) (i : m) : ‖A i‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ =>
    A.norm_entry_le_entrywise_sup_norm

lemma col (A : Matrix m n R) (j : n) : ‖A.col j‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ =>
    A.norm_entry_le_entrywise_sup_norm

lemma entry (f : m → R) (i : m) : ‖f i‖ ≤ ‖f‖ := norm_le_pi_norm f i

lemma of (f : m → n → R) : ‖Matrix.of f‖ = ‖f‖ := rfl

end

section
variable [NonUnitalSeminormedRing R]

lemma dot (x y : n → R) :
    ‖x ⬝ᵥ y‖ ≤ (Fintype.card n : ℝ) * (‖x‖ * ‖y‖) := by
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact (norm_sum_le _ _).trans <| Finset.sum_le_card_nsmul _ _ _ fun i _ =>
    (norm_mul_le _ _).trans <| mul_le_mul (entry _ _) (entry _ _) (norm_nonneg _) (norm_nonneg _)

lemma mat (A : Matrix l m R) (B : Matrix m n R) :
    ‖A * B‖ ≤ (Fintype.card m : ℝ) * (‖A‖ * ‖B‖) := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  refine (dot (A i) (B.col j)).trans ?_
  gcongr
  · exact row _ _
  · exact col _ _

lemma act (A : Matrix m n R) (x : n → R) :
    ‖A *ᵥ x‖ ≤ (Fintype.card n : ℝ) * (‖A‖ * ‖x‖) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  refine (dot (A i) x).trans ?_
  gcongr
  exact row _ _

lemma coact (x : m → R) (A : Matrix m n R) :
    ‖x ᵥ* A‖ ≤ (Fintype.card m : ℝ) * (‖x‖ * ‖A‖) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  refine (dot x (A.col j)).trans ?_
  gcongr
  exact col _ _

end

/-! ## Difference bounds -/

section
variable {X Y Z : Type*}
  [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]

lemma sub_add (x y z w : X) :
    ‖(x + y) - (z + w)‖ ≤ ‖x - z‖ + ‖y - w‖ := by
  simpa only [dist_eq_norm] using dist_add_add_le x y z w

lemma sub_sub (x y z w : X) :
    ‖(x - y) - (z - w)‖ ≤ ‖x - z‖ + ‖y - w‖ := by
  simpa only [dist_eq_norm] using dist_sub_sub_le x y z w

lemma sub_neg (x y : X) :
    ‖-x - (-y)‖ = ‖x - y‖ := by
  simpa only [dist_eq_norm] using dist_neg_neg x y

lemma sub_pair (x : X) (y : Y) (z : X) (w : Y) :
    ‖(x, y) - (z, w)‖ ≤ ‖x - z‖ + ‖y - w‖ :=
  (Grow.V.pair _ _).2.2

lemma sub_star [StarAddMonoid X] [NormedStarGroup X] (x y : X) :
    ‖star x - star y‖ = ‖x - y‖ := by rw [← star_sub, norm_star]

lemma sub_ofReal (x y : ℝ) :
    ‖(x : ℂ) - (y : ℂ)‖ = ‖x - y‖ := by rw [← Complex.ofReal_sub, Complex.norm_real]

lemma sub_self (x : X) : ‖x - x‖ = 0 := by simp

lemma bil (f : X → Y → Z)
    (hf : ∀ x z y, f (x - z) y = f x y - f z y)
    (hg : ∀ x y w, f x (y - w) = f x y - f x w)
    (c : ℝ) (hb : ∀ x y, ‖f x y‖ ≤ c * (‖x‖ * ‖y‖)) (x y z w) :
    ‖f x y - f z w‖ ≤ c * (‖x‖ * ‖y - w‖ + ‖x - z‖ * ‖w‖) := by
  rw [mul_add, ← sub_add_sub_cancel (f x y) (f x w), ← hf, ← hg]
  exact (norm_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))

lemma sub_smul [SeminormedRing R] [Module R Y] [IsBoundedSMul R Y]
    (x : R) (y : Y) (z : R) (w : Y) :
    ‖x • y - z • w‖ ≤ ‖x‖ * ‖y - w‖ + ‖x - z‖ * ‖w‖ := by
  simpa only [one_mul] using bil (· • ·) _root_.sub_smul smul_sub 1
    (fun _ _ => by rw [one_mul]; apply norm_smul_le) x y z w

end

section
variable [NonUnitalSeminormedRing R]

lemma mul_diff (x y z w : R) :
    ‖x * y - z * w‖ ≤ ‖x‖ * ‖y - w‖ + ‖x - z‖ * ‖w‖ := by
  simpa only [one_mul] using bil (· * ·) _root_.sub_mul _root_.mul_sub 1
    (fun _ _ => by rw [one_mul]; apply norm_mul_le) x y z w

lemma mat_diff (x : Matrix l m R) (y : Matrix m n R) (z : Matrix l m R) (w : Matrix m n R) :
    ‖x * y - z * w‖ ≤ (Fintype.card m : ℝ) * (‖x‖ * ‖y - w‖ + ‖x - z‖ * ‖w‖) :=
  bil (X := Matrix l m R) (Y := Matrix m n R) (Z := Matrix l n R)
    (· * ·) Matrix.sub_mul Matrix.mul_sub _ mat x y z w

lemma dot_diff (x y z w : m → R) :
    ‖x ⬝ᵥ y - z ⬝ᵥ w‖ ≤ (Fintype.card m : ℝ) * (‖x‖ * ‖y - w‖ + ‖x - z‖ * ‖w‖) :=
  bil (X := m → R) (Y := m → R) (Z := R)
    (· ⬝ᵥ ·) sub_dotProduct dotProduct_sub _ dot x y z w

lemma act_diff (x : Matrix m n R) (y : n → R) (z : Matrix m n R) (w : n → R) :
    ‖x *ᵥ y - z *ᵥ w‖ ≤ (Fintype.card n : ℝ) * (‖x‖ * ‖y - w‖ + ‖x - z‖ * ‖w‖) :=
  bil (X := Matrix m n R) (Y := n → R) (Z := m → R)
    (· *ᵥ ·) Matrix.sub_mulVec Matrix.mulVec_sub _ act x y z w

lemma coact_diff (x : m → R) (y : Matrix m n R) (z : m → R) (w : Matrix m n R) :
    ‖x ᵥ* y - z ᵥ* w‖ ≤ (Fintype.card m : ℝ) * (‖x‖ * ‖y - w‖ + ‖x - z‖ * ‖w‖) :=
  bil (X := m → R) (Y := Matrix m n R) (Z := n → R)
    (· ᵥ* ·) (fun _ _ _ => Matrix.sub_vecMul ..) (fun _ _ _ => Matrix.vecMul_sub ..)
    _ coact x y z w

end

section
variable [SeminormedAddCommGroup R]

lemma tp_diff (A B : Matrix m n R) :
    ‖Aᵀ - Bᵀ‖ = ‖A - B‖ :=
  Matrix.norm_transpose (A - B)

lemma hc_diff [StarAddMonoid R] [NormedStarGroup R] (A B : Matrix m n R) :
    ‖Aᴴ - Bᴴ‖ = ‖A - B‖ := by rw [← conjTranspose_sub, Matrix.norm_conjTranspose]

lemma dg_diff [DecidableEq n] (x y : n → R) :
    ‖diagonal x - diagonal y‖ = ‖x - y‖ := by rw [diagonal_sub]; exact Matrix.norm_diagonal (x - y)

lemma row_diff (A B : Matrix m n R) (i : m) :
    ‖A i - B i‖ ≤ ‖A - B‖ := row (A - B) i

lemma col_diff (A B : Matrix m n R) (j : n) :
    ‖A.col j - B.col j‖ ≤ ‖A - B‖ := col (A - B) _

lemma entry_diff (f g : m → R) (i : m) :
    ‖f i - g i‖ ≤ ‖f - g‖ := entry (f - g) _

end

end

meta section

open Lean Meta

abbrev M := OptionT MetaM

def mk (n : Name) (args : Array Expr) : M Expr :=
  OptionT.mk (Grow.V.tryLemma n args)

def beta (x : Expr) := x.consumeMData.headBeta.consumeMData

def normal (x : Expr) : M Expr := do
  match_expr beta x with
  | Matrix.transpose _ _ _ A => mk ``Matrix.norm_transpose #[A]
  | Matrix.conjTranspose _ _ _ _ A => mk ``Matrix.norm_conjTranspose #[A]
  | Matrix.diagonal _ _ _ _ a => mk ``Matrix.norm_diagonal #[a]
  | Star.star _ _ a => mk ``norm_star #[a]
  | HMul.hMul _ _ _ _ A B => mk ``mat #[A, B]
  | dotProduct _ _ _ _ _ a b => mk ``dot #[a, b]
  | Matrix.mulVec _ _ _ _ _ A b => mk ``act #[A, b]
  | Matrix.vecMul _ _ _ _ _ a B => mk ``coact #[a, B]
  | Matrix.col _ _ _ A j => mk ``col #[A, j]
  | DFunLike.coe _ _ _ _ f a =>
    guard <| (beta f).isAppOf ``Matrix.of
    mk ``of #[a]
  | _ => failure

def proj (x : Expr) : M Expr := do
  let .app f i := beta x | failure
  guard <| !((← inferType i).isConstOf ``UIdx)
  mk ``row #[f, i] <|> mk ``entry #[f, i]

def parallel (x y : Expr) : M Expr := do
  guard (x.getAppFn == y.getAppFn && x.getAppNumArgs == y.getAppNumArgs)
  guard x.getAppFn.isConst
  let last k (z : Expr) :=
    let args := z.getAppArgs
    args.extract (args.size - k) args.size
  let unary n := mk n (last 1 x ++ last 1 y)
  let binary n := mk n (last 2 x ++ last 2 y)
  match_expr x with
  | HAdd.hAdd _ _ _ _ _ _ => binary ``sub_add
  | HSub.hSub _ _ _ _ _ _ => binary ``sub_sub
  | HMul.hMul _ _ _ _ _ _ => binary ``mat_diff <|> binary ``mul_diff
  | HSMul.hSMul _ _ _ _ _ _ => binary ``sub_smul
  | dotProduct _ _ _ _ _ _ _ => binary ``dot_diff
  | Matrix.mulVec _ _ _ _ _ _ _ => binary ``act_diff
  | Matrix.vecMul _ _ _ _ _ _ _ => binary ``coact_diff
  | Prod.mk _ _ _ _ => binary ``sub_pair
  | Neg.neg _ _ _ => unary ``sub_neg
  | Star.star _ _ _ => unary ``sub_star
  | Matrix.transpose _ _ _ _ => unary ``tp_diff
  | Matrix.conjTranspose _ _ _ _ _ => unary ``hc_diff
  | Matrix.diagonal _ _ _ _ _ => unary ``dg_diff
  | Complex.ofReal _ => unary ``sub_ofReal
  | Matrix.col _ _ _ A j =>
    let .app (.app _ B) j' := y | failure
    guard (j == j')
    mk ``col_diff #[A, B, j]
  | _ => failure

def delta (x y : Expr) : M Expr := do
  let x := beta x
  let y := beta y
  if x == y then mk ``sub_self #[x]
  else parallel x y <|> do
    let (.app f i, .app g j) := (x, y) | failure
    guard <| i == j
    guard <| !((← inferType i).isConstOf ``UIdx)
    mk ``row_diff #[f, g, i] <|> mk ``entry_diff #[f, g, i]

/-- Matrix, vector and (optionally) difference norm rules. -/
public def hook (diff : Bool) : Grow.Hook := fun e => do
  let e := beta e
  match_expr e with
  | Dist.dist α _ a b =>
    let mut hs ← Grow.vecHook e
    if diff && α.isConstOf ``Real then
      hs := hs ++ (← (delta a b).run).toArray
    return hs
  | Norm.norm _ _ x =>
    if diff then
      let_expr HSub.hSub _ _ _ _ a b := beta x | main e x
      if let some h ← (delta a b).run then return #[h]
      main e x
    else main e x
  | _ => main e e
where
  main e x := do
    if let some h ← (normal x).run then return #[h]
    let hs ← Grow.vecHook e
    if hs.isEmpty then return (← (proj x).run).toArray
    return hs

def transport (p : Expr) : M Expr := do
  let shift α := guard ((Auction.kind? (beta α)).isNone)
  let f ←
    match_expr beta p with
    | Eq α x y =>
      shift α
      mk ``Grow.V.eqVec #[x, y]
    | Ne α x y =>
      shift α
      if (beta y).isAppOfArity ``OfNat.ofNat 3 && ((beta y).getArg! 1).rawNatLit? == some 0 then
        mk ``Grow.V.neZeroVec #[x]
      else mk ``Grow.V.neVec #[x, y]
    | _ => failure
  -- Ensure matching instances.
  guard (← isDefEqGuarded p (← inferType f).bindingDomain!)
  return f

def convertHint (h : Expr) : MetaM Expr := do
  let p ← instantiateMVars (← inferType h)
  match_expr beta p with
  | Ev q =>
    withLocalDecl `i .instImplicit (mkConst ``UIdx) fun i => do
      let some f ← (transport (mkApp q i)).run | return h
      let r ← mkLambdaFVars #[i] (← inferType f).bindingBody!
      return mkApp4 (mkConst ``Ev.mono) q r h (← mkLambdaFVars #[i] f)
  | _ =>
    let some f ← (transport p).run | return h
    return mkApp f h

open Lean.Elab Tactic

public def eval (opts : Auction.Options) (diff : Bool) (hs : Array Term) : TacticM Unit :=
  closeMainGoalUsing `avprice fun target _ => do
    let hs ← hs.mapM fun h => elabTerm h none
    let hs ← withNewMCtxDepth do hs.mapM fun h => do convertHint (← instantiateMVars h)
    let pointHook := Grow.Hook.union opts.pointHook (hook diff)
    Auction.prove target hs {opts with pointHook}

/-- Like `vgrow` with matrix and array operations. -/
scoped elab &"mvgrow" "[" hs:term,* "]" : tactic => Grow.evalVec (hook false) hs.getElems

/-- Like `mvgrow`; use product-rule type estimates for differences. -/
scoped elab &"mvgrow!" "[" hs:term,* "]" : tactic => Grow.evalVec (hook true) hs.getElems

/-- Like `aprice` with vector and matrix norms. -/
scoped elab &"avprice" "[" hs:term,* "]" : tactic => eval {} false hs.getElems

/-- Like `avprice`; use product-rule type estimates for differences. -/
scoped elab &"avprice!" "[" hs:term,* "]" : tactic => eval {} true hs.getElems

end
end

section
namespace Fall

/-! ## Direct growth proof by estimating down the syntax tree -/

public section

variable (b : Budget) (x y r s : Hy ℝ)

lemma plus (hx : x ≲[b] r) (hy : y ≲[b] s) :
    x + y ≲[b] |r| + |s| := by ugrow [hx, hy]

lemma same (hx : x ≲[b] r) (hy : y ≲[b] r) :
    x + y ≲[b] r := by ugrow [hx, hy]

lemma plus_zero (hx : x ≲[b] r) (hy : y ≲[b] 0) : x + y ≲[b] r := by ugrow [hx, hy]

lemma zero_plus (hx : x ≲[b] 0) (hy : y ≲[b] s) : x + y ≲[b] s := by ugrow [hx, hy]

lemma times (hx : x ≲[b] r) (hy : y ≲[b] s) : x * y ≲[b] r * s := hx.mul hy

lemma tinyL (hx : x ≲[b] 0) : x * y ≲[b] 0 := by ugrow [hx]

lemma tinyR (hy : y ≲[b] 0) : x * y ≲[b] 0 := by ugrow [hy]

lemma times_one (hx : x ≲[b] r) (hy : y ≲[b] 1) : x * y ≲[b] r := by ugrow [hx, hy]

lemma one_times (hx : x ≲[b] 1) (hy : y ≲[b] s) : x * y ≲[b] s := by ugrow [hx, hy]

lemma ab (hx : x ≲[b] r) : |x| ≲[b] r := by ugrow [hx]

lemma le (hx : Ev (0 ≤ x)) (h : Ev (x ≤ y)) (hy : y ≲[b] r) : x ≲[b] r :=
  (b.of_bound (.of_le hx h)).trans hy

lemma eq (h : Ev (x = y)) (hy : y ≲[b] r) : x ≲[b] r :=
  (b.of_bound (.of_ev_eq h)).trans hy

lemma leave : x ≲[b] x := .refl _

lemma fixed (z : ℝ) : id z ≲[b] 1 := by ugrow []

lemma lift (h : x ≲ y) : x ≲[b] y := b.of_bound h

lemma back (h : x ≲[Budget.base] y) : x ≲ y := Budget.bound_base.mp h

lemma shrink (h : x ≲[b] r) : (r ≲[b] y) → x ≲[b] y := h.trans

end

meta section

open Lean Meta
open Auction.Build (head)

/-- Bound proof with RHS `scale : Hy ℝ`. -/
structure Est where
  scale : Expr
  proof : Expr
  deriving Inhabited

structure Ctx where
  i : Expr
  b : Expr
  diff : Bool
  /-- Given bound hints, tagged by left side (as internal ℝ expression). -/
  hints : Array (Expr × Est) := #[]

abbrev Solve := StateRefT (Std.HashMap Expr Est) MetaM

def Ctx.hyper (c : Ctx) (x : Expr) : Expr :=
  mkLambda `i .instImplicit (mkConst ``UIdx) (x.abstract #[c.i])

def call (lemmaName : Name) (args : Array Expr) : MetaM Expr := do
  let mut t := (← getConstInfo lemmaName).type
  let mut prev := #[]
  for a in args do
    let dom := t.bindingDomain!.instantiateRev prev
    unless ← isDefEqGuarded dom (← inferType a) do
      throwError "mvbound: instance mismatch in {lemmaName}, expected {dom}"
    prev := prev.push a
    t := t.bindingBody!
  return Grow.call lemmaName args

/-- Symbolic cost constructors. -/
def Ctx.make (c : Ctx) (lemmaName : Name) (args : Array Expr) : MetaM Est := do
  let args := #[c.b] ++ args
  let type := Auction.resultType (← getConstInfo lemmaName).type args
  return ⟨type.appArg!, ← call lemmaName args⟩

def num? (x : Expr) : Option Nat :=
  if x.isAppOfArity ``OfNat.ofNat 3 then (x.getArg! 1).rawNatLit? else none

/-- Fast filter comparing heads and a few last operands after beta. -/
def like (a b : Expr) : Bool := go 6 a b
where
  go : Nat → Expr → Expr → Bool
    | 0, _, _ => true
    | d + 1, a, b =>
      let a := head a
      let b := head b
      if a == b then true
      else if a.getAppFn != b.getAppFn || a.getAppNumArgs != b.getAppNumArgs then false
      else if !a.isApp then true
      else
        let both := #[``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HSMul.hSMul,
          ``Matrix.mulVec, ``Matrix.vecMul, ``dotProduct, ``Prod.mk]
        go d a.appArg! b.appArg! &&
          (!(a.appFn!.isApp && both.any a.isAppOf) || go d a.appFn!.appArg! b.appFn!.appArg!)

def Ctx.combine (c : Ctx) (x y : Expr) (a b : Est) (add : Bool) : MetaM Est := do
  let x := c.hyper x
  let y := c.hyper y
  let r := head (mkApp a.scale c.i)
  let s := head (mkApp b.scale c.i)
  if add then
    if like r s then
      if ← withImplicit (isDefEqGuarded r s) then
        return ← c.make ``same #[x, y, a.scale, a.proof, b.proof]
    if num? r == some 0 then return ← c.make ``zero_plus #[x, y, b.scale, a.proof, b.proof]
    if num? s == some 0 then return ← c.make ``plus_zero #[x, y, a.scale, a.proof, b.proof]
  else
    if num? r == some 0 then return ← c.make ``tinyL #[x, y, a.proof]
    if num? s == some 0 then return ← c.make ``tinyR #[x, y, b.proof]
    if num? r == some 1 then return ← c.make ``one_times #[x, y, b.scale, a.proof, b.proof]
    if num? s == some 1 then return ← c.make ``times_one #[x, y, a.scale, a.proof, b.proof]
  c.make (if add then ``plus else ``times) #[x, y, a.scale, b.scale, a.proof, b.proof]

def Ctx.hinted? (c : Ctx) (x : Expr) : MetaM (Option Est) := do
  for (y, a) in c.hints do
    if like x y then
      if ← withImplicit (isDefEqGuarded x y) then return some a
  return none

structure Step where
  rhs : Expr
  proof : Expr
  le : Bool

/-- Read a hook result (possibly conjunction) with given expression on left. -/
partial def pick (x h : Expr) : MetaM (Option Step) := do
  match_expr (← inferType h) with
  | And _ _ =>
    if let some s ← pick x (.proj ``And 0 h) then return some s
    pick x (.proj ``And 1 h)
  | LE.le _ _ a b => return ← takeLeft a b true
  | Eq _ a b => return ← takeLeft a b false
  | _ => return none
where
  takeLeft a b isLe : MetaM (Option Step) := do
    if like a x then
      if ← isDefEqGuarded a x then return some ⟨b, h, isLe⟩
    return none

def Ctx.always (c : Ctx) (h : Expr) : MetaM Expr := do
  call ``Ev.of_forall #[c.hyper (← inferType h), c.hyper h]

/-- Even for constant sequences, go into the hook to get cost zero at `‖x-x‖`. -/
def zeroNorm (t : Expr) : Bool :=
  match_expr t with
  | Norm.norm _ _ x =>
    num? (head x) == some 0 ||
    (match_expr head x with
    | HSub.hSub _ _ _ _ a b => head a == head b
    | _ => false)
  | _ => false

partial def solve (c : Ctx) (x : Expr) : Solve Est := do
  let x := head x
  if let some e := (← get)[x]? then return e
  let e ← withIncRecDepth do
    checkSystem "mvbound"
    process x
  modify fun cache => cache.insert x e
  return e
where
  process (x : Expr) : Solve Est := do
    if num? x == some 0 then return ← c.make ``leave #[c.hyper x]
    if let some e ← c.hinted? x then return e
    if !(x.containsFVar c.i.fvarId!) && !(zeroNorm x) then return ← c.make ``fixed #[x]
    let real := fun t : Expr => t.isConstOf ``Real
    match_expr x with
    | HAdd.hAdd t u _ _ a b =>
      if real t && real u then return ← c.combine a b (← solve c a) (← solve c b) true
    | HMul.hMul t u _ _ a b =>
      if real t && real u then return ← c.combine a b (← solve c a) (← solve c b) false
    | Norm.norm t _ a =>
      if let some s ← (← hook c.diff x).findSomeM? (m := MetaM) (pick x) then
        let e ← solve c s.rhs
        let h ← c.always s.proof
        if s.le then
          let nn ← c.always (← mkAppM ``norm_nonneg #[a])
          return ← c.make ``le #[c.hyper x, c.hyper s.rhs, e.scale, nn, h, e.proof]
        return ← c.make ``eq #[c.hyper x, c.hyper s.rhs, e.scale, h, e.proof]
      if real t then return ← normReal a
    | _root_.abs _ _ _ a => return ← normReal a
    | _ => pure ()
    c.make ``leave #[c.hyper x]
  normReal (a : Expr) : Solve Est := do
    let e ← solve c a
    c.make ``ab #[c.hyper a, e.scale, e.proof]

def addHint (c : Ctx) (h : Expr) : MetaM Ctx := do
  let p ← instantiateMVars (← inferType h)
  match_expr head p with
  | Bound x r => return add x r (← call ``lift #[c.b, x, r, h])
  | Budget.Bound b x r =>
    unless ← isDefEqGuarded b c.b do throwError "mvbound: expected same budget in {p}"
    return add x r h
  | _ => throwError "mvbound: expected bound hint, got {p}"
where
  add x r h := { c with hints := c.hints.push (mkApp x c.i, ⟨r, h⟩) }

def estimate (b x : Expr) (hs : Array Expr) (diff : Bool) : MetaM Est :=
  withNewMCtxDepth <| withLocalDecl `i .instImplicit (mkConst ``UIdx) fun i => do
    let c ← hs.foldlM addHint { i, b, diff }
    let (e, _) ← (solve c (mkApp x i)).run {}
    let e := Est.mk (← instantiateMVars e.scale) (← instantiateMVars e.proof)
    if e.proof.containsFVar i.fvarId! || e.scale.containsFVar i.fvarId! then
      throwError "mvbound: index dependence"
    return e

open Lean.Elab Tactic

def run (diff : Bool) (hints : Array Term) : TacticM Unit := withMainContext do
  let start ← getMainGoal
  let hs ← hints.mapM fun h => elabTerm h none
  let hs ← hs.mapM instantiateMVars
  liftMetaTactic fun g => do
    unless start == g do throwError "mvbound: goal changed while elaborating hints"
    let target ← instantiateMVars (← g.getType)
    let (b, x, y, plain) ←
      match_expr head target with
      | Bound x y => pure (mkConst ``Budget.base, x, y, true)
      | Budget.Bound b x y => pure (b, x, y, false)
      | _ => throwError "mvbound: expected growth bound"
    let e ← estimate b x hs diff
    let (p, gs) ←
      if ← isDefEqGuarded e.scale y then pure (e.proof, [])
      else do
        let scale ← Core.betaReduce e.scale
        let h ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Budget.Bound) b scale y)
        pure (← call ``shrink #[b, x, y, scale, e.proof, h], [h.mvarId!])
    let p ← if plain then call ``back #[x, y, p] else pure p
    unless ← isDefEqGuarded (← inferType p) target do throwError "mvbound: instance mismatch"
    unless ← g.checkedAssign p do throwError "mvbound: assignment failed"
    return gs

/-- Estimate down syntax tree; may leave goal comparing scales. -/
scoped elab &"mvbound" "[" hs:term,* "]" : tactic => run false hs.getElems

/-- As `mvbound` but use product-rule type bounds on differences. -/
scoped elab &"mvbound!" "[" hs:term,* "]" : tactic => run true hs.getElems

end
end Fall
end

/-! ## Examples -/

open scoped Fall

example (x y : Hy ℂ) (h : ‖x‖ ≲ 1) : ‖x * y + y‖ ≲ ‖y‖ := by
  mvbound [h]

example (x y : Hy ℂ) (r : Hy ℝ) (h : ‖x‖ ≲ r) (i : ‖y‖ ≲ r) :
    ‖x + y * x‖ ≲ 1 + r ^ 2 := by
  mvbound [h, i]
  ugrow []

section
variable {m : Type} [Fintype m]

example (A B : Hy (Matrix m m ℂ)) : ‖Aᴴ * B‖ ≲ ‖A‖ * ‖B‖ := by mvbound []

example (A B : Hy (Matrix m m ℂ)) (x y : Hy (m → ℂ))
    (r : Hy ℝ) (b : Budget) (h₁ : ‖A‖ ≲ 1) (h₂ : ‖y‖ ≲[b] 1)
    (g₁ : ‖A - B‖ ≲[b] r) (g₂ : ‖x - y‖ ≲[b] r) :
    ‖A *ᵥ x - B *ᵥ y‖ ≲[b] r := by
  mvbound! [h₁, h₂, g₁, g₂]

example (A : Hy (Matrix m m ℂ)) (i j : Hy m) : ‖A i j‖ ≲ ‖A‖ := by mvgrow []

end

example (x y : Hy ℂ) (h : Ev (x = y * y)) : Real.sqrt ‖x‖ ≲ ‖y‖ := by avprice [h]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice
