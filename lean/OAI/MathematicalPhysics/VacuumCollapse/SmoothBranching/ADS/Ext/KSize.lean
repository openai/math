module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Size estimates with KSolve

`ksize` is `ksolve` (see KSolve.Solver) with an extra hint plugin for `Cart.size`
and matrix arithmetic. In particular, a pair of vector expressions built by
the same operations triggers estimates on the difference.

```
open ADS ZoomCalc Cart
open scoped Matrix
variable [Zoom] [GenericTheory]
variable (a : K) (x y : Fin 4 → K) (A B : Matrix (Fin 4) (Fin 4) K)

example (hx : size x ≤ 5) (hy : size (x-y) ≤ a)
    (hA : size A ≤ 3) (hB : size (A-B) ≤ a) (ha : a ≤ 0.1) :
    size (A *ᵥ x - B *ᵥ y) ≤ 33*a := by
  ksize [hx,hy,hA,hB,ha]

example (p q : K × Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) :
    |p.2 i j-q.2 i j| ≤ size (p-q) := by ksize []
```

## Syntax recognized

* Vector addition, subtraction, negation, zero, smul (K scalars).
* Pair constructor/projections; applications (index type `Fin`, `Bool` or
  variable); `Pi.single`; `Matrix.of`; vector literal notation.
  Primarily intended for nondependent arrays.
  Does not expand a general vector in entries.
* Matrix/vector products over K, dot product; also transpose, identity
  matrix bound. Numeral coefficient for `Fin n` for small literal n.
* **Differences**: write `size (F x - F y)` to bound using the same
  constructors on both sides (not `Pi.single`). Similarly, scalar
  expressions like `v i - w i`, `p.1 - q.1`, `x ⬝ᵥ y - z ⬝ᵥ w` trigger
  inference on differences; use literal subtraction, same syntax for i.
  There is no difference inference through scalar expressions (e.g.
  `2 * v i - 2 * w i` or `v i ≤ w i`: use an intermediate bound on
  `v i - w i`).
* If no special difference rule fired on `size (x-y)`, get triangle
  inequalities relating it to `size x`, `size y`. (If you want both, give
  explicit hints like `BigZ.abs_size_sub_size_le x y`.)
* Order matters: write all differences in matching order. The bilinear
  bound on F x y − F u v uses F (x-u) y, F u (y-v).
* Same expectations on syntax, instances, etc. as `ksolve`; similarly
  unfolds abbreviations and `price_def` when looking for vector operations.
  Use the same syntax throughout (especially under size; like `ksolve`
  we do not try to match atoms modulo `price_def` deep inside).

## Limits and cost

* These are heuristics. The arithmetic solver is incomplete. Nested
  products in particular may need explicit intermediate results.
* Watch cost if using a lot; as for `ksolve`, keep problems small.
  In particular, each size term can introduce many constraints.
  One difference estimate may be rather expensive.
  Literals like `![a,b,c]` are costly (many max/abs, case splits).
  If you do not need size inferences, plain `ksolve` may well be
  faster and work on larger problems.
* Metaprogrammers: use `ADS.Ext.KSize.extra` for `KSolve.Config.extra`.
  With custom head reduction in KSolve, note the plugin sees terms
  *after* scalar head reductions; it uses the default rules on vector
  operations. E.g., if your head reduction rewrites
  `(x+y) i` to `x i + y i`, this may no longer relate to `size (x+y)`
  automatically.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSize

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open ZoomCalc ZoomCalc.Cart ZoomCalc.BigZ
open scoped Matrix

/-! ## Facts -/

public section

variable [Zoom] [GenericTheory]
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

variable {m n p : Type}

lemma sub (x y : A) :
    size (x-y) ≤ size x + size y ∧
    size x - size y ≤ size (x-y) ∧ size y - size x ≤ size (x-y) :=
  ⟨size_sub_le x y, (abs_sub_le_iff.mp (abs_size_sub_size_le x y))⟩

lemma zero (_ : A) : size (0 : A) = 0 := size_zero

lemma sub_same (x : A) : size (x-x) = 0 := by rw [sub_self, size_zero]

lemma neg_diff (x y : A) : size (-x - -y) = size (x - y) := by
  rw [← neg_sub', size_neg]

lemma add_diff (x y u v : A) : size (x+y - (u+v)) ≤ size (x-u) + size (y-v) := by
  rw [add_sub_add_comm]
  exact size_add_le ..

lemma sub_diff (x y u v : A) : size (x-y - (u-v)) ≤ size (x-u) + size (y-v) := by
  rw [sub_sub_sub_comm]
  exact size_sub_le ..

lemma fst_diff (x y : A × B) : size (x.1-y.1) ≤ size (x-y) :=
  size_fst_le (x-y)
lemma snd_diff (x y : A × B) : size (x.2-y.2) ≤ size (x-y) :=
  size_snd_le (x-y)

lemma apply_diff [Finite m] (i : m) (x y : m → A) : size (x i - y i) ≤ size (x-y) :=
  size_apply_le (x-y) i
lemma row_diff [Finite m] [Finite n] (i : m) (x y : Matrix m n A) :
    size (x i - y i) ≤ size (x-y) :=
  size_row_le (x-y) i

lemma prod (x : A) (y : B) : size (x,y) = max (size x) (size y) := size_prod ..
lemma prod_diff (x : A) (y : B) (u : A) (v : B) :
    size ((x,y)-(u,v)) = max (size (x-u)) (size (y-v)) := size_prod ..

lemma scalar {x z : K} (h : size x ≤ z) : |x| ≤ z := (size_k x).symm.trans_le h

variable {k : ℕ}

lemma empty (x : Fin 0 → A) : size x = 0 := by
  rw [Subsingleton.elim x 0, size_zero]

lemma cons (x : A) (y : Fin k → A) :
    size (Matrix.vecCons x y) = max (size x) (size y) := by
  let z := Matrix.vecCons x y
  apply le_antisymm
  · apply size_pi_le ((size_nonneg x).trans (le_max_left ..))
    intro i
    cases i using Fin.cases with
    | zero => rw [Matrix.cons_val_zero]; exact le_max_left ..
    | succ i => rw [Matrix.cons_val_succ]; exact (size_apply_le y i).trans (le_max_right ..)
  · apply max_le
    · simpa only [z, Matrix.cons_val_zero] using size_apply_le z 0
    · apply size_pi_le (size_nonneg z)
      intro i
      simpa only [z, Matrix.cons_val_succ] using size_apply_le z i.succ

lemma cons_diff (x : A) (y : Fin k → A) (u : A) (v : Fin k → A) :
    size (Matrix.vecCons x y - Matrix.vecCons u v) = max (size (x-u)) (size (y-v)) := by
  rw [← cons]
  congr 1
  funext i
  cases i using Fin.cases <;>
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]

lemma transpose_diff [Finite m] [Finite n] (x y : Matrix m n A) :
    size (xᵀ-yᵀ) = size (x-y) := size_transpose (x-y)

omit [GenericTheory] in
lemma matOf [Finite m] [Finite n] (x : m → n → A) :
    size (Matrix.of x) = size x := rfl
omit [GenericTheory] in
lemma matOf_diff [Finite m] [Finite n] (x y : m → n → A) :
    size (Matrix.of x - Matrix.of y) = size (x-y) := rfl

lemma one [Finite m] [DecidableEq m] (_ : Matrix m m K) :
    size (1 : Matrix m m K) ≤ 1 := by
  apply size_matrixK_le zero_le_one
  intro i j
  by_cases h : i = j
  · rw [h, Matrix.one_apply_eq, abs_one]
  · rw [Matrix.one_apply_ne h, abs_zero]
    exact zero_le_one

lemma single [Finite m] [DecidableEq m] (i : m) (x : A) :
    size (Pi.single i x : m → A) = size x :=
  size_single (F := fun _ => A) i x

lemma smul_diff (x : K) (y : A) (u : K) (v : A) :
    size (x • y - u • v) ≤ |x-u| * size y + |u| * size (y-v) := by
  apply (size_sub_le_size_sub_add_size_sub _ (u • y) _).trans
  rw [← sub_smul, ← smul_sub, size_smul, size_smul]

variable [Finite m] [Fintype n] [Finite p]

lemma mm (x : Matrix m n K) (y : Matrix n p K)
    (c : K) (h : (Fintype.card n : K) = c) :
    size (x * y) ≤ c * (size x * size y) := h ▸ (size_matMul_le ..)

lemma mm_diff (x : Matrix m n K) (y : Matrix n p K)
    (u : Matrix m n K) (v : Matrix n p K) (c : K) (h : (Fintype.card n : K) = c) :
    size (x * y - u * v) ≤ c * (size (x-u) * size y) + c * (size u * size (y-v)) := by
  apply (size_sub_le_size_sub_add_size_sub _ (u * y) _).trans
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact add_le_add (mm _ _ c h) (mm _ _ c h)

lemma mv (x : Matrix m n K) (y : n → K)
    (c : K) (h : (Fintype.card n : K) = c) :
    size (x *ᵥ y) ≤ c * (size x * size y) := h ▸ (size_mulVec_le ..)

lemma mv_diff (x : Matrix m n K) (y : n → K)
    (u : Matrix m n K) (v : n → K) (c : K) (h : (Fintype.card n : K) = c) :
    size (x *ᵥ y - u *ᵥ v) ≤ c * (size (x-u) * size y) + c * (size u * size (y-v)) := by
  apply (size_sub_le_size_sub_add_size_sub _ (u *ᵥ y) _).trans
  rw [← Matrix.sub_mulVec, ← Matrix.mulVec_sub]
  exact add_le_add (mv _ _ c h) (mv _ _ c h)

lemma vm (x : n → K) (y : Matrix n p K)
    (c : K) (h : (Fintype.card n : K) = c) :
    size (x ᵥ* y) ≤ c * (size x * size y) := h ▸ (size_vecMul_le ..)

lemma vm_diff (x : n → K) (y : Matrix n p K)
    (u : n → K) (v : Matrix n p K) (c : K) (h : (Fintype.card n : K) = c) :
    size (x ᵥ* y - u ᵥ* v) ≤ c * (size (x-u) * size y) + c * (size u * size (y-v)) := by
  apply (size_sub_le_size_sub_add_size_sub _ (u ᵥ* y) _).trans
  rw [← Matrix.sub_vecMul, ← Matrix.vecMul_sub]
  exact add_le_add (vm _ _ c h) (vm _ _ c h)

lemma dot (x : n → K) (y : n → K)
    (c : K) (h : (Fintype.card n : K) = c) :
    size (x ⬝ᵥ y) ≤ c * (size x * size y) := h ▸ ((size_k _).trans_le (abs_dotProduct_le ..))

lemma dot_diff (x : n → K) (y : n → K)
    (u : n → K) (v : n → K) (c : K) (h : (Fintype.card n : K) = c) :
    size (x ⬝ᵥ y - u ⬝ᵥ v) ≤ c * (size (x-u) * size y) + c * (size u * size (y-v)) := by
  apply (size_sub_le_size_sub_add_size_sub _ (u ⬝ᵥ y) _).trans
  rw [← sub_dotProduct, ← dotProduct_sub]
  exact add_le_add (dot _ _ c h) (dot _ _ c h)

omit [GenericTheory] in
lemma finCard (k : ℕ) : (Fintype.card (Fin k) : K) = k :=
  congrArg _ (Fintype.card_fin k)

omit [GenericTheory] in
lemma finZero : (Fintype.card (Fin 0) : K) = 0 := (finCard 0).trans Nat.cast_zero
omit [GenericTheory] in
lemma finOne : (Fintype.card (Fin 1) : K) = 1 := (finCard 1).trans Nat.cast_one

end

/-! ## Fact generator -/
meta section
open Lean Meta Ultra.Auction

partial def head (e : Expr) : MetaM Expr := withIncRecDepth do
  let e := Build.head e
  let some e' ← (Build.reduce? e).run' { settings := {} } | return e
  head e'

/-- Supply coefficients first, then KSolve sees numerals. This avoids weakening
RLT products by adding cardinals to the variable set. Supports small literal
`Fin`; otherwise keep the cast as written in the bound. -/
def withCoeff (f : Expr) : MetaM Expr := do
  let t ← inferType f
  let k := t.bindingDomain!
  let c := t.bindingBody!.bindingDomain!.appFn!.appArg!
  let old := pure <| mkApp2 f c (← mkEqRefl c)
  let dim := c.appArg!.getArg! 0
  let_expr Fin n := (← whnfR dim) | old
  let some n := (← head n).nat? | old
  if n > 10000 then old
  else
    let a := k.appArg!
    let pf := match n with
      | 0 => mkApp (mkConst ``finZero) a
      | 1 => mkApp (mkConst ``finOne) a
      | _ => mkApp2 (mkConst ``finCard) a (mkRawNatLit n)
    let x ← mkNumeral k n
    let eq ← inferType pf
    unless ← isDefEq eq.appFn!.appArg! c do return ← old
    let ok ← withTransparency .all do isDefEq eq.appArg! x
    if ok then return mkApp2 f x pf
    old

structure Fact where
  lemmaName : Name
  args : Array Expr
  coeff : Bool := false

def prove? (f : Fact) (toScalar := false) : MetaM (Option Expr) :=
  observing? <| withImplicit do
    let mut pf ← mkAppM f.lemmaName f.args
    if f.coeff then pf ← withCoeff pf
    if toScalar then pf ← mkAppM ``scalar #[pf]
    return pf

/-- Constructor recognized. Carries code for single bound, as well as
argument list for triggering the same bound on differences. -/
structure Hit where
  fact : Fact
  diff : Name
  index : Option Expr := none

def Hit.both? (u v : Hit) : Option Fact := do
  guard (u.diff == v.diff && u.index == v.index && u.diff != Name.anonymous)
  let i := u.index
  let n := u.fact.args.size - i.toList.length
  return ⟨u.diff, i.toArray ++ u.fact.args.take n ++ v.fact.args.take n, u.fact.coeff⟩

def hit (lemmaName diff : Name) (args : Array Expr) (coeff := false)
    (index : Option Expr := none) : MetaM (Option Hit) :=
  pure <| some { fact := { lemmaName, args, coeff }, diff, index }

def projection? (x : Expr) : MetaM (Option Hit) := do
  match_expr (meta := false) x with
  | Prod.fst _ _ y => hit ``size_fst_le ``fst_diff #[y]
  | Prod.snd _ _ y => hit ``size_snd_le ``snd_diff #[y]
  | _ =>
    -- A scalar application `f i` might be accessing a coordinate. Look at
    -- the would-be index type; do not try arbitrary finite type searches.
    let .app y i := x | return none
    let t ← whnfR (← inferType i)
    unless t.isFVar || t.isConstOf ``Bool || t.isAppOf ``Fin do return none
    if (← whnfR (← inferType y)).isAppOf ``Matrix then
      hit ``size_row_le ``row_diff #[y,i] (index := some i)
    else hit ``size_apply_le ``apply_diff #[y,i] (index := some i)

def small? (x : Expr) : MetaM (Option Hit) := do
  match_expr (meta := false) x with
  | dotProduct _ _ _ _ _ y z => hit ``dot ``dot_diff #[y,z] true
  | Cart.size _ _ _ _ _ _ _ _ => pure none
  | _ => projection? x

def shape? (x : Expr) : MetaM (Option Hit) := do
  match_expr (meta := false) x with
  | Neg.neg _ _ y => hit ``size_neg ``neg_diff #[y]
  | HAdd.hAdd _ _ _ _ y z => hit ``size_add_le ``add_diff #[y,z]
  | HSub.hSub _ _ _ _ y z => hit ``sub ``sub_diff #[y,z]
  | HSMul.hSMul _ _ _ _ y z => hit ``size_smul ``smul_diff #[y,z]
  | HMul.hMul _ _ _ _ y z => hit ``mm ``mm_diff #[y,z] true
  | Prod.mk _ _ y z => hit ``prod ``prod_diff #[y,z]
  | Matrix.transpose _ _ _ y => hit ``size_transpose ``transpose_diff #[y]
  | Matrix.mulVec _ _ _ _ _ y z => hit ``mv ``mv_diff #[y,z] true
  | Matrix.vecMul _ _ _ _ _ y z => hit ``vm ``vm_diff #[y,z] true
  | Matrix.vecCons _ _ y z => hit ``cons ``cons_diff #[y,z]
  | Matrix.vecEmpty _ => hit ``empty .anonymous #[x]
  | Pi.single _ _ _ _ i y => hit ``single .anonymous #[i,y]
  | OfNat.ofNat _ n _ =>
    if n.rawNatLit? == some 0 then hit ``zero .anonymous #[x]
    else if n.rawNatLit? == some 1 then hit ``one .anonymous #[x]
    else return none
  | DFunLike.coe _ _ _ _ f y =>
    if f.isAppOf ``Matrix.of then hit ``matOf ``matOf_diff #[y]
    else projection? x
  | _ => projection? x

def both? (f : Expr → MetaM (Option Hit)) (y z : Expr) : MetaM (Option Fact) := do
  let some u ← f y | return none
  let some v ← f z | return none
  return u.both? v

def vecFacts (x a u : Expr) : MetaM (Array Expr) := do
  if (← whnfR a).isAppOf ``K then
    return (← prove? ⟨``size_k,#[u],false⟩).toArray
  let y ← head u
  if y != u then bridge y
  else
    let some st ← synthInstance? (mkConst ``GenericAPI.SizeTheory) | return #[]
    let args := x.getAppArgs
    let nn := mkAppN (mkConst ``size_nonneg) (#[st,args[1]!,a] ++ args.extract 2)
    if u.isAppOfArity ``HSub.hSub 6 then
      let y ← head u.appFn!.appArg!
      let z ← head u.appArg!
      let v := mkApp2 u.appFn!.appFn! y z
      if v != u then return ← bridge v
      if y == z then return (← prove? ⟨``sub_same,#[y],false⟩).toArray
      if let some f ← both? shape? y z then
        if let some pf ← prove? f then return #[pf,nn]
    if let some h ← shape? u then
      if let some pf ← prove? h.fact then return #[pf,nn]
    return #[nn]
where
  bridge (y : Expr) : MetaM (Array Expr) := do
    let z := mkApp x.appFn! y
    return #[← mkExpectedTypeHint (← mkEqRefl x) (← mkEq x z)]

/-- KSolve plugin. Given a scalar K term (fully elaborated), supply additional
proof hints. -/
public def extra (x : Expr) : MetaM (Array Expr) := do
  match_expr (meta := false) x with
  | Cart.size a _ _ _ _ _ _ y => vecFacts x a y
  | HSub.hSub _ _ _ _ y z =>
    let some f ← both? small? (← head y) (← head z) | return #[]
    return (← prove? f true).toArray
  | _ =>
    let some h ← small? x | return #[]
    return (← prove? h.fact true).toArray

open Elab Tactic
public section
/-- KSolve with vector sizes; see module header. -/
scoped syntax &"ksize" (" (" &"dial" " := " term ")")? " [" term,* "]"
    (" with " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ksize $[(dial := $d)]? [$hs,*] $[with [$as,*]]?) =>
    KSolve.eval { extra } hs.getElems d (as.map (·.getElems) |>.getD #[])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSize
