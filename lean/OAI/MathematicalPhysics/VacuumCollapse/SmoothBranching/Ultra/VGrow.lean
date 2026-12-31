module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Growth tactic with vector and cube norms

Read `Ultra.Grow` module doc first. **Usage** `vgrow [h₁,h₂,...]` is like
`ugrow` with vector norm rules. `cgrow` also adds cube rules. For reverse
triangle rules use `vgrow!`, `cgrow!` (can be more expensive).

* Targets arithmetic of *magnitudes*. Vector operations handled, through
  norm: add/sub/neg, mul/div, inv, scalar action, literal natural powers,
  CLM evaluation/composition, pair and projections, pi evaluation at a
  `Fin` index, complex `ofReal`/`re`/`im`/`conj`. Also dist → norm
  of subtraction. Norm of exp of pure imaginary argument (limited
  syntactic recognition: I, ofReal, neg, mul, real SMul).
* E.g. a pair has norm comparable to sum of norms, and projection triggers
  this too. Add/sub trigger triangle inequality; with `!` also bound
  first input by second + result, etc.
* Cube operations: `Box.len` and `step` in (0,1]. `b.N`, `b.osc` nonnegative,
  osc ≤ N, constant cube, and analogues of vector norm rules through many
  of the above operations. Mul/SMul have estimates for both N and osc,
  and also equalities for scaling by constants. No inverse rules (except
  division by constant).
* An extra kind of hint is accepted: a vector equality or disequality,
  giving equality of norms or nonzero norm of difference (or of LHS,
  for `≠ 0`). Also `b.At (x = y)`, giving equality of cube norms
  (likewise oscillations if osc present in input). Can be wrapped in
  `Ev`. Just top-level, positive.

Limitations:

* Syntax-driven as in `ugrow`; rules apply to real atoms, at *first*
  representative (beware e.g. projections of constructors, or local
  definitions). Head β; works best with standard instances. Write
  real types literally `ℝ`.
* No rewriting! No additive theory of vectors. You may want auxiliary
  identities in just the right form, e.g. to relate `x - y` to
  `(x - z) - (y - z)`.
* Costs can add up; as with `ugrow` prefer small goals. Beware expensive
  typeclasses under `UIdx` (fresh local instance invalidates cache), CLM
  etc., defeq, large powers, case splits. If a proof is too expensive,
  try giving the necessary inequalities explicitly and using `ugrow`
  to avoid triggering too many other rules, or manual lemmas.

Meta API in `Ultra.Grow`: `vecHook` and (separately) `cubeHook`
for use with `prove`/`evalWith` as in `ugrow`, `Hook.union`, also
`proveVec`/`evalVec` which enable the extra hints.

Also in this file: `Bound`/`Budget.Bound` lemmas for cubes. In particular
`.N_intro`: show `b.N x ≲ R` by bounding every cdif (when 2^dim bounded).
Conversely `.N_cdif`, `.N_vertex` to extract bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

open scoped Grow

set_option autoImplicit false

section
namespace Grow
namespace V

public section

variable {E F G : Type*}

lemma zeroRule {E : Type*} [SeminormedAddCommGroup E] (_ : E) : ‖(0 : E)‖ = 0 := norm_zero
lemma oneRule {E : Type*} [Norm E] [One E] [NormOneClass E] (_ : E) : ‖(1 : E)‖ = 1 := norm_one

section

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

lemma revAdd (x y : E) :
    ‖x‖ ≤ ‖x + y‖ + ‖y‖ ∧ ‖y‖ ≤ ‖x + y‖ + ‖x‖ := by
  constructor
  · simpa only [add_sub_cancel_right] using norm_sub_le (x + y) y
  · simpa only [add_sub_cancel_left] using norm_sub_le (x + y) x

lemma revSub (x y : E) :
    ‖x‖ ≤ ‖x - y‖ + ‖y‖ ∧ ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
  simpa only [norm_neg, sub_eq_add_neg] using revAdd x (-y)

lemma pair (x : E) (y : F) :
    ‖x‖ ≤ ‖(x, y)‖ ∧ ‖y‖ ≤ ‖(x, y)‖ ∧ ‖(x, y)‖ ≤ ‖x‖ + ‖y‖ :=
  ⟨norm_fst_le (x, y), norm_snd_le (x, y), max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))⟩

lemma split (p : E × F) :
    ‖p.1‖ ≤ ‖p‖ ∧ ‖p.2‖ ≤ ‖p‖ ∧ ‖p‖ ≤ ‖p.1‖ + ‖p.2‖ :=
  pair ..

variable (b : Box)

lemma revAddN (x y : Cu E) :
    b.N x ≤ b.N (x + y) + b.N y ∧ b.N y ≤ b.N (x + y) + b.N x := by
  constructor
  · simpa only [add_sub_cancel_right] using b.N_sub_le (x + y) y
  · simpa only [add_sub_cancel_left] using b.N_sub_le (x + y) x

lemma revSubN (x y : Cu E) :
    b.N x ≤ b.N (x - y) + b.N y ∧ b.N y ≤ b.N (x - y) + b.N x := by
  simpa only [Box.N_neg, sub_eq_add_neg] using revAddN b x (-y)

lemma pairN (x : Cu E) (y : Cu F) :
    b.N x ≤ b.N (x, y) ∧ b.N y ≤ b.N (x, y) ∧ b.N (x, y) ≤ b.N x + b.N y :=
  ⟨b.N_fst_le (x, y), b.N_snd_le (x, y), b.N_prodMk_le ..⟩

lemma splitN (p : Cu (E × F)) :
    b.N p.1 ≤ b.N p ∧ b.N p.2 ≤ b.N p ∧ b.N p ≤ b.N p.1 + b.N p.2 :=
  pairN b p.1 p.2

lemma revAddOsc (x y : Cu E) :
    b.osc x ≤ b.osc (x + y) + b.osc y ∧ b.osc y ≤ b.osc (x + y) + b.osc x := by
  constructor
  · simpa only [add_sub_cancel_right] using b.osc_sub_le (x + y) y
  · simpa only [add_sub_cancel_left] using b.osc_sub_le (x + y) x

lemma revSubOsc (x y : Cu E) :
    b.osc x ≤ b.osc (x - y) + b.osc y ∧ b.osc y ≤ b.osc (x - y) + b.osc x := by
  simpa only [Box.osc_neg, sub_eq_add_neg] using revAddOsc b x (-y)

lemma pairOsc (x : Cu E) (y : Cu F) :
    b.osc x ≤ b.osc (x, y) ∧ b.osc y ≤ b.osc (x, y) ∧ b.osc (x, y) ≤ b.osc x + b.osc y :=
  ⟨b.osc_fst_le (x, y), b.osc_snd_le (x, y), b.osc_prodMk_le ..⟩

lemma splitOsc (p : Cu (E × F)) :
    b.osc p.1 ≤ b.osc p ∧ b.osc p.2 ≤ b.osc p ∧ b.osc p ≤ b.osc p.1 + b.osc p.2 :=
  pairOsc b p.1 p.2

end

section
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]

lemma clm (L : E →L[𝕜] F) (x : E) : ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x

lemma comp (L : F →L[𝕜] G) (T : E →L[𝕜] F) : ‖L.comp T‖ ≤ ‖L‖ * ‖T‖ :=
  L.opNorm_comp_le T
end

section
variable {R : Type*} [SeminormedRing R] [NormMulClass R]
  (b : Box) (x : R) (y : Cu R)

lemma constMulN : b.N (x * y) = ‖x‖ * b.N y :=
  b.N_const_smul x y

lemma constMulOsc : b.osc (x * y) = ‖x‖ * b.osc y :=
  b.osc_const_smul x y

lemma mulConstN : b.N (y * x) = b.N y * ‖x‖ :=
  b.N_smul_const y x

lemma mulConstOsc : b.osc (y * x) = b.osc y * ‖x‖ :=
  b.osc_smul_const y x
end

section
variable {R : Type*} [NormedDivisionRing R] (b : Box) (x : Cu R) (y : R)

lemma divConstN : b.N (x / y) = b.N x / ‖y‖ := by
  simp only [div_eq_mul_inv, mulConstN, norm_inv]

lemma divConstOsc : b.osc (x / y) = b.osc x / ‖y‖ := by
  simp only [div_eq_mul_inv, mulConstOsc, norm_inv]
end

section
variable {R : Type*} [SeminormedRing R] [NormOneClass R] (b : Box) (x : Cu R)

omit [NormOneClass R] in
lemma powZeroOsc : b.osc (x ^ 0) = 0 := by simp

lemma powSuccOsc (n : ℕ) : b.osc (x ^ (n + 1)) ≤ (n.succ : ℝ) * b.N x ^ n * b.osc x := by
  simpa only [Nat.add_sub_cancel] using b.osc_pow_le x (n + 1)
end

lemma ofRealN (b : Box) (x : Cu ℝ) : b.N (Complex.ofReal x) = b.N x := by
  have (s : Finset ℕ) : cdif s (Complex.ofReal x) = Complex.ofReal (cdif s x) :=
    (map_cdif Complex.ofRealCLM s x).symm
  simp only [Box.N, this, Complex.norm_real]

lemma ofRealOsc (b : Box) (x : Cu ℝ) : b.osc (Complex.ofReal x) = b.osc x := by
  have (s : Finset ℕ) : cdif s (Complex.ofReal x) = Complex.ofReal (cdif s x) :=
    (map_cdif Complex.ofRealCLM s x).symm
  simp only [Box.osc, this, Complex.norm_real]

open scoped ComplexConjugate

lemma conjN (b : Box) (x : Cu ℂ) : b.N (conj x) = b.N x := by
  have (s : Finset ℕ) : cdif s (conj x) = conj (cdif s x) :=
    (map_cdif conj s x).symm
  simp only [Box.N, this, Complex.norm_conj]

lemma conjOsc (b : Box) (x : Cu ℂ) : b.osc (conj x) = b.osc x := by
  have (s : Finset ℕ) : cdif s (conj x) = conj (cdif s x) :=
    (map_cdif conj s x).symm
  simp only [Box.osc, this, Complex.norm_conj]

lemma reN (b : Box) (x : Cu ℂ) : b.N x.re ≤ b.N x :=
  b.N_map_le' Complex.reCLM Complex.abs_re_le_norm x

lemma reOsc (b : Box) (x : Cu ℂ) : b.osc x.re ≤ b.osc x :=
  b.osc_map_le' Complex.reCLM Complex.abs_re_le_norm x

lemma imN (b : Box) (x : Cu ℂ) : b.N x.im ≤ b.N x :=
  b.N_map_le' Complex.imCLM Complex.abs_im_le_norm x

lemma imOsc (b : Box) (x : Cu ℂ) : b.osc x.im ≤ b.osc x :=
  b.osc_map_le' Complex.imCLM Complex.abs_im_le_norm x

-- Syntactic recognition of imaginary arguments

lemma negR (x : ℂ) (h : x.im = 0) : (-x).im = 0 := by simp [h]
lemma negI (x : ℂ) (h : x.re = 0) : (-x).re = 0 := by simp [h]
lemma mulRR (x y : ℂ) (h : x.im = 0) (g : y.im = 0) : (x * y).im = 0 := by simp [h, g]
lemma mulRI (x y : ℂ) (h : x.im = 0) (g : y.re = 0) : (x * y).re = 0 := by simp [h, g]
lemma mulIR (x y : ℂ) (h : x.re = 0) (g : y.im = 0) : (x * y).re = 0 := by simp [h, g]
lemma mulII (x y : ℂ) (h : x.re = 0) (g : y.re = 0) : (x * y).im = 0 := by simp [h, g]
lemma smulR (t : ℝ) (x : ℂ) (h : x.im = 0) : (t • x).im = 0 := by simp [h]
lemma smulI (t : ℝ) (x : ℂ) (h : x.re = 0) : (t • x).re = 0 := by simp [h]
lemma expI (x : ℂ) (h : x.re = 0) : ‖Complex.exp x‖ = 1 := by
  rw [Complex.norm_exp, h, Real.exp_zero]

-- Normalizing vector equality hints

lemma eqVec [Norm E] (x y : E) : x = y → ‖x‖ = ‖y‖ := congrArg _
lemma neZeroVec [NormedAddGroup E] (x : E) : x ≠ 0 → ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr
lemma neVec [NormedAddGroup E] (x y : E) : x ≠ y → ‖x - y‖ ≠ 0 :=
  fun h => norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)

lemma eqN [SeminormedAddCommGroup E] (b : Box) (x y : Cu E) :
    b.At (x = y) → b.N x = b.N y := b.N_congr

lemma eqOsc [SeminormedAddCommGroup E] (b : Box) (x y : Cu E) :
    b.At (x = y) → b.N x = b.N y ∧ b.osc x = b.osc y :=
  fun h => ⟨b.N_congr h, b.osc_congr h⟩

end

meta section

open Lean Meta

/-- Make partial or total lemma application from explicit arguments, filling
implicit and instance arguments before the last one by unification and
instance synthesis. Uses instances transparency; syntactic forall telescope. -/
public def tryLemma (name : Name) (args : Array Expr) : MetaM (Option Expr) :=
  observing? <| withNewMCtxDepth <| withImplicit do
    let c ← mkConstWithFreshMVarLevels name
    let mut t ← inferType c
    let mut xs := #[]
    let mut inst := #[]
    let mut i := 0
    while i < args.size do
      unless t.isForall do failure
      let d := t.bindingDomain!.instantiateRev xs
      match t.binderInfo with
      | .default =>
        let arg := args[i]!
        unless ← isDefEq d (← inferType arg) do failure
        xs := xs.push arg
        i := i+1
      | .instImplicit =>
        let x ← mkFreshExprMVar d .synthetic
        xs := xs.push x
        inst := inst.push x
      | _ => xs := xs.push (← mkFreshExprMVar d)
      t := t.bindingBody!
    for x in inst do
      let x' ← instantiateMVars x
      if ← hasAssignableMVar x' then
        let v ← synthInstance (← inferType x)
        unless ← isDefEq x v do failure
    let p ← instantiateMVars (mkAppN c xs)
    if ← hasAssignableMVar p then failure
    return p

abbrev Q := OptionT MetaM

def useLemma (name : Name) (args : Array Expr) : Q Expr :=
  OptionT.mk (tryLemma name args)

def vec (name : Name) (args : Array Expr) : Q (Array Expr) :=
  return #[← useLemma name args]

def hb (x : Expr) := x.consumeMData.headBeta.consumeMData

def num? (x : Expr) : Option Nat :=
  if x.isAppOfArity ``OfNat.ofNat 3 then (x.getArg! 1).rawNatLit? else none

partial def purity (fuel : Nat) (x : Expr) : Q (Bool × Expr) := do
  checkSystem "vgrow"
  let fuel+1 := fuel | failure
  match_expr hb x with
  | Complex.ofReal t => return (false, ← useLemma ``Complex.ofReal_im #[t])
  | Complex.I => return (true, mkConst ``Complex.I_re)
  | Neg.neg _ _ z =>
    let (i, p) ← purity fuel z
    return (i, ← useLemma (if i then ``negI else ``negR) #[z, p])
  | HSMul.hSMul _ _ _ _ t z =>
    let (i, p) ← purity fuel z
    return (i, ← useLemma (if i then ``smulI else ``smulR) #[t, z, p])
  | HMul.hMul _ _ _ _ z w =>
    let (i, p) ← purity fuel z
    let (j, q) ← purity fuel w
    let lemmaName := if i then (if j then ``mulII else ``mulIR)
      else (if j then ``mulRI else ``mulRR)
    return (i != j, ← useLemma lemmaName #[z, w, p, q])
  | _ => failure

def vecRules (rev : Bool) (x : Expr) : Q (Array Expr) := do
  let x := hb x
  if x.isAppOfArity ``ContinuousLinearMap.comp 24 then
    return ← vec ``comp #[x.appFn!.appArg!, x.appArg!]
  match_expr x with
  | OfNat.ofNat _ _ _ =>
    match num? x with
    | some 0 => vec ``zeroRule #[x]
    | some 1 => vec ``oneRule #[x]
    | _ => failure
  | HAdd.hAdd _ _ _ _ y z =>
    let ps ← vec ``norm_add_le #[y, z]
    if rev then
      let qs ← vec ``revAdd #[y, z] <|> pure #[]
      return ps ++ qs
    return ps
  | HSub.hSub _ _ _ _ y z =>
    let ps ← vec ``norm_sub_le #[y, z]
    if rev then
      let qs ← vec ``revSub #[y, z] <|> pure #[]
      return ps ++ qs
    return ps
  | Neg.neg _ _ y => vec ``norm_neg #[y]
  | HMul.hMul _ _ _ _ y z => vec ``norm_mul #[y, z] <|> vec ``norm_mul_le #[y, z]
  | HSMul.hSMul _ _ _ _ y z => vec ``norm_smul #[y, z] <|> vec ``norm_smul_le #[y, z]
  | Inv.inv _ _ y => vec ``norm_inv #[y]
  | HDiv.hDiv _ _ _ _ y z => vec ``norm_div #[y, z]
  | HPow.hPow _ _ _ _ y n =>
    guard n.nat?.isSome
    vec ``norm_pow #[y, n] <|> vec ``norm_pow_le #[y, n]
  | Prod.mk _ _ y z => vec ``pair #[y, z]
  | Prod.fst _ _ p => vec ``split #[p]
  | Prod.snd _ _ p => vec ``split #[p]
  | Complex.I => return #[mkConst ``Complex.norm_I]
  | Complex.ofReal t => vec ``Complex.norm_real #[t]
  | Complex.re z => vec ``Complex.abs_re_le_norm #[z]
  | Complex.im z => vec ``Complex.abs_im_le_norm #[z]
  | Complex.exp z =>
    let (true, p) ← purity 8 z | failure
    vec ``expI #[z, p]
  | DFunLike.coe _ _ _ _ f y =>
    if (hb f).isAppOf ``starRingEnd then vec ``Complex.norm_conj #[y]
    else vec ``clm #[f, y]
  | _ =>
    let .app f i := x | failure
    guard ((← inferType i).isAppOf ``Fin)
    vec ``norm_le_pi_norm #[f, i]

def vecHookAux (rev : Bool) (a : Expr) : Q (Array Expr) := do
  match_expr a with
  | Norm.norm _ _ x => vecRules rev x
  | Dist.dist _ _ x y => vec ``dist_eq_norm #[x, y]
  | _ => vecRules rev a

def cbody (x : Expr) := hb (mkApp x (.bvar 0))

def cu (x : Expr) := mkLambda `i .instImplicit (mkConst ``CIdx) x

def constant (x : Expr) : Q Expr := do
  let x := hb x
  guard (!x.hasLooseBVars)
  return x

def cubeRules (rev osc : Bool) (b X : Expr) : Q (Array Expr) := do
  let x := cbody X
  let mk (n o : Name) (args : Array Expr) := vec (if osc then o else n) (#[b] ++ args)
  if !x.hasLooseBVars then return ← mk ``Box.N_const ``Box.osc_const #[x]
  if x.isAppOfArity ``ContinuousLinearMap.comp 24 then
    return ← mk ``Box.N_clm_comp_le ``Box.osc_clm_comp_le #[cu x.appFn!.appArg!, cu x.appArg!]
  match_expr x with
  | HAdd.hAdd _ _ _ _ y z =>
    let args := #[cu y, cu z]
    let ps ← mk ``Box.N_add_le ``Box.osc_add_le args
    if rev then return ps ++ (← mk ``revAddN ``revAddOsc args)
    return ps
  | HSub.hSub _ _ _ _ y z =>
    let args := #[cu y, cu z]
    let ps ← mk ``Box.N_sub_le ``Box.osc_sub_le args
    if rev then return ps ++ (← mk ``revSubN ``revSubOsc args)
    return ps
  | Neg.neg _ _ y => mk ``Box.N_neg ``Box.osc_neg #[cu y]
  | HMul.hMul _ _ _ _ y z =>
    (do mk ``constMulN ``constMulOsc #[← constant y, cu z]) <|>
    (do mk ``mulConstN ``mulConstOsc #[← constant z, cu y]) <|>
    mk ``Box.N_mul_le ``Box.osc_mul_le #[cu y, cu z]
  | HSMul.hSMul _ _ _ _ y z =>
    (do mk ``Box.N_const_smul ``Box.osc_const_smul #[← constant y, cu z]) <|>
    (do mk ``Box.N_smul_const ``Box.osc_smul_const #[cu y, ← constant z]) <|>
    mk ``Box.N_smul_le ``Box.osc_smul_le #[cu y, cu z]
  | HDiv.hDiv _ _ _ _ y z =>
    mk ``divConstN ``divConstOsc #[cu y, ← constant z]
  | HPow.hPow _ t _ _ y z =>
    guard ((hb t).isConstOf ``Nat)
    let z ← constant z
    let some n := z.nat? | failure
    if !osc then vec ``Box.N_pow_le #[b, cu y, z]
    else if n == 0 then vec ``powZeroOsc #[b, cu y]
    else vec ``powSuccOsc #[b, cu y, mkNatLit (n-1)]
  | Prod.mk _ _ y z => mk ``pairN ``pairOsc #[cu y, cu z]
  | Prod.fst _ _ p => mk ``splitN ``splitOsc #[cu p]
  | Prod.snd _ _ p => mk ``splitN ``splitOsc #[cu p]
  | Complex.ofReal t => mk ``ofRealN ``ofRealOsc #[cu t]
  | Complex.re z => mk ``reN ``reOsc #[cu z]
  | Complex.im z => mk ``imN ``imOsc #[cu z]
  | DFunLike.coe _ _ _ _ f y =>
    if (hb f).isAppOf ``starRingEnd then mk ``conjN ``conjOsc #[cu y]
    else
      (do mk ``Box.N_clm_le ``Box.osc_clm_le #[← constant f, cu y]) <|>
      mk ``Box.N_clm_apply_le ``Box.osc_clm_apply_le #[cu f, cu y]
  | _ =>
    let .app f i := x | failure
    let i ← constant i
    guard ((← inferType i).isAppOf ``Fin)
    mk ``Box.N_apply_le ``Box.osc_apply_le #[cu f, i]

def cubeHookAux (rev : Bool) (a : Expr) : Q (Array Expr) := do
  if a.isAppOfArity ``Box.N 4 then
    let ps ← cubeRules rev false (a.getArg! 2) (a.getArg! 3) <|> pure #[]
    return ps.push (mk ``Box.N_nonneg)
  if a.isAppOfArity ``Box.osc 4 then
    let ps ← cubeRules rev true (a.getArg! 2) (a.getArg! 3) <|> pure #[]
    return ps ++ #[mk ``Box.osc_nonneg, mk ``Box.osc_le_N]
  if a.isAppOfArity ``Box.step 2 then return #[mk ``Box.step_pos, mk ``Box.step_le_one]
  if a.isAppOfArity ``Box.len 2 then return #[mk ``Box.pos, mk ``Box.le_one]
  failure
where
  mk name := mkAppN (mkConst name a.getAppFn.constLevels!) a.getAppArgs

def normHint (osc : Bool) (p : Expr) : Q Expr := do
  let res ← process
  unless ← withImplicit <| isDefEqGuarded p (← inferType res).bindingDomain! do failure
  return res
where
  process := do
    match_expr hb p with
    | Eq t x y =>
      guard (!(hb t).isConstOf ``Real)
      useLemma ``eqVec #[x, y]
    | Ne t x y =>
      guard (!(hb t).isConstOf ``Real)
      if num? (hb y) == some 0 then useLemma ``neZeroVec #[x]
      else useLemma ``neVec #[x, y]
    | Box.At b f =>
      match_expr cbody f with
      | Eq _ x y => useLemma (if osc then ``eqOsc else ``eqN) #[b, cu x, cu y]
      | _ => failure
    | _ => failure

def hint (osc : Bool) (h t : Expr) : MetaM Expr := do
  match_expr hb t with
  | Ev f =>
    withLocalDecl `i .instImplicit (mkConst ``UIdx) fun i => do
      let some g ← (normHint osc (mkApp f i)).run | return h
      let q ← mkLambdaFVars #[i] (← inferType g).bindingBody!
      return mkApp4 (mkConst ``Ev.mono) f q h (← mkLambdaFVars #[i] g)
  | _ =>
    let some g ← (normHint osc t).run | return h
    return mkApp g h

end
end V

meta section
open Lean Meta Elab Tactic

public def vecHookWith (reverse : Bool) : Hook :=
  fun x => return (← (V.vecHookAux reverse (V.hb x)).run).getD #[]

/-- Vector norm inequalities. Does not add norm nonnegativity (handled by Grow proper). -/
public def vecHook : Hook := vecHookWith false

public def cubeHookWith (reverse : Bool) : Hook :=
  fun x => return (← (V.cubeHookAux reverse (V.hb x)).run).getD #[]

/-- Cube norm inequalities. Not including `vecHook`. -/
public def cubeHook : Hook := cubeHookWith false

public def Hook.union (f g : Hook) : Hook :=
  fun x => return (← f x) ++ (← g x)

/-- Like `prove`, but first normalizes vector equality hints. -/
public def proveVec (target : Expr) (hs : Array Expr) (hook : Hook) : MetaM Expr := do
  let ts ← hs.mapM fun h => do instantiateMVars (← inferType h)
  let osc := (ts.push target).any (·.getUsedConstants.contains ``Box.osc)
  let hs ← withNewMCtxDepth <| hs.zip ts |>.mapM fun (h, t) => V.hint osc h t
  prove target hs hook

public def evalVec (hook : Hook) (hs : Array Term) : TacticM Unit :=
  closeMainGoalUsing `vgrow fun target _ => do
    let hyps ← hs.mapM fun stx => elabTerm stx none
    proveVec (← instantiateMVars target) (← hyps.mapM instantiateMVars) hook

/-- `ugrow` with vector norm rules; see module doc. -/
scoped elab &"vgrow" "[" hs:term,* "]" : tactic => evalVec vecHook hs.getElems

/-- `vgrow` including reverse triangles. -/
scoped elab &"vgrow!" "[" hs:term,* "]" : tactic => evalVec (vecHookWith true) hs.getElems

/-- `vgrow` with cube rules; see module doc. -/
scoped elab &"cgrow" "[" hs:term,* "]" : tactic => evalVec (Hook.union cubeHook vecHook) hs.getElems

/-- `cgrow` including reverse triangles. -/
scoped elab &"cgrow!" "[" hs:term,* "]" : tactic =>
  evalVec (Hook.union (cubeHookWith true) (vecHookWith true)) hs.getElems

end
end Grow
end

/-! ## Examples -/

open Ultra

example (x y : Hy ℂ) (h : ‖x‖ ≺ ‖y‖) : ‖x + y‖ ≐ ‖y‖ := by vgrow! [h]

example (b : Hy Box) (x y : HC ℂ) (h : b.N x ≺ b.N y) :
    b.N (x + y) ≐ b.N y := by cgrow! [h]

example (x : Hy ℂ) (t : Hy ℝ) :
    ‖Complex.exp (Complex.I * t) * x‖ ≐ ‖x‖ := by
  vgrow []

example (b : Hy Box) (x : HC ℂ) (t : HC ℝ)
    (hx : b.N x ≲ 1) (hx' : b.osc x ≺ 1)
    (ht : b.N t ≲ 1) (ht' : b.osc t ≺ 1) :
    b.osc (t • x) ≺ 1 := by
  cgrow [hx, hx', ht, ht']

/-! ## More cube lemmas -/

public section

section Hyper
variable {E : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup E]
  {b : Hy Box} {x y : [UIdx] → Cu E} {s : Hy (Finset ℕ)}
  {R : Hy ℝ} {B : Budget}

theorem Budget.Bound.N_intro (hd : 2 ^ b.dim ≲[B] 1)
    (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → ‖cdif s x‖ ≲[B] R * b.step s) :
    b.N x ≲[B] R := by
  obtain ⟨s, hs, ht⟩ := testN b x
  cgrow [h s hs, ht, hd]

theorem Budget.Bound.osc_intro (hd : 2 ^ b.dim ≲[B] 1)
    (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → Ev s.Nonempty →
      ‖cdif s x‖ ≲[B] R * b.step s) :
    b.osc x ≲[B] R := by
  rcases testOsc b x with hz | ⟨s, hs, hne, ht⟩
  · ugrow [hz]
  · cgrow [h s hs hne, ht, hd]

theorem Budget.Bound.N_cdif (h : b.N x ≲[B] R) (hs : Ev (s ⊆ b.axes)) :
    ‖cdif s x‖ ≲[B] R * b.step s :=
  (B.of_bound (.of_le (.of_forall (norm_nonneg _)) (hs.mono fun g => b.cdif_le g x))).trans
    (h.mul (.refl _))

theorem Budget.Bound.osc_cdif (h : b.osc x ≲[B] R) (hs : Ev (s ⊆ b.axes))
    (hne : Ev s.Nonempty) : ‖cdif s x‖ ≲[B] R * b.step s :=
  (B.of_bound (.of_le (.of_forall (norm_nonneg _))
    ((hs.and hne).mono fun g => b.cdif_le_osc g.1 g.2 x))).trans (h.mul (.refl _))

theorem Budget.Bound.N_vertex (h : b.N x ≲[B] R) (hs : Ev (s ⊆ b.axes)) :
    ‖vertex s x‖ ≲[B] R :=
  (B.of_bound (.of_le (.of_forall (norm_nonneg _)) (hs.mono fun g => b.vertex_le g x))).trans h

theorem Budget.Bound.osc_vertex (h : b.osc x ≲[B] R) (hs : Ev (s ⊆ b.axes)) :
    ‖vertex s x - vertex ∅ x‖ ≲[B] R :=
  (B.of_bound (.of_le (.of_forall (norm_nonneg _))
    (hs.mono fun g => b.vertex_sub_le g x))).trans h

theorem Ev.N_eq (h : Ev (b.At (x = y))) : Ev (b.N x = b.N y) :=
  h.mono fun g => b.N_congr g

theorem Ev.osc_eq (h : Ev (b.At (x = y))) : Ev (b.osc x = b.osc y) :=
  h.mono fun g => b.osc_congr g

theorem Budget.Bound.N_congr (h : b.N x ≲[B] R) (he : Ev (b.At (x = y))) :
    b.N y ≲[B] R :=
  (B.of_bound (.of_ev_eq (he.N_eq.mono fun e => e.symm))).trans h

theorem Budget.Bound.osc_congr (h : b.osc x ≲[B] R) (he : Ev (b.At (x = y))) :
    b.osc y ≲[B] R :=
  (B.of_bound (.of_ev_eq (he.osc_eq.mono fun e => e.symm))).trans h

theorem Bound.N_intro (hd : 2 ^ b.dim ≲ 1)
    (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → ‖cdif s x‖ ≲ R * b.step s) :
    b.N x ≲ R := by
  simp only [← Budget.bound_base] at hd h ⊢
  exact .N_intro hd h

theorem Bound.osc_intro (hd : 2 ^ b.dim ≲ 1)
    (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → Ev s.Nonempty →
      ‖cdif s x‖ ≲ R * b.step s) :
    b.osc x ≲ R := by
  simp only [← Budget.bound_base] at hd h ⊢
  exact .osc_intro hd h

theorem Bound.N_cdif (h : b.N x ≲ R) (hs : Ev (s ⊆ b.axes)) :
    ‖cdif s x‖ ≲ R * b.step s :=
  Budget.bound_base.mp ((Budget.bound_base.mpr h).N_cdif hs)

theorem Bound.osc_cdif (h : b.osc x ≲ R) (hs : Ev (s ⊆ b.axes))
    (hne : Ev s.Nonempty) : ‖cdif s x‖ ≲ R * b.step s :=
  Budget.bound_base.mp ((Budget.bound_base.mpr h).osc_cdif hs hne)

theorem Bound.N_vertex (h : b.N x ≲ R) (hs : Ev (s ⊆ b.axes)) :
    ‖vertex s x‖ ≲ R :=
  Budget.bound_base.mp ((Budget.bound_base.mpr h).N_vertex hs)

theorem Bound.osc_vertex (h : b.osc x ≲ R) (hs : Ev (s ⊆ b.axes)) :
    ‖vertex s x - vertex ∅ x‖ ≲ R :=
  Budget.bound_base.mp ((Budget.bound_base.mpr h).osc_vertex hs)

theorem Bound.N_congr (h : b.N x ≲ R) (he : Ev (b.At (x = y))) :
    b.N y ≲ R :=
  Budget.bound_base.mp ((Budget.bound_base.mpr h).N_congr he)

theorem Bound.osc_congr (h : b.osc x ≲ R) (he : Ev (b.At (x = y))) :
    b.osc y ≲ R :=
  Budget.bound_base.mp ((Budget.bound_base.mpr h).osc_congr he)

end Hyper

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
