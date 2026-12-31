module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Instance caches for normed spaces

`open scoped NormEstimates.FastNormed` to enable some search shortcuts for calculations
with normed spaces. This is optional. Instances here are aliases for existing instances,
reducible for data. Performance can vary; as with any instance changes, watch out for
effects on elaboration and defeq cost. Use with the usual (coherent) structures.

Some `Prop`-class shortcuts are in `MathematicalPhysics.NavierStokes` scope (so enabled by default
in our namespaces); so are the commands below.

We also provide commands to set up caches for particular spaces, independently of the
`ScopedInstances` scope. For example, inside a fresh namespace in an `@[expose] public noncomputable
section` (with `OAI.MathematicalPhysics.NavierStokes` scope active):

```
cached_group high X
cached_action high 𝕜 X
```

Here `X` can be a type depending on parameters. This generates scoped alias instances.
Choose priorities appropriately and `open scoped` your namespace to enable them.
These macros aren't meant to be completely general; one can always just define some
aliases by hand.

## Rationale

* Synthesis in this hierarchy can get quite costly. Even for an operation like `•`, the
  chosen path may involve searching for intermediate instances, possibly having their own
  implicit instance parameters to reconcile. Alias instances can provide direct paths.
* Diamonds also have a cost in definitional equality; in defining aliases we have choices
  of which path to take. In particular, `cached_group` uses the projections out of
  `NormedAddCommGroup` as in treatments of abstract spaces. Similarly `cached_action`
  favors paths through `NormedSpace`. Note also the explicit seminormed-group parameter
  of our normed-space aliases.
* Keeping instance paths aligned can be particularly useful for structures occurring
  as parameters of types, e.g. of the continuous-linear-map type in expressions for
  derivatives. For the same reason, it can help to use the same instances across files
  where possible.
-/

namespace OAI.Analysis

namespace NormEstimates

public meta section

open Lean

syntax cacheEntry := term (" := " term)?

/-- Scoped instance aliases (use in an `@[expose] public noncomputable section`).
Syntax: `cached_instances priority X [data classes] [propositions]`.
Each class is applied to `X` as last argument. Data entries can specify right hand sides
with `:=`, e.g. to choose a particular path in an instance diamond; by default each
alias is inferred in the context of the previous aliases. -/
scoped macro "cached_instances " p:prio X:term:max
    " [" entries:cacheEntry,* "]" " [" props:term,* "]" : command => do
  let data ← entries.getElems.mapM fun e => do
    let `(cacheEntry| $c $[:= $rhs]?) := e | Macro.throwUnsupported
    let rhs := rhs.getD (← `(inferInstance))
    `(@[reducible] scoped instance (priority := $p) : ($c) $X := $rhs)
  let proofs ← props.getElems.mapM fun c =>
    `(scoped instance (priority := $p) : ($c) $X := inferInstance)
  return ⟨mkNullNode ((data ++ proofs).map (·.raw))⟩

/-- Cache instances for `X` via projections from its `NormedAddCommGroup` instance.
One can specify that instance with an optional right hand side `:= ...`, as in
`cached_instances`. -/
scoped syntax "cached_group " prio term:max (" := " term)? : command

macro_rules
  | `(command| cached_group $p $X $[:= $rhs]?) => `(command|
      cached_instances $p $X
        [NormedAddCommGroup $[:= $rhs]?,
          SeminormedAddCommGroup := NormedAddCommGroup.toSeminormedAddCommGroup,
          PseudoMetricSpace := SeminormedAddCommGroup.toPseudoMetricSpace,
          UniformSpace := PseudoMetricSpace.toUniformSpace,
          TopologicalSpace := UniformSpace.toTopologicalSpace,
          AddCommGroup := NormedAddCommGroup.toAddCommGroup,
          AddCommMonoid := AddCommGroup.toAddCommMonoid,
          Norm := NormedAddCommGroup.toNorm,
          MetricSpace := NormedAddCommGroup.toMetricSpace,
          Dist := PseudoMetricSpace.toDist,
          SeminormedAddGroup := SeminormedAddCommGroup.toSeminormedAddGroup,
          AddGroup := AddCommGroup.toAddGroup,
          SubNegMonoid := AddGroup.toSubNegMonoid,
          Sub := SubNegMonoid.toSub,
          Neg := SubNegMonoid.toNeg,
          AddMonoid := AddCommMonoid.toAddMonoid,
          AddSemigroup := AddMonoid.toAddSemigroup,
          Add := AddSemigroup.toAdd,
          AddZeroClass := AddMonoid.toAddZeroClass,
          AddZero := AddZeroClass.toAddZero,
          Zero := AddZero.toZero]
        [ContinuousAdd, ContinuousNeg, ContinuousSub, IsTopologicalAddGroup, T2Space])

/-- Cache a `NormedSpace` alias with seminormed-group path via the normed group. -/
scoped macro "cached_ns " p:prio K:term:max X:term:max : command => `(
  @[reducible] scoped instance (priority := $p) :
      @NormedSpace $K $X _ NormedAddCommGroup.toSeminormedAddCommGroup := inferInstance)

/-- Cache instances for the action on a normed space. Use after `cached_group`. -/
scoped macro "cached_action " p:prio K:term:max X:term:max : command => `(
  cached_ns $p $K $X
  cached_instances $p $X
    [Module $K := NormedSpace.toModule,
      DistribMulAction $K := Module.toDistribMulAction,
      DistribSMul $K := DistribMulAction.toDistribSMul,
      SMulZeroClass $K := DistribSMul.toSMulZeroClass,
      SMul $K := SMulZeroClass.toSMul,
      MulAction $K := DistribMulAction.toMulAction,
      SemigroupAction $K := MulAction.toSemigroupAction,
      MulActionWithZero $K := Module.toMulActionWithZero,
      SMulWithZero $K :=
        @MulActionWithZero.toSMulWithZero _ _ inferInstance inferInstance inferInstance]
    [ContinuousSMul $K, ContinuousConstSMul $K, IsBoundedSMul $K, NormSMulClass $K])

/-- Shorthand for `cached_instances high X [..] []`. -/
scoped macro "fast_instances " X:term:max " [" cs:cacheEntry,* "]" : command =>
  `(command| cached_instances high $X [$cs,*] [])

/-- Shorthand combining `cached_group high` and `cached_action high`. -/
scoped macro "fast_space " K:term:max X:term:max : command => `(
  cached_group high $X
  cached_action high $K $X)

/-- As `fast_space`, but cache only the normed group and normed space.
Useful e.g. on nested product types primarily used as parameters.
For arithmetic etc. one may instead prefer the longer caches. -/
scoped macro "fast_pair " K:term:max X:term:max : command => `(
  fast_instances $X [NormedAddCommGroup]
  cached_ns high $K $X)

end

end NormEstimates

@[expose] public noncomputable section

namespace NormEstimates.FastNormed

-- Cache some common targets, including classes around the action, continuity,
-- and ordered algebra hierarchies. Keep below `high` so more specialized caches
-- using `high` can take precedence.

local macro "cache_scalar " K:term:max : command => `(command|
  cached_instances 2000 $K
    [SubNegMonoid, AddZeroClass, HasDistribNeg]
    [ContinuousAdd, ContinuousSub, ContinuousNeg, ContinuousMul, NoZeroDivisors])

local macro "cache_scalar_pair " K:term:max L:term:max : command => `(
  cached_ns 2000 $K $L
  cached_instances 2000 $L
    [Module $K, DistribMulAction $K, MulAction $K, SemigroupAction $K,
      DistribSMul $K, SMulZeroClass $K, SMulWithZero $K]
    [ContinuousSMul $K, ContinuousConstSMul $K, IsBoundedSMul $K, NormSMulClass $K])

cached_instances 2000 ℂ [AddGroup, AddMonoid, Monoid, CommMonoid, SMul ℝ] []
cache_scalar ℝ
cache_scalar ℂ
cached_instances 2000 ℝ []
  [T2Space, CharZero, AddLeftMono, AddRightMono,
    AddLeftStrictMono, AddRightStrictMono, PosMulMono, MulPosMono,
    PosMulStrictMono, MulPosStrictMono, PosMulReflectLT, PosMulReflectLE,
    MulPosReflectLT, MulPosReflectLE]

cache_scalar_pair ℝ ℝ
cache_scalar_pair ℝ ℂ
cache_scalar_pair ℂ ℂ

-- Shortcuts from the assumptions often used in abstract proofs.
-- Mostly tie with default priority so that more specific instances still win.

section
variable {E : Type*} [NormedAddCommGroup E]

cached_instances default E
  [AddCommGroup, AddCommMonoid, AddGroup, AddMonoid, SubNegMonoid, PseudoMetricSpace]
  [ContinuousAdd, ContinuousSub, ContinuousNeg]

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]

cached_instances default E
  [Module 𝕜, DistribMulAction 𝕜, MulAction 𝕜, SemigroupAction 𝕜,
    DistribSMul 𝕜, SMulZeroClass 𝕜, SMulWithZero 𝕜, SMul 𝕜]
  [ContinuousSMul 𝕜, ContinuousConstSMul 𝕜, IsBoundedSMul 𝕜, NormSMulClass 𝕜]

cached_instances 1001 E [] [IsScalarTower 𝕜 𝕜, SMulCommClass 𝕜 𝕜]

end

section
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E]

cached_instances 1001 E [] [IsScalarTower ℝ 𝕜, SMulCommClass ℝ 𝕜, SMulCommClass 𝕜 ℝ]

end

-- Products and continuous linear maps.

section
variable {𝕜 E F : Type*} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

cached_ns 2000 𝕜 (E × F)

end

section
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

cached_group 2000 (E →L[𝕜] F)
cached_action 2000 𝕜 (E →L[𝕜] F)

end

end NormEstimates.FastNormed

namespace NormEstimates

-- Homomorphism classes (often used with `map_add` etc.).
variable {R S M N : Type*} [Semiring R] [Semiring S]
  [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  [TopologicalSpace N] [AddCommMonoid N]

section
variable [Module S N] {σ : R →+* S}

cached_instances high N []
  [ZeroHomClass (M →SL[σ] N) M, AddHomClass (M →SL[σ] N) M,
    AddMonoidHomClass (M →SL[σ] N) M]

end

variable [Module R N]
cached_instances high N [] [MulActionHomClass (M →L[R] N) R M]

end NormEstimates

end

end OAI.Analysis
