module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSchBasic

/-!
# Schwartz operations

A toolkit for manipulating ordinary (unbundled) Schwartz functions and functionals. Basic
predicates are in `Sch.Basic`. This module is the API cut for:

* Multiplication, tensoring, change of variables with seminorm bounds
* Families with uniform, continuous, integrable, or smooth dependence
* Interchange with partial operations (continuous linear on Schwartz in one variable)
* Square-integral and elementary Fourier theory in these conventions

All predicates remain on small types and use `Rapid`, `spn` etc. The shared contract is
**`SchAPI`**, outside any scale parameters. We split its fields into groups and export them,
for dot notation e.g. `Rapid.mul`. Use e.g. `variable [SchAPI]` to access all results (as a unit,
not individual groups, at the assembly boundary). The provider theorem comes later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped ContDiff FastInstances Topology ComplexConjugate

-- Shortcuts for telescopes:
-- ∀r introduces implicit small real normed spaces; ∀fd adds finite dimensionality,
-- ∀ban instead adds completeness.

local macro "∀r" xs:(ppSpace ident)+ ", " t:term : term => do
  let mut t := t
  for x in xs.reverse do
    t ← `(∀ {$x : Type} [NormedAddCommGroup $x] [NormedSpace ℝ $x], $t)
  return t
local macro "∀fd" xs:(ppSpace ident)+ ", " t:term : term => do
  let mut t := t
  for x in xs.reverse do
    t ← `(∀r $x, ∀ [FiniteDimensional ℝ $x], $t)
  return t
local macro "∀ban" xs:(ppSpace ident)+ ", " t:term : term => do
  let mut t := t
  for x in xs.reverse do
    t ← `(∀r $x, ∀ [CompleteSpace $x], $t)
  return t

-- ∀vol introduces implicit finite dimensional spaces with Haar volume;
-- ∀cart introduces Cartesian spaces with matching volume.

local macro "∀vol" x:ident ", " t:term : term =>
  `(∀fd $x, ∀ [MeasureSpace $x] [BorelSpace $x]
    [Measure.IsAddHaarMeasure (volume : Measure $x)], $t)
local macro "∀cart" x:ident ", " t:term : term =>
  `(∀r $x, ∀ [MeasureSpace $x] [BorelSpace $x] [Cartesian $x] [CartesianVol $x], $t)

/-! ## Multiplication and composition -/

/-- Bilinear products, tensor products, multiplication by tempered functions
(including complex phase factors), and iterated derivatives. -/
class SchContract.Multiply : Prop where
  bilin : ∀r E F G H, ∀ {f : E → F} {g : E → G}, Rapid f → Rapid g →
    ∀ B : F →L[ℝ] G →L[ℝ] H, Rapid fun x ↦ B (f x) (g x)
  spn_bilin : ∀r E F G H, ∀ {f : E → F} {g : E → G}, Rapid f → Rapid g →
    ∀ (B : F →L[ℝ] G →L[ℝ] H) n,
    spn n (fun x ↦ B (f x) (g x)) ≤ 2 ^ n * ‖B‖ * spn n f * spn n g
  mul : ∀r E, ∀ {𝕜 : Type} [RCLike 𝕜] {f g : E → 𝕜}, Rapid f → Rapid g →
    Rapid (fun x ↦ f x * g x)
  spn_mul : ∀r E, ∀ {𝕜 : Type} [RCLike 𝕜] {f g : E → 𝕜}, Rapid f → Rapid g →
    ∀ n, spn n (fun x ↦ f x * g x) ≤ 2 ^ n * spn n f * spn n g

  tensor : ∀r E F G H I, ∀ {f : E → F} {g : G → H}, Rapid f → Rapid g →
    ∀ B : F →L[ℝ] H →L[ℝ] I, Rapid fun x : E × G ↦ B (f x.1) (g x.2)
  spn_tensor : ∀r E F G H I, ∀ {f : E → F} {g : G → H}, Rapid f → Rapid g →
    ∀ (B : F →L[ℝ] H →L[ℝ] I) n,
    spn n (fun x : E × G ↦ B (f x.1) (g x.2)) ≤ 2 ^ n * ‖B‖ * spn n f * spn n g
  tensor_mul : ∀r E F, ∀ {𝕜 : Type} [RCLike 𝕜] {f : E → 𝕜} {g : F → 𝕜},
    Rapid f → Rapid g → Rapid (fun x : E × F ↦ f x.1 * g x.2)
  spn_tensor_mul : ∀r E F, ∀ {𝕜 : Type} [RCLike 𝕜] {f : E → 𝕜} {g : F → 𝕜},
    Rapid f → Rapid g → ∀ n,
    spn n (fun x : E × F ↦ f x.1 * g x.2) ≤ 2 ^ n * spn n f * spn n g

  rapOp_bilin_left : ∀r E F G H, ∀ (B : F →L[ℝ] G →L[ℝ] H) {f : E → F},
    f.HasTemperateGrowth → RapOp fun (g : E → G) x ↦ B (f x) (g x)
  rapOp_mul_left : ∀r E, ∀ {𝕜 : Type} [RCLike 𝕜] {f : E → 𝕜},
    f.HasTemperateGrowth → RapOp fun (g : E → 𝕜) x ↦ f x * g x
  temp_mul : ∀r E, ∀ {𝕜 : Type} [RCLike 𝕜] {f g : E → 𝕜}, Rapid g →
    f.HasTemperateGrowth → Rapid (fun x ↦ f x * g x)
  mul_temp : ∀r E, ∀ {𝕜 : Type} [RCLike 𝕜] {f g : E → 𝕜}, Rapid f →
    g.HasTemperateGrowth → Rapid (fun x ↦ f x * g x)
  spn_temp_bilin : ∀r E F G H, ∀ {g : E → G}, Rapid g →
    ∀ (B : F →L[ℝ] G →L[ℝ] H) {f : E → F}, ContDiff ℝ ∞ f →
    ∀ {n k : ℕ} {C : ℝ},
    (∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C * (1 + ‖x‖) ^ k) →
    spn n (fun x ↦ B (f x) (g x)) ≤ 2 ^ n * ‖B‖ * C * spn (n + k) g
  spn_temp_mul : ∀r E, ∀ {𝕜 : Type} [RCLike 𝕜] {f g : E → 𝕜}, Rapid g →
    ContDiff ℝ ∞ f → ∀ {n k : ℕ} {C : ℝ},
    (∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C * (1 + ‖x‖) ^ k) →
    spn n (fun x ↦ f x * g x) ≤ 2 ^ n * C * spn (n + k) g

  temp_exp_i : ∀r E, ∀ {p : E → ℝ}, p.HasTemperateGrowth →
    (fun x ↦ Complex.exp (Complex.I * p x)).HasTemperateGrowth
  modulate : ∀r E, ∀ {f : E → ℂ}, Rapid f → ∀ ℓ : E →L[ℝ] ℝ,
    Rapid fun x ↦ Complex.exp (Complex.I * ℓ x) * f x
  spn_modulate : ∀r E, ∀ {f : E → ℂ}, Rapid f → ∀ (ℓ : E →L[ℝ] ℝ) n,
    spn n (fun x ↦ Complex.exp (Complex.I * ℓ x) * f x) ≤
      2 ^ n * max 1 ‖ℓ‖ ^ n * spn n f

  iter : ∀r E F, ∀ {f : E → F}, Rapid f → ∀ i, Rapid (iteratedFDeriv ℝ i f)
  spn_iter : ∀r E F, ∀ {f : E → F}, Rapid f → ∀ i n,
    spn n (iteratedFDeriv ℝ i f) ≤ spn (n + i) f
  rapOp_iter : ∀r E F, ∀ i, RapOp (fun f : E → F ↦ iteratedFDeriv ℝ i f)

namespace Rapid
export SchContract.Multiply (bilin spn_bilin mul spn_mul tensor spn_tensor tensor_mul
  spn_tensor_mul temp_mul mul_temp spn_temp_bilin spn_temp_mul modulate spn_modulate iter
  spn_iter)
end Rapid

export SchContract.Multiply (rapOp_bilin_left rapOp_mul_left temp_exp_i rapOp_iter)

/-- Precomposition, especially with injective affine maps and one-variable slices. -/
class SchContract.Compose : Prop where
  rapOp_comp : ∀r E F G, ∀ {f : E → F}, f.HasTemperateGrowth →
    (∃ (k : ℕ) (C : ℝ), ∀ x, ‖x‖ ≤ C * (1 + ‖f x‖) ^ k) →
    RapOp (fun (g : F → G) x ↦ g (f x))
  rapOp_compCLE : ∀r E F G, ∀ L : E ≃L[ℝ] F, RapOp (fun (g : F → G) x ↦ g (L x))
  rapOp_translate : ∀r E F, ∀ a : E, RapOp (fun (f : E → F) x ↦ f (x - a))

  comp_inj : ∀fd E, ∀r F G, ∀ {g : F → G}, Rapid g →
    ∀ {L : E →L[ℝ] F}, Function.Injective L → Rapid (fun x ↦ g (L x))
  spn_pre : ∀r E F G, ∀ {g : F → G}, Rapid g → ∀ (L : E →L[ℝ] F) {C : ℝ},
    (∀ x, ‖x‖ ≤ C * ‖L x‖) → ∀ n,
    spn n (fun x ↦ g (L x)) ≤ max 1 C ^ n * max 1 ‖L‖ ^ n * spn n g
  compCLE : ∀r E F G, ∀ {g : F → G}, Rapid g → ∀ L : E ≃L[ℝ] F,
    Rapid (fun x ↦ g (L x))
  spn_compCLE : ∀r E F G, ∀ {g : F → G}, Rapid g → ∀ (L : E ≃L[ℝ] F) n,
    spn n (fun x ↦ g (L x)) ≤ max 1 ‖L.symm.toContinuousLinearMap‖ ^ n *
      max 1 ‖L.toContinuousLinearMap‖ ^ n * spn n g
  translate : ∀r E F, ∀ {f : E → F}, Rapid f → ∀ a, Rapid (fun x ↦ f (x - a))
  spn_translate : ∀r E F, ∀ {f : E → F}, Rapid f → ∀ a n,
    spn n (fun x ↦ f (x - a)) ≤ (1 + ‖a‖) ^ n * spn n f
  reflect : ∀r E F, ∀ {f : E → F}, Rapid f → Rapid (fun x ↦ f (-x))
  spn_reflect : ∀r E F, ∀ {f : E → F}, Rapid f → ∀ n, spn n (fun x ↦ f (-x)) = spn n f

  swap : ∀r E F G, ∀ {f : E × F → G}, Rapid f → Rapid (fun x : F × E ↦ f (x.2, x.1))
  spn_swap : ∀r E F G, ∀ {f : E × F → G}, Rapid f → ∀ n,
    spn n (fun x : F × E ↦ f (x.2, x.1)) = spn n f
  slice : ∀r E F G, ∀ {f : E × F → G}, Rapid f → ∀ x, Rapid (fun y ↦ f (x, y))
  slice' : ∀r E F G, ∀ {f : E × F → G}, Rapid f → ∀ y, Rapid (fun x ↦ f (x, y))
  spn_slice : ∀r E F G, ∀ {f : E × F → G}, Rapid f → ∀ x n,
    spn n (fun y ↦ f (x, y)) ≤ spn n f
  spn_slice_decay : ∀r E F G, ∀ {f : E × F → G}, Rapid f → ∀ x n m,
    (1 + ‖x‖) ^ n * spn m (fun y ↦ f (x, y)) ≤ spn (n + m) f

export SchContract.Compose (rapOp_comp rapOp_compCLE rapOp_translate)

namespace Rapid
export SchContract.Compose (comp_inj spn_pre compCLE spn_compCLE translate spn_translate
  reflect spn_reflect swap spn_swap slice slice' spn_slice spn_slice_decay)
end Rapid

/-! ## Limits, sums, integrals -/

/-- Convergence, including a criterion from bounds and pointwise convergence.
This also includes a boundedness criterion for operators. -/
class SchContract.Limits : Prop where
  /-- With seminorms bounded and pointwise convergence, upgrade to a rapid limit
    (including smoothness and bounds for the limit). -/
  of_bounded : ∀fd E, ∀ban F, ∀ {I : Type} {f : I → E → F} {l : Filter I} [l.NeBot]
    {g : E → F}, (∀ᶠ i in l, Rapid (f i)) → (∀ n, ∃ C, ∀ᶠ i in l, spn n (f i) ≤ C) →
    (∀ x, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) → RapLim f l g
  tendsto_spn : ∀r E F, ∀ {I : Type} {f : I → E → F} {l : Filter I} {g : E → F},
    RapLim f l g → ∀ n, Tendsto (fun i ↦ spn n (f i)) l (𝓝 (spn n g))
  bounded : ∀r E F, ∀ {I : Type} {f : I → E → F} {l : Filter I} {g : E → F},
    RapLim f l g → ∀ n, ∃ C, ∀ᶠ i in l, spn n (f i) ≤ C
  smul : ∀r E F, ∀ {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {I : Type} {f : I → E → F} {l : Filter I} {g : E → F} {a : I → 𝕜} {b : 𝕜},
    RapLim f l g → Tendsto a l (𝓝 b) → RapLim (fun i ↦ a i • f i) l (b • g)
  comp : ∀r E F, ∀ {I J : Type} {f : I → E → F} {l : Filter I} {g : E → F} {u : J → I}
    {l' : Filter J}, RapLim f l g → Tendsto u l' l → RapLim (fun j ↦ f (u j)) l' g
  tendsto_eval : ∀r E F, ∀ {I : Type} {f : I → E → F} {l : Filter I} {g : E → F}
    {x : I → E} {z : E}, RapLim f l g → Tendsto x l (𝓝 z) →
    Tendsto (fun i ↦ f i (x i)) l (𝓝 (g z))

  of_bounded_seq : ∀r E F G H, ∀ {T : (E → F) → G → H},
    (∀ ⦃f g⦄, Rapid f → Rapid g → T (f + g) = T f + T g) →
    (∀ (r : ℝ) ⦃f⦄, Rapid f → T (r • f) = r • T f) →
    (∀ u : ℕ → E → F, RapidFam u → RapidFam fun j ↦ T (u j)) → RapOp T
  rapObs_of_bounded_seq : ∀r E F G, ∀ {T : (E → F) → G},
    (∀ ⦃f g⦄, Rapid f → Rapid g → T (f + g) = T f + T g) →
    (∀ (r : ℝ) ⦃f⦄, Rapid f → T (r • f) = r • T f) →
    (∀ u : ℕ → E → F, RapidFam u → ∃ C, ∀ j, ‖T (u j)‖ ≤ C) → RapObs T

namespace RapLim
export SchContract.Limits (of_bounded tendsto_spn bounded smul comp tendsto_eval)
end RapLim

namespace RapOp
export SchContract.Limits (of_bounded_seq)
end RapOp

export SchContract.Limits (rapObs_of_bounded_seq)

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Absolute summability in every seminorm. Sums will always be written pointwise. -/
structure RapSum {I : Type} (f : I → E → F) : Prop where
  rapid (i : I) : Rapid (f i)
  spn_sum (n : ℕ) : Summable fun i ↦ spn n (f i)

/-- Pointwise measurable family with integrable bounds for every seminorm. -/
structure RapInt {I : Type} [MeasurableSpace I] (f : I → E → F) (μ : Measure I) : Prop where
  rapid : ∀ᵐ i ∂μ, Rapid (f i)
  meas (x : E) : AEStronglyMeasurable (fun i ↦ f i x) μ
  bound (n : ℕ) : ∃ b : I → ℝ, Integrable b μ ∧ ∀ᵐ i ∂μ, spn n (f i) ≤ b i

end

/-- Absolutely convergent sums. -/
class SchContract.Sums : Prop where
  lim : ∀fd E, ∀ban F, ∀ {I : Type} {f : I → E → F}, RapSum f →
    RapLim (fun s : Finset I ↦ ∑ i ∈ s, f i) atTop (fun x ↦ ∑' i, f i x)
  rapid_tsum : ∀fd E, ∀ban F, ∀ {I : Type} {f : I → E → F}, RapSum f →
    Rapid (fun x ↦ ∑' i, f i x)
  spn_tsum : ∀fd E, ∀ban F, ∀ {I : Type} {f : I → E → F}, RapSum f →
    ∀ n, spn n (fun x ↦ ∑' i, f i x) ≤ ∑' i, spn n (f i)
  hasSum : ∀fd E, ∀ban F, ∀r G,
    ∀ {I : Type} {T : (E → F) → G} {f : I → E → F}, RapObs T → RapSum f →
    HasSum (fun i ↦ T (f i)) (T fun x ↦ ∑' i, f i x)
  tsum : ∀fd E, ∀ban F, ∀r G H,
    ∀ {I : Type} {T : (E → F) → G → H} {f : I → E → F}, RapOp T → RapSum f →
    T (fun x ↦ ∑' i, f i x) = fun y ↦ ∑' i, T (f i) y
  rapSum : ∀r E F G H, ∀ {I : Type} {T : (E → F) → G → H} {f : I → E → F},
    RapOp T → RapSum f → RapSum fun i ↦ T (f i)

namespace RapSum
export SchContract.Sums (lim rapid_tsum spn_tsum)
end RapSum

namespace RapObs
export SchContract.Sums (hasSum)
end RapObs

namespace RapOp
export SchContract.Sums (tsum rapSum)
end RapOp

/-- Integration pointwise, with integrable bounds for each seminorm.
Continuous linear operations pass under these integrals. -/
class SchContract.Integral : Prop where
  rapid_integral : ∀fd E, ∀ban F,
    ∀ {I : Type} [MeasurableSpace I] {μ : Measure I} {f : I → E → F},
    RapInt f μ → Rapid (fun x ↦ ∫ i, f i x ∂μ)
  spn_integral : ∀fd E, ∀ban F,
    ∀ {I : Type} [MeasurableSpace I] {μ : Measure I} {f : I → E → F},
    RapInt f μ → ∀ n, spn n (fun x ↦ ∫ i, f i x ∂μ) ≤ ∫ i, spn n (f i) ∂μ
  integrable_spn : ∀fd E, ∀ban F,
    ∀ {I : Type} [MeasurableSpace I] {μ : Measure I} {f : I → E → F},
    RapInt f μ → ∀ n, Integrable (fun i ↦ spn n (f i)) μ
  integrable_apply : ∀r E F, ∀ {I : Type} [MeasurableSpace I] {μ : Measure I} {f : I → E → F},
    RapInt f μ → ∀ x, Integrable (fun i ↦ f i x) μ

  integrable : ∀fd E, ∀ban F, ∀r G, ∀ {T : (E → F) → G} {I : Type} [MeasurableSpace I]
    {μ : Measure I} {f : I → E → F},
    RapObs T → RapInt f μ → Integrable (fun i ↦ T (f i)) μ
  integral : ∀fd E, ∀ban F G, ∀ {T : (E → F) → G} {I : Type} [MeasurableSpace I]
    {μ : Measure I} {f : I → E → F}, RapObs T → RapInt f μ →
    T (fun x ↦ ∫ i, f i x ∂μ) = ∫ i, T (f i) ∂μ
  rapInt : ∀fd E, ∀ban F, ∀r G H, ∀ {T : (E → F) → G → H} {I : Type} [MeasurableSpace I]
    {μ : Measure I} {f : I → E → F},
    RapOp T → RapInt f μ → RapInt (fun i ↦ T (f i)) μ
  integral_apply : ∀fd E, ∀ban F, ∀r G, ∀ban H,
    ∀ {T : (E → F) → G → H} {I : Type} [MeasurableSpace I] {μ : Measure I} {f : I → E → F},
    RapOp T → RapInt f μ →
    T (fun x ↦ ∫ i, f i x ∂μ) = fun y ↦ ∫ i, T (f i) y ∂μ

namespace RapInt
export SchContract.Integral (rapid_integral spn_integral integrable_spn integrable_apply)
end RapInt

namespace RapObs
export SchContract.Integral (integrable integral)
end RapObs

namespace RapOp
export SchContract.Integral (rapInt integral_apply)
end RapOp

/-! ## Acting on one variable

`RapOp.innerOp` is again a Schwartz-continuous operator; `RapObs.innerObs` upgrades an
observation to an operator. Both act on the second variable; use `Rapid.swap` to switch.
-/

/-- Lifting linear operations with one variable frozen as a parameter:
the result is again a continuous linear operation on rapid functions. -/
class SchContract.Partial : Prop where
  slice_lim : ∀r E F G, ∀ {f : E × F → G}, Rapid f →
    ∀ x, RapLim (fun p y ↦ f (p, y)) (𝓝 x) (fun y ↦ f (x, y))
  spn_slice_sub : ∀r E F G, ∀ {f : E × F → G}, Rapid f → ∀ x x' n,
    spn n (fun y ↦ f (x, y) - f (x', y)) ≤ ‖x - x'‖ * spn (n + 1) f

  innerOp : ∀fd E F, ∀ban G, ∀fd H, ∀ban I, ∀ {T : (F → G) → H → I}, RapOp T →
    RapOp (fun (f : E × F → G) (p : E × H) ↦ T (fun y ↦ f (p.1, y)) p.2)
  spn_innerOp : ∀fd E F, ∀ban G, ∀fd H, ∀ban I, ∀ {T : (F → G) → H → I}, RapOp T →
    ∀ {n m : ℕ} {C : ℝ}, 0 ≤ C → (∀ ⦃g⦄, Rapid g → spn n (T g) ≤ C * spn m g) →
    ∀ {f : E × F → G}, Rapid f →
    spn n (fun p : E × H ↦ T (fun y ↦ f (p.1, y)) p.2) ≤ 2 ^ n * C * spn (n + m) f

  innerObs : ∀fd E F, ∀ban G H, ∀ {T : (F → G) → H}, RapObs T →
    RapOp (fun (f : E × F → G) x ↦ T (fun y ↦ f (x, y)))
  spn_innerObs : ∀fd E F, ∀ban G H, ∀ {T : (F → G) → H}, RapObs T →
    ∀ {m : ℕ} {C : ℝ}, 0 ≤ C → (∀ ⦃g⦄, Rapid g → ‖T g‖ ≤ C * spn m g) →
    ∀ {f : E × F → G}, Rapid f → ∀ n,
    spn n (fun x ↦ T (fun y ↦ f (x, y))) ≤ C * spn (n + m) f
  fderiv_innerObs : ∀fd E F, ∀ban G H, ∀ {T : (F → G) → H}, RapObs T →
    ∀ {f : E × F → G}, Rapid f → ∀ x v,
    fderiv ℝ (fun p ↦ T (fun y ↦ f (p, y))) x v = T (fun y ↦ fderiv ℝ f (x, y) (v, 0))

namespace Rapid
export SchContract.Partial (slice_lim spn_slice_sub)
end Rapid

namespace RapOp
export SchContract.Partial (innerOp spn_innerOp)
end RapOp

namespace RapObs
export SchContract.Partial (innerObs spn_innerObs fderiv_innerObs)
end RapObs

/-! ## Smooth families -/

/-- Rapid family near `p`: jointly rapid, locally in the parameter. Equivalent (for finite
dimensional parameter) to smoothness with all derivatives satisfying locally uniform rapid
estimates, where the neighborhood of the point is common to all orders. -/
def RapAt {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : P → E → F) (p : P) : Prop :=
  ∃ g : P × E → F, Rapid g ∧ f =ᶠ[𝓝 p] (fun q x ↦ g (q, x))

/-- Smoothly parametrized rapid functions, their derivatives, and application
of operations to them. For smooth reparametrization or precomposition we require
smoothness throughout a neighborhood of the parameter. -/
class SchContract.Parameters : Prop where
  rapid : ∀r P E F, ∀ {f : P → E → F} {p}, RapAt f p → Rapid (f p)
  eventually : ∀r P E F, ∀ {f : P → E → F} {p}, RapAt f p → ∀ᶠ q in 𝓝 p, RapAt f q
  smooth : ∀r P E F, ∀ {f : P → E → F} {p}, RapAt f p →
    ∀ x, ContDiffAt ℝ ∞ (fun z : P × E ↦ f z.1 z.2) (p, x)
  continuous : ∀r P E F, ∀ {f : P → E → F} {p}, RapAt f p → RapLim f (𝓝 p) (f p)
  diff : ∀r P E F, ∀ {f : P → E → F} {p}, RapAt f p →
    RapAt (fun q x ↦ fderiv ℝ (fun a ↦ f a x) q) p
  diff_apply : ∀r P E F, ∀ {f : P → E → F} {p}, RapAt f p →
    ∀ v, RapAt (fun q x ↦ fderiv ℝ (fun a ↦ f a x) q v) p
  slope : ∀fd P E, ∀ban F, ∀ {f : P → E → F} {p}, RapAt f p → ∀ v,
    RapLim (fun t : ℝ ↦ t⁻¹ • (f (p + t • v) - f p)) (𝓝[≠] 0)
      (fun x ↦ fderiv ℝ (fun a ↦ f a x) p v)

  const : ∀fd P, ∀r E F, ∀ {f : E → F}, Rapid f → ∀ p : P, RapAt (fun _ ↦ f) p
  of_decay : ∀fd P, ∀r E F, ∀ {f : P → E → F} {p : P} {U : Set P}, U ∈ 𝓝 p →
    (∀ q ∈ U, ∀ x, ContDiffAt ℝ ∞ (fun z : P × E ↦ f z.1 z.2) (q, x)) →
    (∀ i n : ℕ, ∃ C : ℝ, ∀ q ∈ U, ∀ x : E,
      (1 + ‖x‖) ^ n * ‖iteratedFDeriv ℝ i (fun z : P × E ↦ f z.1 z.2) (q, x)‖ ≤ C) →
    RapAt f p
  of_compact : ∀fd P, ∀r E F, ∀ {f : P → E → F} {p : P} {K : Set E}, IsCompact K →
    (∀ᶠ q in 𝓝 p, ∀ x, ContDiffAt ℝ ∞ (fun z : P × E ↦ f z.1 z.2) (q, x)) →
    (∀ᶠ q in 𝓝 p, ∀ x ∉ K, f q x = 0) → RapAt f p

  param_comp : ∀fd P, ∀r Q E F, ∀ {f : Q → E → F} {h : P → Q} {p}, RapAt f (h p) →
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ h q) → RapAt (fun q ↦ f (h q)) p
  pre_affine : ∀fd P E, ∀r F G, ∀ {f : P → F → G} {p}, RapAt f p →
    ∀ {A : P → E →L[ℝ] F} {b : P → F}, (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ A q) →
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ b q) → Function.Injective (A p) →
    RapAt (fun q x ↦ f q (A q x + b q)) p
  param_temp_mul : ∀r P E, ∀ {𝕜 : Type} [RCLike 𝕜] {f : P → E → 𝕜} {p}, RapAt f p →
    ∀ {g : P × E → 𝕜}, g.HasTemperateGrowth → RapAt (fun q x ↦ g (q, x) * f q x) p

  rapAt : ∀fd P E, ∀ban F, ∀fd G, ∀ban H, ∀ {T : (E → F) → G → H}, RapOp T →
    ∀ {f : P → E → F} {p}, RapAt f p → RapAt (fun q ↦ T (f q)) p
  smooth_param : ∀fd P E, ∀ban F G, ∀ {T : (E → F) → G}, RapObs T →
    ∀ {f : P → E → F} {p}, RapAt f p → ContDiffAt ℝ ∞ (fun q ↦ T (f q)) p
  fderiv_param : ∀fd P E, ∀ban F G, ∀ {T : (E → F) → G}, RapObs T →
    ∀ {f : P → E → F} {p}, RapAt f p → ∀ v,
    fderiv ℝ (fun q ↦ T (f q)) p v = T (fun x ↦ fderiv ℝ (fun q ↦ f q x) p v)

namespace RapAt
export SchContract.Parameters (rapid eventually smooth continuous diff diff_apply slope const
  of_decay of_compact param_comp pre_affine param_temp_mul)
end RapAt

namespace RapOp
export SchContract.Parameters (rapAt)
end RapOp

namespace RapObs
export SchContract.Parameters (smooth_param fderiv_param)
end RapObs

/-! ## Square integrals -/

-- Scalar identities here even make sense when integrals fail to exist.

section
variable {X : Type} [MeasureSpace X]

theorem norm2_nonneg (f : X → ℂ) : 0 ≤ norm2 f := Real.sqrt_nonneg _

theorem norm2_sq (f : X → ℂ) : norm2 f ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))

theorem ip2_conj (f g : X → ℂ) : conj (ip2 f g) = ip2 g f := by
  unfold ip2
  rw [← integral_conj]
  simp only [map_mul, starRingEnd_self_apply, mul_comm]

theorem ip2_self (f : X → ℂ) : ip2 f f = ↑(norm2 f ^ 2) := by
  rw [norm2_sq, ← integral_complex_ofReal]
  simp [ip2, Complex.conj_mul']

theorem ip2_smul_right (f g : X → ℂ) (c : ℂ) : ip2 f (c • g) = c * ip2 f g := by
  simp only [ip2, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

theorem ip2_smul_left (f g : X → ℂ) (c : ℂ) : ip2 (c • f) g = conj c * ip2 f g := by
  rw [← ip2_conj, ip2_smul_right, map_mul, ip2_conj]

theorem norm2_smul (f : X → ℂ) (c : ℂ) : norm2 (c • f) = ‖c‖ * norm2 f := by
  simp only [norm2, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

end

/-- Haar integration, L² bounds and integration by parts. -/
class SchContract.Square : Prop where
  norm2_eq_zero : ∀vol E, ∀ {f : E → ℂ}, Rapid f → (norm2 f = 0 ↔ f = 0)
  ip2_add_right : ∀vol E, ∀ {f g h : E → ℂ}, Rapid f → Rapid g → Rapid h →
    ip2 f (g + h) = ip2 f g + ip2 f h
  ip2_add_left : ∀vol E, ∀ {f g h : E → ℂ}, Rapid f → Rapid g → Rapid h →
    ip2 (f + g) h = ip2 f h + ip2 g h
  ip2_le : ∀vol E, ∀ {f g : E → ℂ}, Rapid f → Rapid g → ‖ip2 f g‖ ≤ norm2 f * norm2 g
  norm2_add : ∀vol E, ∀ {f g : E → ℂ}, Rapid f → Rapid g →
    norm2 (f + g) ≤ norm2 f + norm2 g
  norm2_sub : ∀vol E, ∀ {f g : E → ℂ}, Rapid f → Rapid g →
    norm2 (f - g) ≤ norm2 f + norm2 g
  rapObs_ip2 : ∀vol E, ∀ {f : E → ℂ}, Rapid f → RapObs (ip2 f)

  norm2_est : ∀vol E, ∃ C, 0 < C ∧ ∀ ⦃f : E → ℂ⦄, Rapid f →
    norm2 f ≤ C * spn (Module.finrank ℝ E + 1) f
  integral_norm_est : ∀vol E, ∀r F,
    ∃ C, 0 < C ∧ ∀ ⦃f : E → F⦄, Rapid f →
    ∫ x, ‖f x‖ ≤ C * spn (Module.finrank ℝ E + 1) f
  rapObs_integral : ∀vol E, ∀ban F, RapObs (fun f : E → F ↦ ∫ x, f x)

  norm2_lim : ∀vol E, ∀ {I : Type} {a : I → E → ℂ} {l : Filter I} {f : E → ℂ},
    RapLim a l f → Tendsto (fun i ↦ norm2 (a i)) l (𝓝 (norm2 f))
  ip2_lim : ∀vol E, ∀ {I : Type} {a b : I → E → ℂ} {l : Filter I} {f g : E → ℂ},
    RapLim a l f → RapLim b l g → Tendsto (fun i ↦ ip2 (a i) (b i)) l (𝓝 (ip2 f g))

  integral_fderiv : ∀vol E, ∀ban F, ∀ {f : E → F}, Rapid f →
    ∀ v, (∫ x, fderiv ℝ f x v) = 0
  ip2_fderiv : ∀vol E, ∀ {f g : E → ℂ}, Rapid f → Rapid g → ∀ v,
    ip2 (fun x ↦ fderiv ℝ f x v) g = -ip2 f (fun x ↦ fderiv ℝ g x v)

  rapInt_slice : ∀vol E, ∀r F G, ∀ {f : E × F → G}, Rapid f →
    RapInt (fun x y ↦ f (x, y)) volume

namespace Rapid
export SchContract.Square (norm2_eq_zero ip2_add_right ip2_add_left ip2_le norm2_add norm2_sub
  rapObs_ip2 integral_fderiv ip2_fderiv rapInt_slice)
end Rapid

export SchContract.Square (norm2_est integral_norm_est rapObs_integral)

namespace RapLim
export SchContract.Square (norm2_lim ip2_lim)
end RapLim

/-! ## Fourier transform -/

/-- The normalized Fourier transform for complex rapid functions
on Cartesian spaces. -/
class SchContract.Fourier : Prop where
  rapOp_SFT : ∀cart E, RapOp (fun f : E → ℂ ↦ SFT f)
  rapOp_iSFT : ∀cart E, RapOp (fun f : E → ℂ ↦ iSFT f)
  SFT_smul : ∀cart E, ∀ (f : E → ℂ) (c : ℂ), SFT (c • f) = c • SFT f
  iSFT_smul : ∀cart E, ∀ (f : E → ℂ) (c : ℂ), iSFT (c • f) = c • iSFT f
  spn_SFT_est : ∀cart E, ∀ n, ∃ C, 0 < C ∧ ∀ ⦃f : E → ℂ⦄, Rapid f →
    spn n (SFT f) ≤ C * spn (n + Module.finrank ℝ E + 1) f
  SFT_conj : ∀cart E, ∀ f : E → ℂ, SFT (fun x ↦ conj (f x)) = fun ξ ↦ conj (iSFT f ξ)

  sft : ∀cart E, ∀ {f : E → ℂ}, Rapid f → Rapid (SFT f)
  isft : ∀cart E, ∀ {f : E → ℂ}, Rapid f → Rapid (iSFT f)
  iSFT_SFT : ∀cart E, ∀ {f : E → ℂ}, Rapid f → iSFT (SFT f) = f
  SFT_iSFT : ∀cart E, ∀ {f : E → ℂ}, Rapid f → SFT (iSFT f) = f
  SFT_SFT : ∀cart E, ∀ {f : E → ℂ}, Rapid f → SFT (SFT f) = fun x ↦ f (-x)
  SFT_fderiv : ∀cart E, ∀ {f : E → ℂ}, Rapid f → ∀ v,
    SFT (fun x ↦ fderiv ℝ f x v) = fun ξ ↦ Complex.I * pairing v ξ * SFT f ξ
  fderiv_SFT : ∀cart E, ∀ {f : E → ℂ}, Rapid f → ∀ ξ v,
    fderiv ℝ (SFT f) ξ v = SFT (fun x ↦ -Complex.I * pairing v x * f x) ξ
  SFT_translate : ∀cart E, ∀ {f : E → ℂ}, Rapid f → ∀ a,
    SFT (fun x ↦ f (x - a)) = fun ξ ↦ Complex.exp (-Complex.I * pairing a ξ) * SFT f ξ
  SFT_modulate : ∀cart E, ∀ {f : E → ℂ}, Rapid f → ∀ a,
    SFT (fun x ↦ Complex.exp (Complex.I * pairing a x) * f x) = fun ξ ↦ SFT f (ξ - a)

  integral_SFT : ∀cart E, ∀ {f g : E → ℂ}, Rapid f → Rapid g →
    (∫ ξ, SFT f ξ * g ξ) = ∫ x, f x * SFT g x
  ip2_SFT : ∀cart E, ∀ {f g : E → ℂ}, Rapid f → Rapid g →
    ip2 (SFT f) (SFT g) = ip2 f g
  norm2_SFT : ∀cart E, ∀ {f : E → ℂ}, Rapid f → norm2 (SFT f) = norm2 f

  SFT_prod : ∀cart E, ∀cart F, ∀ {f : E × F → ℂ}, Rapid f → ∀ ξ η,
    SFT f (ξ, η) = SFT (fun x ↦ SFT (fun y ↦ f (x, y)) η) ξ
  SFT_tensor : ∀cart E, ∀cart F, ∀ {f : E → ℂ} {g : F → ℂ}, Rapid f → Rapid g →
    SFT (fun x : E × F ↦ f x.1 * g x.2) = fun ξ ↦ SFT f ξ.1 * SFT g ξ.2

export SchContract.Fourier (rapOp_SFT rapOp_iSFT SFT_smul iSFT_smul spn_SFT_est SFT_conj)

namespace Rapid
export SchContract.Fourier (sft isft iSFT_SFT SFT_iSFT SFT_SFT SFT_fderiv fderiv_SFT
  SFT_translate SFT_modulate integral_SFT ip2_SFT norm2_SFT SFT_prod SFT_tensor)
end Rapid

/-! ## Density -/

/-- Approximation by compact supports, and extensionality via tensor tests. -/
class SchContract.Density : Prop where
  compact_approx : ∀fd E, ∀ban F, ∀ {f : E → F}, Rapid f →
    ∃ g : ℕ → E → F,
      (∀ n, Rapid (g n) ∧ HasCompactSupport (g n) ∧ tsupport (g n) ⊆ tsupport f) ∧
      RapLim g atTop f
  /-- Tensor tests detect distributions. -/
  ext_tensor : ∀fd E F, ∀ban G, ∀ {S T : (E × F → ℂ) → G},
    RapObs S → RapObs T →
    (∀ ⦃f : E → ℂ⦄ ⦃g : F → ℂ⦄, Rapid f → Rapid g →
      S (fun x ↦ f x.1 * g x.2) = T (fun x ↦ f x.1 * g x.2)) →
    ∀ ⦃h⦄, Rapid h → S h = T h
  /-- Interchange for complex-linear observations. -/
  exchange : ∀fd E F, ∀ {S : (E → ℂ) → ℂ} {T : (F → ℂ) → ℂ},
    RapObs S → RapObs T →
    (∀ (c : ℂ) ⦃f⦄, Rapid f → S (c • f) = c • S f) →
    (∀ (c : ℂ) ⦃g⦄, Rapid g → T (c • g) = c • T g) →
    ∀ {h : E × F → ℂ}, Rapid h →
    S (fun x ↦ T (fun y ↦ h (x, y))) = T (fun y ↦ S (fun x ↦ h (x, y)))

namespace Rapid
export SchContract.Density (compact_approx)
end Rapid

namespace RapObs
export SchContract.Density (ext_tensor exchange)
end RapObs

/-- Contract for the Schwartz toolkit. -/
class SchAPI : Prop extends SchContract.Multiply,
    SchContract.Compose,
    SchContract.Limits,
    SchContract.Sums,
    SchContract.Integral,
    SchContract.Partial,
    SchContract.Parameters,
    SchContract.Square,
    SchContract.Fourier,
    SchContract.Density

/-! ## Further combinators

We only assume the relevant pieces of `SchAPI` here, so combinators can be reused
in the construction of the provider.
-/

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace RapOp

variable {S T : (E → F) → G → H}

theorem of_bound
    (hrap : ∀ ⦃f⦄, Rapid f → Rapid (T f))
    (hadd : ∀ ⦃f g⦄, Rapid f → Rapid g → T (f + g) = T f + T g)
    (hsmul : ∀ (r : ℝ) ⦃f⦄, Rapid f → T (r • f) = r • T f)
    (hb : ∀ n, ∃ m C, ∀ ⦃f⦄, Rapid f → spn n (T f) ≤ C * spn m f) : RapOp T := by
  refine ⟨hrap, hadd, hsmul, fun n ↦ ?_⟩
  obtain ⟨m, C, h⟩ := hb n
  exact ⟨m, max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun _ hf ↦
    (h hf).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (spn_nonneg ..))⟩

theorem congr (hS : RapOp S) (h : ∀ ⦃f⦄, Rapid f → S f = T f) : RapOp T where
  rapid _ hf := h hf ▸ hS.rapid hf
  add _ _ hf hg := by rw [← h (hf.add hg), ← h hf, ← h hg, hS.add hf hg]
  smul r _ hf := by rw [← h (hf.smul r), ← h hf, hS.smul r hf]
  bound n := by
    obtain ⟨m, C, hC, hb⟩ := hS.bound n
    exact ⟨m, C, hC, fun _ hf ↦ h hf ▸ hb hf⟩

theorem op_add (hS : RapOp S) (hT : RapOp T) : RapOp (fun f ↦ S f + T f) where
  rapid _ hf := (hS.rapid hf).add (hT.rapid hf)
  add _ _ hf hg := by rw [hS.add hf hg, hT.add hf hg, add_add_add_comm]
  smul r _ hf := by rw [hS.smul r hf, hT.smul r hf, smul_add]
  bound n := by
    obtain ⟨m, C, hC, h⟩ := hS.bound n
    obtain ⟨m', D, hD, h'⟩ := hT.bound n
    refine ⟨max m m', C + D, add_pos hC hD, fun f hf ↦
      ((hS.rapid hf).spn_add (hT.rapid hf) n).trans ?_⟩
    rw [add_mul]
    exact add_le_add
      ((h hf).trans (mul_le_mul_of_nonneg_left (hf.spn_mono (le_max_left ..)) hC.le))
      ((h' hf).trans (mul_le_mul_of_nonneg_left (hf.spn_mono (le_max_right ..)) hD.le))

theorem op_smul {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 H] [SMulCommClass ℝ 𝕜 H]
    (hS : RapOp S) (c : 𝕜) : RapOp (fun f ↦ c • S f) :=
  (rapOp_post (c • ContinuousLinearMap.id ℝ H)).comp hS

theorem op_neg (hS : RapOp S) : RapOp (fun f ↦ -S f) := by
  simpa only [neg_one_smul] using hS.op_smul (-1 : ℝ)

theorem op_sub (hS : RapOp S) (hT : RapOp T) : RapOp (fun f ↦ S f - T f) := by
  simpa only [sub_eq_add_neg] using hS.op_add hT.op_neg

end RapOp

theorem rapOp_zero : RapOp (fun _ : E → F ↦ (0 : G → H)) :=
  .of_bound (fun _ _ ↦ rapid_zero) (fun _ _ _ _ ↦ (add_zero _).symm)
    (fun _ _ _ ↦ (smul_zero _).symm) (fun _ ↦ ⟨0, 0, fun _ _ ↦ by rw [spn_zero, zero_mul]⟩)

theorem rapOp_sum {I : Type*} {s : Finset I} {T : I → (E → F) → G → H}
    (hT : ∀ i ∈ s, RapOp (T i)) : RapOp (fun f ↦ ∑ i ∈ s, T i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using rapOp_zero
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hT i (Finset.mem_insert_self ..)).op_add
      (ih fun j hj ↦ hT j (Finset.mem_insert_of_mem hj))

namespace RapObs

variable {S T : (E → F) → G}

theorem of_bound
    (hadd : ∀ ⦃f g⦄, Rapid f → Rapid g → T (f + g) = T f + T g)
    (hsmul : ∀ (r : ℝ) ⦃f⦄, Rapid f → T (r • f) = r • T f)
    (hb : ∃ m C, ∀ ⦃f⦄, Rapid f → ‖T f‖ ≤ C * spn m f) : RapObs T := by
  obtain ⟨m, C, h⟩ := hb
  exact ⟨hadd, hsmul, m, max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun _ hf ↦
    (h hf).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (spn_nonneg ..))⟩

theorem post (hS : RapObs S) (L : G →L[ℝ] H) : RapObs (fun f ↦ L (S f)) := by
  refine .of_bound (fun _ _ hf hg ↦ by rw [hS.add hf hg, map_add])
    (fun r _ hf ↦ by rw [hS.smul r hf, map_smul]) ?_
  obtain ⟨m, C, _, h⟩ := hS.bound
  exact ⟨m, ‖L‖ * C, fun f hf ↦ by
    rw [mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h hf) (norm_nonneg _))⟩

theorem congr (hS : RapObs S) (h : ∀ ⦃f⦄, Rapid f → S f = T f) : RapObs T where
  add _ _ hf hg := by rw [← h (hf.add hg), ← h hf, ← h hg, hS.add hf hg]
  smul r _ hf := by rw [← h (hf.smul r), ← h hf, hS.smul r hf]
  bound := by
    obtain ⟨m, C, hC, hb⟩ := hS.bound
    exact ⟨m, C, hC, fun _ hf ↦ h hf ▸ hb hf⟩

theorem op_add (hS : RapObs S) (hT : RapObs T) : RapObs (fun f ↦ S f + T f) where
  add _ _ hf hg := by rw [hS.add hf hg, hT.add hf hg, add_add_add_comm]
  smul r _ hf := by rw [hS.smul r hf, hT.smul r hf, smul_add]
  bound := by
    obtain ⟨m, C, hC, h⟩ := hS.bound
    obtain ⟨m', D, hD, h'⟩ := hT.bound
    refine ⟨max m m', C + D, add_pos hC hD, fun f hf ↦
      (norm_add_le ..).trans ?_⟩
    rw [add_mul]
    exact add_le_add
      ((h hf).trans (mul_le_mul_of_nonneg_left (hf.spn_mono (le_max_left ..)) hC.le))
      ((h' hf).trans (mul_le_mul_of_nonneg_left (hf.spn_mono (le_max_right ..)) hD.le))

theorem op_smul {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 G] [SMulCommClass ℝ 𝕜 G]
    (hS : RapObs S) (c : 𝕜) : RapObs (fun f ↦ c • S f) :=
  hS.post (c • ContinuousLinearMap.id ℝ G)

theorem op_neg (hS : RapObs S) : RapObs (fun f ↦ -S f) := by
  simpa only [neg_one_smul] using hS.op_smul (-1 : ℝ)

theorem op_sub (hS : RapObs S) (hT : RapObs T) : RapObs (fun f ↦ S f - T f) := by
  simpa only [sub_eq_add_neg] using hS.op_add hT.op_neg

end RapObs

theorem rapObs_zero : RapObs (fun _ : E → F ↦ (0 : G)) :=
  .of_bound (fun _ _ _ _ ↦ (add_zero _).symm)
    (fun _ _ _ ↦ (smul_zero _).symm) ⟨0, 0, fun _ _ ↦ by rw [norm_zero, zero_mul]⟩

theorem rapObs_sum {I : Type*} {s : Finset I} {T : I → (E → F) → G}
    (hT : ∀ i ∈ s, RapObs (T i)) : RapObs (fun f ↦ ∑ i ∈ s, T i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using rapObs_zero
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hT i (Finset.mem_insert_self ..)).op_add
      (ih fun j hj ↦ hT j (Finset.mem_insert_of_mem hj))

theorem rapOp_conj : RapOp (fun (f : E → ℂ) x ↦ conj (f x)) :=
  rapOp_post Complex.conjCLE.toContinuousLinearMap

section
variable [SchContract.Compose]

theorem rapOp_swap : RapOp (fun (f : E × F → G) (x : F × E) ↦ f (x.2, x.1)) :=
  rapOp_compCLE (ContinuousLinearEquiv.prodComm ℝ F E)

theorem rapOp_slice (x : E) : RapOp (fun (f : E × F → G) y ↦ f (x, y)) :=
  .of_bound (fun _ hf ↦ hf.slice x) (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun n ↦ ⟨n, 1, fun _ hf ↦ by rw [one_mul]; exact hf.spn_slice x n⟩)

end

section
variable [SchContract.Multiply] {𝕜 : Type} [RCLike 𝕜]

/-- Tensoring by `f` on the left. -/
theorem rapOp_tensor_mul_left {f : E → 𝕜} (hf : Rapid f) :
    RapOp (fun (g : F → 𝕜) (x : E × F) ↦ f x.1 * g x.2) := by
  refine .of_bound (fun _ hg ↦ hf.tensor_mul hg)
    (fun _ _ _ _ ↦ funext fun x ↦ mul_add ..)
    (fun r g _ ↦ funext fun x ↦ mul_smul_comm r (f x.1) (g x.2))
    (fun n ↦ ⟨n, 2 ^ n * spn n f, fun _ hg ↦ hf.spn_tensor_mul hg n⟩)

/-- Tensoring by `g` on the right. -/
theorem rapOp_tensor_mul_right {g : F → 𝕜} (hg : Rapid g) :
    RapOp (fun (f : E → 𝕜) (x : E × F) ↦ f x.1 * g x.2) := by
  refine .of_bound (fun _ hf ↦ hf.tensor_mul hg)
    (fun _ _ _ _ ↦ funext fun x ↦ add_mul ..)
    (fun r f _ ↦ funext fun x ↦ smul_mul_assoc r (f x.1) (g x.2))
    (fun n ↦ ⟨n, 2 ^ n * spn n g, fun _ hf ↦ ?_⟩)
  rw [mul_right_comm]
  exact hf.spn_tensor_mul hg n

end

section
variable {ι : Type} [Fintype ι] {X : ι → Type}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem pi_eq_sum [DecidableEq ι] (f : E → ∀ i, X i) :
    f = ∑ i, fun x ↦ ContinuousLinearMap.single ℝ X i (f x i) := by
  funext x
  rw [Finset.sum_apply]
  exact (Finset.univ_sum_single (f x)).symm

theorem rapid_pi_iff {f : E → ∀ i, X i} :
    Rapid f ↔ ∀ i, Rapid (fun x ↦ f x i) := by
  classical
  refine ⟨fun hf i ↦ hf.post (ContinuousLinearMap.proj i), fun hf ↦ ?_⟩
  rw [pi_eq_sum f]
  exact rapid_sum fun i _ ↦ (hf i).post _

theorem spn_pi_le {f : E → ∀ i, X i} (hf : ∀ i, Rapid (fun x ↦ f x i)) (n : ℕ) :
    spn n f ≤ ∑ i, spn n (fun x ↦ f x i) := by
  classical
  conv_lhs => rw [pi_eq_sum f]
  refine (spn_sum (fun i _ ↦ (hf i).post (ContinuousLinearMap.single ℝ X i)) n).trans
    (Finset.sum_le_sum fun i _ ↦ ((hf i).spn_post _ n).trans ?_)
  refine mul_le_of_le_one_left (spn_nonneg ..)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_)
  change ‖Pi.single i x‖ ≤ _
  rw [Pi.norm_single, one_mul]

theorem Rapid.spn_pi {f : E → ∀ i, X i} (hf : Rapid f) (i : ι) (n : ℕ) :
    spn n (fun x ↦ f x i) ≤ spn n f := by
  refine (hf.spn_post (ContinuousLinearMap.proj i) n).trans
    (mul_le_of_le_one_left (spn_nonneg ..)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_))
  rw [one_mul]
  exact norm_le_pi_norm x i

theorem rapOp_pi_iff {T : (E → F) → G → ∀ i, X i} :
    RapOp T ↔ ∀ i, RapOp (fun f x ↦ T f x i) := by
  classical
  refine ⟨fun h i ↦ (rapOp_post (ContinuousLinearMap.proj i)).comp h, fun h ↦ ?_⟩
  exact (rapOp_sum (s := Finset.univ) fun i _ ↦
    (rapOp_post (ContinuousLinearMap.single ℝ X i)).comp (h i)).congr fun f _ ↦
    (pi_eq_sum (T f)).symm

theorem rapObs_pi_iff {T : (E → F) → ∀ i, X i} :
    RapObs T ↔ ∀ i, RapObs (fun f ↦ T f i) := by
  classical
  refine ⟨fun h i ↦ h.post (ContinuousLinearMap.proj i), fun h ↦ ?_⟩
  exact (rapObs_sum (s := Finset.univ) fun i _ ↦
    (h i).post (ContinuousLinearMap.single ℝ X i)).congr fun f _ ↦
    Finset.univ_sum_single (T f)

end

theorem Rapid.prodMk {f : E → F} {g : E → G} (hf : Rapid f) (hg : Rapid g) :
    Rapid (fun x ↦ (f x, g x)) := by
  have h := (hf.post (ContinuousLinearMap.inl ℝ F G)).add
    (hg.post (ContinuousLinearMap.inr ℝ F G))
  change Rapid (fun x ↦ (f x + 0, 0 + g x)) at h
  simpa only [add_zero, zero_add] using h

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace RapAt

variable {f g : P → E → F} {p : P}

theorem congr (hf : RapAt f p) (h : f =ᶠ[𝓝 p] g) : RapAt g p := by
  obtain ⟨u, hu, e⟩ := hf
  exact ⟨u, hu, h.symm.trans e⟩

theorem joint {u : P × E → F} (hu : Rapid u) (p : P) :
    RapAt (fun q x ↦ u (q, x)) p := ⟨u, hu, EventuallyEq.rfl⟩

theorem add (hf : RapAt f p) (hg : RapAt g p) : RapAt (fun q ↦ f q + g q) p := by
  obtain ⟨u, hu, e⟩ := hf
  obtain ⟨v, hv, d⟩ := hg
  exact ⟨u + v, hu.add hv, e.add d⟩

theorem neg (hf : RapAt f p) : RapAt (fun q ↦ -f q) p := by
  obtain ⟨u, hu, e⟩ := hf
  exact ⟨-u, hu.neg, e.neg⟩

theorem sub (hf : RapAt f p) (hg : RapAt g p) : RapAt (fun q ↦ f q - g q) p := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

variable [SchContract.Multiply]

theorem bilin {h : P → E → G} (hf : RapAt f p) (hh : RapAt h p) (B : F →L[ℝ] G →L[ℝ] H) :
    RapAt (fun q x ↦ B (f q x) (h q x)) p := by
  obtain ⟨u, hu, e⟩ := hf
  obtain ⟨v, hv, d⟩ := hh
  refine ⟨_, hu.bilin hv B, ?_⟩
  filter_upwards [e, d] with q eq dq
  rw [eq, dq]

theorem mul {𝕜 : Type} [RCLike 𝕜] {f g : P → E → 𝕜} (hf : RapAt f p) (hg : RapAt g p) :
    RapAt (fun q x ↦ f q x * g q x) p :=
  hf.bilin hg (ContinuousLinearMap.mul ℝ 𝕜)

end RapAt
end

section
variable {I : Type*}

namespace RapidFam

variable {f g : I → E → F}

theorem const {f : E → F} (hf : Rapid f) : RapidFam (fun _ : I ↦ f) :=
  ⟨fun _ ↦ hf, fun _ ↦ ⟨_, fun _ ↦ le_rfl⟩⟩

theorem comp {J : Type*} (hf : RapidFam f) (u : J → I) : RapidFam (fun j ↦ f (u j)) :=
  ⟨fun _ ↦ hf.rapid _, fun n ↦ by
    obtain ⟨C, h⟩ := hf.bounded n
    exact ⟨C, fun _ ↦ h _⟩⟩

theorem add (hf : RapidFam f) (hg : RapidFam g) : RapidFam (fun i ↦ f i + g i) := by
  refine ⟨fun i ↦ (hf.rapid i).add (hg.rapid i), fun n ↦ ?_⟩
  obtain ⟨C, h⟩ := hf.bounded n
  obtain ⟨D, d⟩ := hg.bounded n
  exact ⟨C + D, fun i ↦ ((hf.rapid i).spn_add (hg.rapid i) n).trans
    (add_le_add (h i) (d i))⟩

theorem smul {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (hf : RapidFam f) {a : I → 𝕜} {A : ℝ} (ha : ∀ i, ‖a i‖ ≤ A) :
    RapidFam (fun i ↦ a i • f i) := by
  refine ⟨fun i ↦ (hf.rapid i).smul _, fun n ↦ ?_⟩
  obtain ⟨C, h⟩ := hf.bounded n
  refine ⟨A * C, fun i ↦ ?_⟩
  rw [(hf.rapid i).spn_smul]
  exact mul_le_mul (ha i) (h i) (spn_nonneg ..) ((norm_nonneg _).trans (ha i))

theorem neg (hf : RapidFam f) : RapidFam (fun i ↦ -f i) := by
  simpa only [neg_one_smul] using hf.smul (a := fun _ ↦ (-1 : ℝ)) (fun _ ↦ le_rfl)

theorem sub (hf : RapidFam f) (hg : RapidFam g) : RapidFam (fun i ↦ f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem of_le (hf : RapidFam f) {h : I → G → H} (hh : ∀ i, Rapid (h i))
    (hb : ∀ n, ∃ m C, 0 ≤ C ∧ ∀ i, spn n (h i) ≤ C * spn m (f i)) : RapidFam h := by
  refine ⟨hh, fun n ↦ ?_⟩
  obtain ⟨m, C, hC, h⟩ := hb n
  obtain ⟨D, d⟩ := hf.bounded m
  exact ⟨C * D, fun i ↦ (h i).trans (mul_le_mul_of_nonneg_left (d i) hC)⟩

theorem of_le₂ {J K : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {g : I → J → K}
    (hf : RapidFam f) (hg : RapidFam g) {h : I → G → H} (hh : ∀ i, Rapid (h i))
    (hb : ∀ n, ∃ m C, 0 ≤ C ∧ ∀ i, spn n (h i) ≤ C * spn m (f i) * spn m (g i)) :
    RapidFam h := by
  refine ⟨hh, fun n ↦ ?_⟩
  obtain ⟨m, C, hC, h⟩ := hb n
  obtain ⟨D, d⟩ := hf.bounded m
  obtain ⟨D', d'⟩ := hg.bounded m
  exact ⟨C * D * D', fun i ↦ (h i).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (d i) hC) (d' i) (spn_nonneg ..)
    (mul_nonneg hC ((spn_nonneg ..).trans (d i))))⟩

variable [SchContract.Multiply]

theorem bilin {h : I → E → G} (hf : RapidFam f) (hh : RapidFam h)
    (B : F →L[ℝ] G →L[ℝ] H) :
    RapidFam (fun i x ↦ B (f i x) (h i x)) :=
  hf.of_le₂ hh (fun i ↦ (hf.rapid i).bilin (hh.rapid i) B)
    (fun n ↦ ⟨n, _, by positivity, fun i ↦ (hf.rapid i).spn_bilin (hh.rapid i) B n⟩)

theorem mul {𝕜 : Type} [RCLike 𝕜] {f g : I → E → 𝕜} (hf : RapidFam f) (hg : RapidFam g) :
    RapidFam (fun i x ↦ f i x * g i x) :=
  hf.bilin hg (ContinuousLinearMap.mul ℝ 𝕜)

theorem tensor {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {h : I → J → G} (hf : RapidFam f) (hh : RapidFam h)
    (B : F →L[ℝ] G →L[ℝ] H) :
    RapidFam (fun i (x : E × J) ↦ B (f i x.1) (h i x.2)) :=
  hf.of_le₂ hh (fun i ↦ (hf.rapid i).tensor (hh.rapid i) B)
    (fun n ↦ ⟨n, _, by positivity, fun i ↦ (hf.rapid i).spn_tensor (hh.rapid i) B n⟩)

theorem tensor_mul {𝕜 : Type} [RCLike 𝕜] {f : I → E → 𝕜} {g : I → G → 𝕜}
    (hf : RapidFam f) (hg : RapidFam g) :
    RapidFam (fun i (x : E × G) ↦ f i x.1 * g i x.2) :=
  hf.tensor hg (ContinuousLinearMap.mul ℝ 𝕜)

end RapidFam
end

section
variable {I : Type}

theorem RapidFam.rapInt [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    {f : I → E → F} (hf : RapidFam f) (hmeas : ∀ x, AEStronglyMeasurable (fun i ↦ f i x) μ) :
    RapInt f μ := by
  refine ⟨.of_forall hf.rapid, hmeas, fun n ↦ ?_⟩
  obtain ⟨C, h⟩ := hf.bounded n
  exact ⟨_, integrable_const C, .of_forall h⟩

variable [SchContract.Limits]

theorem RapidFam.lim [FiniteDimensional ℝ E] [CompleteSpace F]
    {l : Filter I} [l.NeBot] {f : I → E → F} {g : E → F} (hf : RapidFam f)
    (h : ∀ x, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) : RapLim f l g := by
  refine .of_bounded (.of_forall hf.rapid) (fun n ↦ ?_) h
  obtain ⟨C, hC⟩ := hf.bounded n
  exact ⟨C, .of_forall hC⟩

theorem rapidFam_compact [TopologicalSpace I] [CompactSpace I]
    {f : I → E → F} (hf : ∀ i, RapLim f (𝓝 i) (f i)) : RapidFam f := by
  refine ⟨fun i ↦ (hf i).rapid, fun n ↦ ?_⟩
  have h : Continuous (fun i ↦ spn n (f i)) :=
    continuous_iff_continuousAt.2 (fun i ↦ (hf i).tendsto_spn n)
  obtain ⟨C, hC⟩ := (isCompact_range h).bddAbove
  exact ⟨C, fun i ↦ hC (Set.mem_range_self i)⟩

end

theorem rapInt_compact [SchContract.Limits]
    {I : Type} [TopologicalSpace I] [T2Space I] [MeasurableSpace I] [OpensMeasurableSpace I]
    {μ : Measure I} [IsFiniteMeasureOnCompacts μ] {s : Set I}
    (hs : IsCompact s) {f : I → E → F} (hf : ∀ i ∈ s, RapLim f (𝓝[s] i) (f i)) :
    RapInt f (μ.restrict s) := by
  have he := ae_restrict_mem (μ := μ) hs.measurableSet
  refine ⟨he.mono (fun i hi ↦ (hf i hi).rapid), fun x ↦ ?_, fun n ↦ ?_⟩
  · have h : ContinuousOn (fun i ↦ f i x) s := fun i hi ↦ (hf i hi).tendsto_apply x
    exact h.aestronglyMeasurable_of_isCompact hs hs.measurableSet
  · have h : ContinuousOn (fun i ↦ spn n (f i)) s := fun i hi ↦ (hf i hi).tendsto_spn n
    obtain ⟨C, hC⟩ := hs.bddAbove_image h
    have : IsFiniteMeasure (μ.restrict s) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hs.measure_lt_top⟩
    exact ⟨_, integrable_const C, he.mono (fun _ hi ↦ hC (Set.mem_image_of_mem _ hi))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
