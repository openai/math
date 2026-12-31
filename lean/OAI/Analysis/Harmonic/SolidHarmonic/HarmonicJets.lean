module

public import OAI.Analysis.VectorCalculus.Linear
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Harmonic jets

We work in coordinates normalized to the unit radius (rescale the
argument for radii such as `R_c`). A scalar solid harmonic of degree
`k` is stored by its symmetric trace-free tensor, with operator norm.
Velocity jets through regular degree `d` are stored by a list of
`d+1` such tensors, for scalar degrees `1,...,d+1`, with maximum
norm. This is equivalent for each fixed `d` to using componentwise
maxima in a basis.

Both interior (regular) and exterior (decaying) expansions use the
same coefficient spaces. Exterior degree zero is the dipole velocity.

This file defines the representation, evaluation, Taylor extraction,
weighted readers, transfer operators and solenoidal fill (for the exterior
series). In the evaluation API the suffix `L` indicates versions bundled
as continuous linear maps in the coefficient argument.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace SolidHarmonic

open scoped FastVector FastNormed

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Harmonic in a neighborhood. -/
structure IsHarmonicAt (f : R3 → E) (x : R3) : Prop where
  cd2 : ContDiffAt ℝ 2 f x
  coordLaplacian_eq : ∀ᶠ y in 𝓝 x, coordLaplacian f y = 0

def IsHarmonicOn (f : R3 → E) (s : Set R3) : Prop :=
  ∀ x ∈ s, IsHarmonicAt f x

/-- Potential velocity (div- and curl-free) in a neighborhood. -/
structure IsPotentialAt (v : R3 → R3) (x : R3) : Prop where
  cd2 : ContDiffAt ℝ 2 v x
  coordDivergence_eq : ∀ᶠ y in 𝓝 x, coordDivergence v y = 0
  curl_eq : ∀ᶠ y in 𝓝 x, curl v y = 0

/-- Potential velocity locally about each point; no global primitive required. -/
def IsPotentialOn (v : R3 → R3) (s : Set R3) : Prop :=
  ∀ x ∈ s, IsPotentialAt v x

/-! ## Symmetric trace-free (STF) tensors -/

theorem finiteDimensional_tensor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] (k : ℕ) :
    FiniteDimensional ℝ (X [×k]→L[ℝ] E) := by
  induction k with
  | zero => exact (continuousMultilinearCurryFin0 ℝ X E).symm.toLinearEquiv.finiteDimensional
  | succ k ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ _ E).symm.toLinearEquiv.finiteDimensional

end

attribute [local instance] finiteDimensional_tensor

/-- Trace-free on the last pair of slots. -/
def Traceless : ∀ {k : ℕ}, (R3 [×k]→L[ℝ] ℝ) → Prop
  | k + 2, m => ∀ v : Fin k → R3,
      ∑ i, m (Fin.snoc (Fin.snoc v (unitVec i)) (unitVec i)) = 0
  | _, _ => True

-- Explicit `noncomputable`: avoid a compiler panic.
noncomputable def solidSub (k : ℕ) : Submodule ℝ (R3 [×k]→L[ℝ] ℝ) where
  carrier := {m | (∀ v (σ : Equiv.Perm (Fin k)), m (v ∘ σ) = m v) ∧ Traceless m}
  zero_mem' := by
    refine ⟨fun _ _ => rfl, ?_⟩
    match k with
    | 0 | 1 => trivial
    | k + 2 => simp [Traceless]
  add_mem' := by
    rintro m n ⟨ms, mt⟩ ⟨ns, nt⟩
    refine ⟨by simp [ms, ns], ?_⟩
    match k with
    | 0 | 1 => trivial
    | k + 2 =>
      intro v
      simp [Finset.sum_add_distrib, mt v, nt v]
  smul_mem' := by
    rintro c m ⟨ms, mt⟩
    refine ⟨by simp [ms], ?_⟩
    match k with
    | 0 | 1 => trivial
    | k + 2 =>
      intro v
      simp [← Finset.mul_sum, mt v]

/-- The space of solid harmonics of degree `k`. -/
def Solid (k : ℕ) := ↥(solidSub k)

namespace Solid

variable {k : ℕ}

instance : NormedAddCommGroup (Solid k) :=
  inferInstanceAs (NormedAddCommGroup (solidSub k))

instance : NormedSpace ℝ (Solid k) :=
  inferInstanceAs (NormedSpace ℝ (solidSub k))

instance : FiniteDimensional ℝ (Solid k) :=
  inferInstanceAs (FiniteDimensional ℝ (solidSub k))

def tensorL : Solid k →L[ℝ] (R3 [×k]→L[ℝ] ℝ) :=
  (solidSub k).subtypeL

def tensor (m : Solid k) := tensorL m

theorem tensor_mem (m : Solid k) : m.tensor ∈ solidSub k := Subtype.property m

@[simp] theorem norm_tensor (m : Solid k) : ‖m.tensor‖ = ‖m‖ := rfl

@[ext] theorem ext {m n : Solid k} (h : m.tensor = n.tensor) : m = n := Subtype.ext h

def applyL (v : Fin k → R3) : Solid k →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ _ _ v).comp tensorL

def evalL (x : R3) : Solid k →L[ℝ] ℝ :=
  applyL fun _ => x

def gradL (x : R3) : Solid (k + 1) →L[ℝ] R3 :=
  ((k : ℝ) + 1) • (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (.pi fun i => applyL (Fin.snoc (fun _ => x) (unitVec i)))

def outerL (x : R3) : Solid k →L[ℝ] ℝ :=
  ‖x‖⁻¹ ^ (2 * k + 1) • evalL x

def outerGradL (x : R3) : Solid (k + 1) →L[ℝ] R3 :=
  ‖x‖⁻¹ ^ (2 * k + 3) • gradL x - ((2 * (k : ℝ) + 3) * ‖x‖⁻¹ ^ 2) • (outerL x).smulRight x

/-- Evaluate on the diagonal, as a homogeneous polynomial. -/
def eval (m : Solid k) (x : R3) : ℝ := evalL x m

def grad (m : Solid (k + 1)) (x : R3) : R3 := gradL x m

/-- Kelvin transform of `eval` (zero at the origin by convention). -/
def outer (m : Solid k) (x : R3) : ℝ := outerL x m

/-- Gradient of `outer` off zero. -/
def outerGrad (m : Solid (k + 1)) (x : R3) : R3 := outerGradL x m

end Solid

/-! ## Velocity expansions -/

/-- Coefficients for regular or exterior velocity expansions. The component
of velocity degree `i` (`0 ≤ i ≤ d`) encodes a scalar potential of degree
`i + 1`. Take the gradient (regular velocity, homogeneity `i`), or
Kelvin-transform before taking gradient (exterior velocity, homogeneity
`-i-3`). -/
abbrev VJet (d : ℕ) := (i : Fin (d + 1)) → Solid (i.1 + 1)

-- Scoped cache for this space; see `FastNormed`.
namespace FastRealJet

variable {d : ℕ}

cached_group high (VJet d)
cached_action high ℝ (VJet d)
cached_instances high (VJet d) []
  [CompleteSpace, FiniteDimensional ℝ, IsScalarTower ℝ ℝ, SMulCommClass ℝ ℝ]

end FastRealJet

open scoped FastRealJet

namespace VJet

variable {d : ℕ}

def evalL (x : R3) : VJet d →L[ℝ] R3 :=
  ∑ i : Fin (d + 1), (Solid.gradL x).comp (.proj i)

/-- Regular velocity. -/
def eval (j : VJet d) (x : R3) : R3 := evalL x j

def outerL (x : R3) : VJet d →L[ℝ] R3 :=
  ∑ i : Fin (d + 1), (Solid.outerGradL x).comp (.proj i)

/-- Exterior velocity (zero at the origin by convention). -/
def outer (j : VJet d) (x : R3) : R3 := outerL x j

def potentialL (x : R3) : VJet d →L[ℝ] ℝ :=
  ∑ i : Fin (d + 1), (Solid.evalL x).comp (.proj i)

/-- Primitive of `eval`, zero at zero. -/
def potential (j : VJet d) (x : R3) : ℝ := potentialL x j

def outerPotentialL (x : R3) : VJet d →L[ℝ] ℝ :=
  ∑ i : Fin (d + 1), (Solid.outerL x).comp (.proj i)

/-- Primitive of `outer` off zero, vanishing at infinity. -/
def outerPotential (j : VJet d) (x : R3) : ℝ := outerPotentialL x j

/-- Truncate or pad with zeros. -/
def cut (e : ℕ) : VJet d →L[ℝ] VJet e :=
  .pi fun i => if h : i.1 < d + 1 then .proj (⟨i.1, h⟩ : Fin (d + 1)) else 0

/-- Change regular radius: precompose with `x ↦ r • x`. -/
def scale (r : ℝ) : VJet d →L[ℝ] VJet d :=
  .pi fun i => (r ^ i.1) • ContinuousLinearMap.proj i

/-- Change exterior radius: precompose with `x ↦ r • x` (`r > 0`). -/
def scaleOut (r : ℝ) : VJet d →L[ℝ] VJet d :=
  .pi fun i => (r⁻¹ ^ (i.1 + 3)) • ContinuousLinearMap.proj i

end VJet

/-! ## Extracting from derivatives -/

namespace Solid

local notation "T" n:max => R3 [×n]→L[ℝ] ℝ

/-- Lower the vector index, as a new (last) covariant slot. -/
def lower {k : ℕ} : (R3 [×k]→L[ℝ] R3) →L[ℝ] T (k + 1) :=
  let uncurry := (continuousMultilinearCurryRightEquiv ℝ (fun _ : Fin (k + 1) => R3) ℝ).symm
  uncurry.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ _ _ _ (innerSL ℝ))

def metricTensor : T 2 := lower
  ((continuousMultilinearCurryFin1 ℝ R3 R3).symm (.id ℝ R3))

def symmTwo : (T 2) →L[ℝ] T 2 :=
  let flip := (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ R3 ℝ
    (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let trace : (T 2) →L[ℝ] ℝ := ∑ i, ContinuousMultilinearMap.apply ℝ _ _ (fun _ => unitVec i)
  (2 : ℝ)⁻¹ • (.id ℝ _ + flip) - (3 : ℝ)⁻¹ • trace.smulRight metricTensor

def preproject : (k : ℕ) → ((T k) →L[ℝ] T k)
  | 2 => symmTwo
  | _ => .id ℝ _

theorem exists_retraction (k : ℕ) :
    ∃ L : (T k) →L[ℝ] Solid k, ∀ m : Solid k, L m.tensor = m := by
  obtain ⟨L, hL⟩ := (tensorL (k := k)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ h => ext h))
  exact ⟨L.toContinuousLinearMap, fun m => LinearMap.congr_fun hL m⟩

/-- An arbitrary linear projection onto STF tensors, except that in
order two we take the usual STF projection. -/
def project {k : ℕ} : (T k) →L[ℝ] Solid k :=
  (exists_retraction k).choose.comp (preproject k)

/-- Scalar jet extraction, acting on the raw derivative of order `k`. -/
def fromScalar (k : ℕ) : (T k) →L[ℝ] Solid k :=
  (k.factorial : ℝ)⁻¹ • project

/-- Velocity jet extraction, acting on the raw derivative of order `k`. -/
def fromVelocity (k : ℕ) : (R3 [×k]→L[ℝ] R3) →L[ℝ] Solid (k + 1) :=
  (fromScalar (k + 1)).comp lower

end Solid

/-- Positive-degree Taylor coefficients of a harmonic scalar through degree `d + 1`. -/
def VJet.ofScalar (d : ℕ) (f : R3 → ℝ) (p : R3) : VJet d :=
  fun i => Solid.fromScalar (i.1 + 1) (iteratedFDeriv ℝ (i.1 + 1) f p)

/-- Taylor coefficients of a potential velocity at `p`, through velocity
degree `d`. On general velocities applies a linear projection to potential
jets; in velocity degree one this takes symmetric tracefree part. -/
def VJet.taylor (d : ℕ) (v : R3 → R3) (p : R3) : VJet d :=
  fun i => Solid.fromVelocity i (iteratedFDeriv ℝ i v p)

/-- Translate regular coefficients (precompose with `x ↦ p + x`). -/
def VJet.translate {d : ℕ} (p : R3) : VJet d →L[ℝ] VJet d :=
  .pi fun i => (Solid.fromVelocity i).comp
    (iteratedFDeriv ℝ i (VJet.evalL (d := d)) p).flipLinear

/-- Constant velocity field as regular jet. -/
def VJet.constant (d : ℕ) : R3 →L[ℝ] VJet d :=
  (ContinuousLinearMap.single ℝ _ (0 : Fin (d + 1))).comp <| (Solid.fromVelocity 0).comp
    (continuousMultilinearCurryFin0 ℝ R3 R3).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-! ## Velocity readings

Weighted least-squares readers of Paper III, §"Two experiments in the
same chamber". We use unit radius; readings at other centers and radii
are via precomposition. The Gram operators are formed degree by degree
using orthogonality.
-/

open _root_.MeasureTheory

namespace VJet

def ballWeight (x : R3) : ℝ :=
  Real.smoothTransition (1 - 2 * ‖x‖ ^ 2)

def shellWeight (x : R3) : ℝ :=
  Real.smoothTransition (1 - (‖x‖ ^ 2 - 5 / 2) ^ 2)

def shell : Set R3 := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}

namespace Gram

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (w : R3 → ℝ) (b : R3 → E →L[ℝ] R3)

def probe (x : R3) : R3 →L[ℝ] E →L[ℝ] ℝ :=
  w x • ((innerSL ℝ).comp (b x)).flip

def op : E →L[ℝ] E →L[ℝ] ℝ :=
  ∫ x, (probe w b x).comp (b x)

def kernel (x : R3) : R3 →L[ℝ] E :=
  (op w b).inverse.comp (probe w b x)

end Gram

def fitKernel (d : ℕ) (x : R3) : R3 →L[ℝ] VJet d :=
  .pi fun _ => Gram.kernel ballWeight Solid.gradL x

def outKernel (d : ℕ) (x : R3) : R3 →L[ℝ] VJet d :=
  .pi fun _ => Gram.kernel shellWeight Solid.outerGradL x

/-- Weighted least squares through regular velocity degree `d`. -/
def fit (d : ℕ) (v : R3 → R3) : VJet d :=
  ∫ x, fitKernel d x (v x)

/-- The ball reading. If `center` then use point velocity and
symmetric trace-free derivative for the first two degrees; all other
degrees via the fit. -/
def read (d : ℕ) (center : Bool) (v : R3 → R3) : VJet d :=
  if center then
    fun i => if i.1 ≤ 1 then taylor d v 0 i else fit d v i
  else fit d v

/-- The shell reading, starting with the exterior dipole. -/
def readOut (d : ℕ) (v : R3 → R3) : VJet d :=
  ∫ x, outKernel d x (v x)

variable {d : ℕ}

/-- Interior coefficients normalized at radius `R` and read there. -/
def inAt (d : ℕ) (R : ℝ) (v : R3 → R3) : VJet d :=
  fit d (fun x => v (R • x))

/-- Exterior coefficients normalized at radius `R` and read there. -/
def outAt (d : ℕ) (R : ℝ) (v : R3 → R3) : VJet d :=
  readOut d (fun x => v (R • x))

/-- Read at `readRadius`, express coefficients at `normRadius`. -/
def readInAt (d : ℕ) (readRadius normRadius : ℝ) (v : R3 → R3) : VJet d :=
  scale (normRadius / readRadius) (inAt d readRadius v)

/-- Read at `readRadius`, express coefficients at `normRadius`. -/
def readOutAt (d : ℕ) (readRadius normRadius : ℝ) (v : R3 → R3) : VJet d :=
  scaleOut (normRadius / readRadius) (outAt d readRadius v)

/-! ## Recentering and transfer -/

/-- Re-expand an exterior jet after precomposing by `x ↦ p+x`.
Read in a shell of safe radius and normalize back to unit radius. -/
def translateOut (p : R3) : VJet d →L[ℝ] VJet d :=
  let r := 1 + ‖p‖
  (scaleOut r⁻¹).comp (∫ x, (outKernel d x).comp (outerL (p + r • x)))

/-- T-transfer: to child. `p` is the child position as fraction of
the normalizing radius. -/
def down (n : ℝ) (p : R3) : VJet d →L[ℝ] VJet d :=
  n⁻¹ • (scale n⁻¹).comp (translate p)

/-- S-transfer: to parent. `p` is the child position as fraction of
the normalizing radius. -/
def up (n : ℝ) (p : R3) : VJet d →L[ℝ] VJet d :=
  n • (translateOut (-p)).comp (scaleOut n)

/-! ## Filling the exterior field

For a solenoidal extension across a ball, cut off a vector
potential and take its curl (Paper III, extension proposition).
In exterior degree `i`, a vector potential is `x × v(x)/(i+1)`.
-/

def divideDegree : VJet d →L[ℝ] VJet d :=
  .pi fun i => ((i.1 : ℝ) + 1)⁻¹ • ContinuousLinearMap.proj i

def vectorPotentialL (x : R3) : VJet d →L[ℝ] R3 :=
  (crossCLM ℝ x).comp ((outerL x).comp divideDegree)

def fillCut (x : R3) : ℝ :=
  Real.smoothTransition (3 * ‖x‖ ^ 2 - 1)

def fillUnitL (x : R3) : VJet d →L[ℝ] R3 :=
  fillCut x • outerL x + (crossCLM ℝ (grad fillCut x)).comp (vectorPotentialL x)

def fillL (r : ℝ) (x : R3) : VJet d →L[ℝ] R3 :=
  (fillUnitL (r⁻¹ • x)).comp (scaleOut r)

/-- Extend through the ball of radius `r`, agreeing with the exterior field
for `‖x‖ ≥ r` and vanishing for `‖x‖ ≤ r/2` (when `0 < r`). -/
def fill (j : VJet d) (r : ℝ) (x : R3) : R3 :=
  fillL r x j

end VJet

end SolidHarmonic

end

end OAI.Analysis.Harmonic
