module

public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Combinatorics.Fin.SmallCardinal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.Matrix.Normed


open OAI.Analysis.NormEstimates OAI.Combinatorics.Fin

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open scoped FastCol

/-! ## Vectors -/

section
variable [Scale]

/-- Colombeau `d`-vectors (real), with the nonarchimedean norm. -/
abbrev AsymptoticVector (d : ℕ) := Fin d → 𝓡
abbrev AsymptoticVector2 := AsymptoticVector 2
abbrev AsymptoticVector3 := AsymptoticVector 3

variable {d : ℕ}

/-- Standard basis. -/
def asymptoticUnitVec (i : Fin d) : AsymptoticVector d := Pi.single i 1

/-- Euclidean length, valued in `𝓡`. -/
def clen (x : AsymptoticVector d) : 𝓡 := csqrt (dotProduct x x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Gradient: vector of spatial partials, also for vector-valued functions.
Like the operators below it takes a set for differentiation; use `univ` at interior points. -/
def cgrad (S : Set (AsymptoticVector d)) (f : AsymptoticVector d → E)
    (x : AsymptoticVector d) : Fin d → E :=
  fun i => dirDerivWithin S (asymptoticUnitVec i) f x

/-- Divergence. -/
def cdiv (S : Set (AsymptoticVector d))
    (f : AsymptoticVector d → Fin d → E) (x : AsymptoticVector d) : E :=
  ∑ i, dirDerivWithin S (asymptoticUnitVec i) f x i

/-- Curl. -/
def ccurl (S : Set AsymptoticVector3) (f : AsymptoticVector3 → Fin 3 → E)
    (x : AsymptoticVector3) : Fin 3 → E :=
  ![dirDerivWithin S (asymptoticUnitVec 1) f x 2 - dirDerivWithin S (asymptoticUnitVec 2) f x 1,
    dirDerivWithin S (asymptoticUnitVec 2) f x 0 - dirDerivWithin S (asymptoticUnitVec 0) f x 2,
    dirDerivWithin S (asymptoticUnitVec 0) f x 1 - dirDerivWithin S (asymptoticUnitVec 1) f x 0]

/-- Laplacian. -/
def clap (S : Set (AsymptoticVector d)) (f : AsymptoticVector d → E) (x : AsymptoticVector d) : E :=
  ∑ i, dirDerivWithin S (asymptoticUnitVec i) (dirDerivWithin S (asymptoticUnitVec i) f) x

/-! ## Basis expansions -/

theorem norm_asymptoticUnitVec (i : Fin d) : ‖asymptoticUnitVec i‖ = 1 := by
  rw [asymptoticUnitVec, Pi.norm_single, norm_one]

theorem sum_smul_asymptoticUnitVec (v : AsymptoticVector d) : ∑ i, v i • asymptoticUnitVec i = v := by
  simp only [asymptoticUnitVec, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

theorem asymptoticUnitVec_dotProduct (i : Fin d)
    (v : AsymptoticVector d) : asymptoticUnitVec i ⬝ᵥ v = v i :=
  single_one_dotProduct _ _

theorem dotProduct_asymptoticUnitVec (v : AsymptoticVector d)
    (i : Fin d) : v ⬝ᵥ asymptoticUnitVec i = v i :=
  dotProduct_single_one _ _

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

theorem sum_smul_asymptoticUnitVec_right (v : AsymptoticVector d) :
    ∑ i, v i • ((0 : X), asymptoticUnitVec i) = (0, v) := by
  apply Prod.ext
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
  · simp only [Prod.snd_sum, Prod.smul_snd, sum_smul_asymptoticUnitVec]

private theorem dirDerivWithin_expansion (S : Set X)
    (v : AsymptoticVector d) (f : X → E) (x) {w} {e : Fin d → X}
    (h : ∑ i, v i • e i = w) : dirDerivWithin S w f x = ∑ i, v i • dirDerivWithin S (e i) f x := by
  simp only [← h, dirDerivWithin, map_sum, ContinuousLinearMap.map_smul]

theorem dirDerivWithin_eq_sum_asymptoticUnitVec (S : Set (AsymptoticVector d))
    (v) (f : AsymptoticVector d → E) (x) :
    dirDerivWithin S v f x = ∑ i, v i • dirDerivWithin S (asymptoticUnitVec i) f x :=
  dirDerivWithin_expansion S v f x (sum_smul_asymptoticUnitVec v)

theorem norm_dirDerivWithin_le_of_asymptoticUnitVec [NeZero d] [IsUltrametricDist E]
    {f : AsymptoticVector d → E} {S : Set (AsymptoticVector d)} {x : AsymptoticVector d} {A : ℝ}
    (hd : ∀ i, ‖dirDerivWithin S (asymptoticUnitVec i) f x‖ ≤ A)
      (v) : ‖dirDerivWithin S v f x‖ ≤ ‖v‖ * A := by
  rw [dirDerivWithin_eq_sum_asymptoticUnitVec]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty
    (fun i _ => norm_smul_le_of_le (norm_le_pi_norm _ _) (hd i))

theorem dirDerivWithin_eq_sum_asymptoticUnitVec_right (S : Set (X × AsymptoticVector d))
    (v) (f : X × AsymptoticVector d → E) (x) :
    dirDerivWithin S (0, v) f x = ∑ i, v i • dirDerivWithin S (0, asymptoticUnitVec i) f x :=
  dirDerivWithin_expansion S v f x (sum_smul_asymptoticUnitVec_right v)

theorem dotProduct_cgrad (S : Set (AsymptoticVector d))
    (f : AsymptoticVector d → 𝓡) (x v : AsymptoticVector d) :
    v ⬝ᵥ cgrad S f x = dirDerivWithin S v f x :=
  (dirDerivWithin_eq_sum_asymptoticUnitVec S v f x).symm

theorem cgrad_dotProduct (S : Set (AsymptoticVector d))
    (f : AsymptoticVector d → 𝓡) (x v : AsymptoticVector d) :
    cgrad S f x ⬝ᵥ v = dirDerivWithin S v f x :=
  (dotProduct_comm _ _).trans (dotProduct_cgrad S f x v)

theorem ccurl_apply (S : Set AsymptoticVector3) (f : AsymptoticVector3 → Fin 3 → E) (x) (i) :
    ccurl S f x i = dirDerivWithin S (asymptoticUnitVec (i + 1)) f x
      (i + 2) - dirDerivWithin S (asymptoticUnitVec (i + 2)) f x (i + 1) := by
  exact cases_fin_three rfl rfl rfl i

end

/-! ## Matrices

Use `open scoped Matrix Matrix.Norms.Elementwise`. Then matrix norms are max
entrywise, which also agrees with the operator norm for matrices over `𝓡`.
-/

section
instance {m n E : Type} {E₀ : ℕ → Type} [Model E E₀] :
    Model (Matrix m n E) (fun i => Matrix m n (E₀ i)) :=
  inferInstanceAs (Model (m → n → E) (fun i => m → n → E₀ i))

variable [Scale]

abbrev AsymptoticMatrix (d e : ℕ) := Matrix (Fin d) (Fin e) 𝓡
abbrev AsymptoticMatrix3 := AsymptoticMatrix 3 3

variable {d e : ℕ}

/-- Coordinate matrix of the within-derivative (Jacobian). -/
def jacobianWithin {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E] (S : Set (AsymptoticVector d))
    (f : AsymptoticVector d → Fin e → E) (x : AsymptoticVector d) : Matrix (Fin e) (Fin d) E :=
  Matrix.of fun i j => dirDerivWithin S (asymptoticUnitVec j) f x i

end

/-! ## Inverse-square and Hessian kernels -/

section
variable [Scale]

/-- Outward inverse-square kernel: gradient of `-1 / clen` off zero. -/
def colForce (x : AsymptoticVector3) : AsymptoticVector3 :=
  ((clen x) ^ 3)⁻¹ • x

/-- Hessian kernel of `1 / clen` off zero: minus Jacobian of `colForce`. -/
def colHessian (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  (3 / clen x ^ 5) • Matrix.vecMulVec x x - (1 / clen x ^ 3) • (1 : AsymptoticMatrix3)

end

/-! ## Performance caches

Optional. As with `FastCol`, open scoped to reduce elaboration times;
for use only with `Matrix.Norms.Elementwise`.
-/

namespace FastMatrix

open scoped Matrix.Norms.Elementwise

section
variable [Scale] {d e : ℕ}

fast_space 𝓡 (AsymptoticMatrix d e)
cached_instances high (AsymptoticMatrix d e) [] [FiniteDimensional 𝓡]

fast_instances (AsymptoticMatrix d d) [Ring, Mul, One, Inv]

end

section
variable {i j Y : Type} [Fintype i] [Fintype j]
variable [NormedAddCommGroup Y]

cached_group 2100 (Matrix i j Y)

variable [Scale] [NormedSpace 𝓡 Y]
cached_action 2100 𝓡 (Matrix i j Y)

end

end FastMatrix

end AsymptoticField

end

end OAI.Analysis
