module

public import OAI.NumberTheory.Transcendence.MatrixApprox.Factor
import OAI.NumberTheory.Transcendence.Shared.Compound

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Kernel columns

`proj`, `mul_proj` and `map_proj` extracted from
OAI.NumberTheory.Transcendence.Exponential.Uniform.Main (rather than depending on that theorem file).
Also adapting a fragment from
OAI.NumberTheory.Transcendence.PeriodSystems.Aureate.Strict.
-/

open Matrix OAI.NumberTheory.Transcendence.MatrixApprox

namespace Kernel
variable {v w : Type} [Fintype v] [Fintype w] [DecidableEq v] [DecidableEq w]
variable {R : Type} [CommRing R]

def proj (d : Matrix w v R) (s : Matrix v w R) : Matrix v v R :=
  (d*s).det • (1 : Matrix v v R) - s * (d*s).adjugate * d

lemma mul_proj (d : Matrix w v R) (s : Matrix v w R) :
    d * proj d s = 0 := by
  rw [proj, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_adjugate,
    Matrix.smul_mul, Matrix.one_mul, sub_self]

lemma map_proj {S : Type} [CommRing S] (φ : R →+* S) (d : Matrix w v R) (s : Matrix v w R) :
    (proj d s).map φ = proj (d.map φ) (s.map φ) := by
  have ha : (d*s).adjugate.map φ = ((d*s).map φ).adjugate := φ.map_adjugate _
  have hd : φ (d*s).det = ((d*s).map φ).det := φ.map_det _
  rw [proj, proj, Matrix.map_sub φ (map_sub φ), Matrix.map_smulₛₗ φ φ _ (by simp),
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_mul, Matrix.map_mul, ha,
    hd, Matrix.map_mul]

/-- Column rule indexed by a selection and a coordinate. -/
def signal (A : Matrix w v R) (f : w → v) (i : v) : v → R :=
  (proj A (basisMap R f)).col i

lemma signal_rel (A : Matrix w v R) (f : w → v) (i : v) :
    A *ᵥ signal A f i = 0 := by
  funext j
  exact congrFun (congrFun (mul_proj A (basisMap R f)) j) i

lemma map_signal {S : Type} [CommRing S] (φ : R →+* S) (A : Matrix w v R) (f : w → v) (i j : v) :
    φ (signal A f i j) = signal (A.map φ) f i j := by
  change ((proj A (basisMap R f)).map φ) j i = _
  rw [map_proj, basisMap_map]
  rfl

lemma signal_span {K : Type} [Field K] (A : Matrix w v K)
    (h : Function.Surjective A.mulVec) {x : v → K} (hx : A *ᵥ x = 0) :
    ∃ f : w → v, ∃ c : v → K, x = ∑ i, c i • signal A f i := by
  obtain ⟨B,e⟩ := mulVec_surjective_iff_exists_right_inverse.mp h
  obtain ⟨f,nz⟩ : ∃ f : w → v, (A.submatrix id f).det ≠ 0 := by
    by_contra! z
    simpa [z,e] using det_mul_expand_cols A B
  rw [← mul_basisMap] at nz
  let c := (A * basisMap K f).det⁻¹ • x
  refine ⟨f,c, ?_⟩
  calc
    x = proj A (basisMap K f) *ᵥ c := by
      unfold c
      rw [mulVec_smul, proj, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hx,
        mulVec_zero, sub_zero, inv_smul_smul₀ nz]
    _ = _ := by
      funext j; simp [signal, mulVec, dotProduct, mul_comm]
