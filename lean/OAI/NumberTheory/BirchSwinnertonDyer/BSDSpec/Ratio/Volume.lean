module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ArchVolume.ArchVolume
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite

/-!
# Reading the arithmetic constant

Identify our value `v` via the internal constant; here we use
finiteness of Sha. Compare to the total archimedean mass in the
chosen Lie basis.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSDSpec.Ratio

open Abelian NumberField

variable {K : Type} [Field K] [NumberField K]

def rootDisc (K : Type) [Field K] [NumberField K] :=
  Real.sqrt |(NumberField.discr K : ℝ)|

structure Curve.Values (A : Curve K) : Prop where
  pos : 0 < v A.spec
  value (X : Arithmetic A.spec) :
    v A.spec = X.B / X.Z.regulator ∧ 0 < X.Z.regulator
  total : Scaled ℚ (rootDisc K * v A.spec) A.total

end BSDSpec.Ratio

end

namespace BSDSpec.Ratio.Curve

open Abelian NumberField BSD BSD.Common

variable {K : Type} [Field K] [NumberField K] (A : Curve K)

section

variable [Places K]

private lemma regulator (X : Arithmetic A.spec) :
    X.Z.regulator = A.toAV.regulator := by
  rw [← AV.regulator_res ℚ]
  let := X.C.places
  rw [AV.regulator_res]
  exact HeightData.regulator_eq _ _ _ _

private lemma v_eq :
    v A.spec = A.toAV.B / A.toAV.regulator := by
  obtain ⟨Y⟩ := A.toAV.spec_isAV.nonempty_arithmetic
  obtain ⟨X, h⟩ : ∃ X : Arithmetic A.spec, v A.spec = X.B / X.Z.regulator :=
    Classical.epsilon_spec (p := fun t => ∃ X : Arithmetic A.spec, t = X.B / X.Z.regulator)
      ⟨_,Y,rfl⟩
  rw [h, regulator A, Arithmetic.B_eq A.toAV]

public lemma v_scaled : Scaled ℚ (v A.spec) A.toAV.period := by
  let X := A.toAV
  have h (n : ℕ) (hn : 0 < n) : Scaled ℚ (n : ℝ) 1 :=
    .nat _ (Nat.cast_pos.mpr hn).ne'
  rw [v_eq, AV.B]
  have m := (((h (Nat.card X.Sha) Nat.card_pos).mul_left (X.period * X.regulator)).div
    ((h _ X.torsCount_pos).mul (h _ X.dual.torsCount_pos))).mul (h _ X.totTamagawa_pos)
  simpa [X.regulator_pos.ne'] using m.div (.refl X.regulator)

end

omit [NumberField K] in
open InfinitePlace Completion in
/-- Work with real or complex completions; then archimedean terms
are masses up to rational factors by the calibration calculations. -/
private lemma local_exists (w : InfinitePlace K) :
    ∃ M : InfiniteLocal w,
      letI := M.rc
      letI := M.alg
      ∀ D : InfData M.F A.basis, Scaled ℚ (archFactor M.F D) (A.mass w) := by
  unfold mass
  split
  · rename_i hw
    let := (embedding_of_isReal hw).toAlgebra
    have hd : DenseRange (algebraMap K ℝ) := by
      refine ((bijective_extensionEmbeddingOfIsReal hw).2.denseRange.comp (denseRange_coe w)
        (isometry_extensionEmbeddingOfIsReal hw).continuous).mono ?_
      rintro _ ⟨z,rfl⟩
      exact ⟨_,(extensionEmbeddingOfIsReal_coe hw z).symm⟩
    exact ⟨⟨ℝ, hd, norm_embedding_of_isReal hw⟩, A.factor_real⟩
  · rename_i hw
    have hc : w.IsComplex := not_isReal_iff_isComplex.mp hw
    let := w.embedding.toAlgebra
    have hd : DenseRange (algebraMap K ℂ) := by
      refine ((bijective_extensionEmbedding_of_isComplex hc).2.denseRange.comp (denseRange_coe w)
        (isometry_extensionEmbedding w).continuous).mono ?_
      rintro _ ⟨z,rfl⟩
      exact ⟨_,(extensionEmbedding_coe w z).symm⟩
    exact ⟨⟨ℂ, hd, norm_embedding_eq w⟩, A.factor_complex⟩

open ArchVolume in
public theorem reportValues : A.Values := by
  choose M hM using local_exists A
  let C : Completions K := ⟨(Completions.nonempty K).some.finite,M⟩
  let := C.places
  refine ⟨?_,fun X => ?_,(A.v_scaled.mul_left _).trans ?_⟩
  · rw [v_eq]
    exact div_pos A.toAV.B_pos A.toAV.regulator_pos
  · rw [v_eq, Arithmetic.B_eq A.toAV, regulator A]
    exact ⟨rfl,A.toAV.regulator_pos⟩
  let D : Family A.toAV A.basis := fun w =>
    letI := w.rclike
    (A.inf_exists _).some
  have h : Scaled ℚ (∏ᶠ w, term A.toAV A.basis D w) A.total := by
    change Scaled ℚ (∏ᶠ w : InfinitePlace K, term _ _ D w) (∏ w, A.mass w)
    rw [finprod_eq_prod_of_fintype]
    exact .prod _ fun w _ => hM w (D w)
  obtain ⟨y,hy⟩ := basis_exists A.toAV A.basis
  rw [product _ _ D y hy,pow_one] at h
  refine Scaled.trans ?_ h
  let b := reference A.toAV A.basis
  have det : Scaled ℚ |(b.det y : ℝ)| 1 := by
    exact (Scaled.abs_self _).trans (by simpa using Scaled.map (K := ℝ) _ (b.isUnit_det y).ne_zero)
  simpa only [mul_one,rootDisc] using (det.symm.mul_left (rootDisc K)).mul_right A.toAV.period

end BSDSpec.Ratio.Curve

end OAI.NumberTheory.BirchSwinnertonDyer
