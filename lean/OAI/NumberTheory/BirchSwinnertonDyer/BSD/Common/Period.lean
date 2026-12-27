module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Infinity


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Module

namespace Neron

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Determinant description of the covolume ratio for a pair of lattices. -/
def IsVolumeRatio (L L₀ : Submodule ℤ E) (r : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b b₀ : Basis ι ℝ E),
    Submodule.span ℤ (Set.range b) = L →
    Submodule.span ℤ (Set.range b₀) = L₀ →
    r = |b₀.det b|

/-- Covolume ratio `covol L / covol L₀` (for full lattices). -/
def volumeRatio (L L₀ : Submodule ℤ E) : ℝ :=
  Classical.epsilon (IsVolumeRatio L L₀)

lemma span_basis_map {ι : Type} (b : Basis ι ℝ E) (e : E ≃ₗ[ℝ] F) :
    Submodule.span ℤ (Set.range (b.map e)) =
    (Submodule.span ℤ (Set.range b)).map (e.restrictScalars ℤ).toLinearMap := by
  rw [Submodule.map_span, ←Set.range_comp]
  exact congrArg (fun g : ι → F => Submodule.span ℤ (Set.range g))
    (funext (b.map_apply e))

variable {L L₀ : Submodule ℤ E} {M M₀ : Submodule ℤ F}

lemma IsVolumeRatio.of_equiv {r : ℝ} (h : IsVolumeRatio M M₀ r) (e : E ≃ₗ[ℝ] F)
    (h₁ : L.map (e.restrictScalars ℤ).toLinearMap = M)
    (h₀ : L₀.map (e.restrictScalars ℤ).toLinearMap = M₀) : IsVolumeRatio L L₀ r := by
  intro ι _ _ b b₀ hb hb₀
  rw [h (b.map e) (b₀.map e) (by rw [span_basis_map, hb, h₁])
     (by rw [span_basis_map, hb₀, h₀]), Basis.det_map,
     show e.symm ∘ b.map e = b from funext (fun i => by simp)]

lemma isVolumeRatio_equiv {r : ℝ} (e : E ≃ₗ[ℝ] F)
    (h₁ : L.map (e.restrictScalars ℤ).toLinearMap = M)
    (h₀ : L₀.map (e.restrictScalars ℤ).toLinearMap = M₀) :
    IsVolumeRatio L L₀ r ↔ IsVolumeRatio M M₀ r :=
  ⟨fun h => h.of_equiv e.symm ((Submodule.map_symm_eq_iff _).mpr h₁)
     ((Submodule.map_symm_eq_iff _).mpr h₀),
   fun h => h.of_equiv e h₁ h₀⟩

lemma volumeRatio_equiv (e : E ≃ₗ[ℝ] F)
    (h₁ : L.map (e.restrictScalars ℤ).toLinearMap = M)
    (h₀ : L₀.map (e.restrictScalars ℤ).toLinearMap = M₀) :
    volumeRatio L L₀ = volumeRatio M M₀ :=
  congrArg Classical.epsilon (funext fun _ => propext (isVolumeRatio_equiv e h₁ h₀))

end Neron

namespace AV

variable {K : Type} [Field K] [NumberField K] [Places K] (A : AV K)

/-- Integral Lie lattice, diagonally embedded. -/
def neronLattice : Submodule ℤ A.archLie :=
  A.integralLieZ.map (A.archDiagonal.restrictScalars ℤ)

/-- The period, the intrinsic `Ω_K(A)` of P8. -/
def period : ℝ :=
  A.archComponents * Neron.volumeRatio A.archLattice A.neronLattice

/-- A criterion for invariance of the intrinsic period, e.g. under restriction of scalars. -/
lemma period_equiv {L : Type} [Field L] [NumberField L] [Places L] (B : AV L)
    (e : A.archLie ≃ₗ[ℝ] B.archLie) (f : A.toGS.Lie ≃ₗ[ℚ] B.toGS.Lie)
    (h : ∀ x, e (A.archDiagonal x) = B.archDiagonal (f x))
    (hf : A.integralLieZ.map (f.restrictScalars ℤ).toLinearMap = B.integralLieZ)
    (he : A.archLattice.map (e.restrictScalars ℤ).toLinearMap = B.archLattice)
    (hc : A.archComponents = B.archComponents) :
    A.period = B.period := by
  have hn : A.neronLattice.map (e.restrictScalars ℤ).toLinearMap = B.neronLattice := by
    unfold neronLattice
    rw [←hf, ←Submodule.map_comp, ←Submodule.map_comp]
    exact congrArg (fun g => A.integralLieZ.map g) (LinearMap.ext h)
  unfold period
  rw [hc, Neron.volumeRatio_equiv e he hn]

lemma period_rat (B : AV ℚ) : B.period = B.realComponents *
    Neron.volumeRatio B.realLattice (B.integralLieZ.map ((B.lieExtend ℝ).restrictScalars ℤ)) := by
  rw [period, B.toGS.archComponents_rat]
  congr 1
  refine Neron.volumeRatio_equiv _ B.toGS.map_ratArchLie_archLattice ?_
  rw [neronLattice, ←Submodule.map_comp]
  rfl

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
