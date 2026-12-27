module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchLattice
public import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Period as a Haar volume ratio
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Module MeasureTheory

namespace Neron

section Volume

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L L₀ : Submodule ℤ E)
    [DiscreteTopology L] [DiscreteTopology L₀] [IsZLattice ℝ L] [IsZLattice ℝ L₀]

open ZLattice ZSpan

section Measure

variable [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]

lemma covolume_eq {ι : Type} [Finite ι] (b : Basis ι ℝ E)
    (hb : Submodule.span ℤ (Set.range b) = L) :
    covolume L μ = μ.real (fundamentalDomain b) := by
  subst L
  exact covolume_eq_measure_fundamentalDomain _ μ (ZSpan.isAddFundamentalDomain b μ)

lemma haar_ratio : IsVolumeRatio L L₀ (covolume L μ / covolume L₀ μ) := by
  intro ι _ _ b b₀ hb hb₀
  apply (div_eq_iff (covolume_ne_zero L₀ μ)).mpr
  rw [covolume_eq L μ b hb, covolume_eq L₀ μ b₀ hb₀]
  exact measureReal_fundamentalDomain b μ b₀

end Measure

lemma ratio_unique {x y : ℝ} (hx : IsVolumeRatio L L₀ x) (hy : IsVolumeRatio L L₀ y) :
    x = y := by
  let b := finBasisOfFinrankEq ℤ L (ZLattice.rank ℝ L)
  let b₀ := finBasisOfFinrankEq ℤ L₀ (ZLattice.rank ℝ L₀)
  have h := Basis.ofZLatticeBasis_span ℝ L b
  have h₀ := Basis.ofZLatticeBasis_span ℝ L₀ b₀
  exact (hx _ _ h h₀).trans (hy _ _ h h₀).symm

lemma volumeRatio_spec : IsVolumeRatio L L₀ (volumeRatio L L₀) := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  apply Classical.epsilon_spec
  refine ⟨covolume L Measure.addHaar / covolume L₀ Measure.addHaar, ?_⟩
  exact haar_ratio L L₀ Measure.addHaar

lemma volumeRatio_eq [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] :
    volumeRatio L L₀ = covolume L μ / covolume L₀ μ :=
  ratio_unique L L₀ (volumeRatio_spec L L₀) (haar_ratio L L₀ μ)

lemma volumeRatio_pos : 0 < volumeRatio L L₀ := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [volumeRatio_eq L L₀ Measure.addHaar]
  exact div_pos (covolume_pos _ _) (covolume_pos _ _)

omit [DiscreteTopology L₀] [IsZLattice ℝ L₀] in
lemma volumeRatio_det {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ L) (b₀ : Basis ι ℝ E)
    (hb₀ : Submodule.span ℤ (Set.range b₀) = L₀) :
    volumeRatio L L₀ = |b₀.det (fun i => (b i).val)| := by
  subst L₀
  rw [volumeRatio_spec L _ _ b₀ (Basis.ofZLatticeBasis_span ℝ L b) rfl,
    show ⇑(Basis.ofZLatticeBasis ℝ L b) = fun i => (b i).val from
      funext (Basis.ofZLatticeBasis_apply ℝ L b)]

end Volume

end Neron

open scoped Analytic

namespace AV

variable {K : Type} [Field K] [NumberField K] [Places K] (A : AV K)

lemma exists_basis_neronLattice :
    ∃ b : Basis (Fin (finrank ℚ A.toGS.Lie)) ℝ A.archLie,
      Submodule.span ℤ (Set.range b) = A.neronLattice := by
  obtain ⟨b,hb⟩ := A.exists_neronBasis
  let h := A.toGS.isBaseChange_archDiagonal
  refine ⟨h.basis b, ?_⟩
  have e : ⇑(h.basis b) = (A.archDiagonal.restrictScalars ℤ) ∘ b :=
    funext (h.basis_apply b)
  unfold IsNeronBasis at hb
  rw [e,Set.range_comp,← Submodule.map_span,hb]
  rfl

instance : DiscreteTopology A.neronLattice := by
  let := Fintype.ofFinite (IPlace K)
  obtain ⟨b,hb⟩ := A.exists_basis_neronLattice
  rw [← hb]
  infer_instance

variable [Fintype (IPlace K)]

instance : IsZLattice ℝ A.neronLattice := by
  obtain ⟨b,hb⟩ := A.exists_basis_neronLattice
  constructor
  rw [← hb]
  exact IsZLattice.span_top

/-- The Haar volume formula. -/
theorem period_eq_covolume [MeasurableSpace A.archLie] [BorelSpace A.archLie]
    (μ : Measure A.archLie) [Measure.IsAddHaarMeasure μ] :
    A.period = A.archComponents *
      (ZLattice.covolume A.archLattice μ / ZLattice.covolume A.neronLattice μ) := by
  rw [period,Neron.volumeRatio_eq _ _ μ]

end AV

namespace Neron.Impl

section
variable {K : Type} [Field K] [NumberField K] [Places K] (A : AV K)

theorem period_pos : 0 < A.period := by
  let := Fintype.ofFinite (IPlace K)
  exact mul_pos (Nat.cast_pos.mpr A.toGS.archComponents_pos) (volumeRatio_pos ..)

theorem period_eq_det_arch {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ A.archLattice) (b₀ : Basis ι ℝ A.archLie)
    (hb₀ : Submodule.span ℤ (Set.range b₀) = A.neronLattice) :
    A.period = A.archComponents * |b₀.det (fun i => (b i).val)| := by
  let := Fintype.ofFinite (IPlace K)
  rw [AV.period, volumeRatio_det _ _ b b₀ hb₀]

end

variable (A : AV ℚ)

theorem period_eq_det' {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ A.realLattice) (b₀ : Basis ι ℚ A.Lie) (hb₀ : A.IsNeronBasis b₀) :
    A.period = A.realComponents * |(A.lieBasisOver ℝ b₀).det (fun i => (b i).val)| := by
  rw [AV.period_rat, volumeRatio_det _ _ b (A.lieBasisOver ℝ b₀)]
  have e : ⇑(A.lieBasisOver ℝ b₀) = (A.lieExtend ℝ).restrictScalars ℤ ∘ b₀ :=
    funext (A.toGS.lieBasisOver_apply b₀)
  unfold AV.IsNeronBasis at hb₀
  rw [e,Set.range_comp,← Submodule.map_span,← hb₀]

end Neron.Impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
