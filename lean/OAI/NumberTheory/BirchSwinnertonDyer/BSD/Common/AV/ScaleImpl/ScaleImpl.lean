module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KillDefs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.LatticeImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.LocalBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ArchVolume.ArchVolume

/-!
# Minimal Lie bases and the period
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ScaleImpl

open BSDSpec.Abelian ArchVolume Module NumberField

variable {K : Type} [Field K] {d : ℕ}

section Minimal

variable [NumberField K] [Places K]
  (A : AV K) (b : Basis (Fin d) K A.Lie)

/-- Minimal at every finite place. -/
def Integral : Prop :=
  ∀ v : FPlace K, (A.locAV v).localLie =
    Submodule.span (LocalInt v.Completion) (Set.range (A.lieBasisOver v.Completion b))

variable {A b}

theorem Integral.bc (h : Integral A b)
    (L : Type) [Field L] [NumberField L] [Places L] [Algebra K L]
    (hg : A.GoodRam L) :
    Integral (A.bc (algebraMap K L)) (A.lieBasisOver L b) := by
  intro w
  have range {F E : Type} [Field F] [Field E] [Algebra F E]
      (B : AV F) (c : Basis (Fin d) F B.Lie) :
      Set.range (B.lieBasisOver E c) = B.lieExtend E '' Set.range c := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun _ => GS.lieBasisOver_apply ..)
  erw [range, range (E := L) A b]
  apply A.localLie_span_bc w (hg w)
  rw [h,range]

theorem Integral.reference_neron (h : Integral A b) :
    A.IsNeronBasis (reference A (Lie.ofBasis _ b)) := by
  unfold IsNeronBasis reference coords
  rw [Lie.basis_ofBasis]
  ext x
  rw [mem_integralLieZ]
  rw [Basis.mem_span_iff_repr_mem,Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      ← Basis.mem_span_iff_repr_mem, Volume.ref_mem]
  apply forall_congr'
  intro v
  rw [h,Basis.mem_span_iff_repr_mem]
  refine forall_congr' fun i => ?_
  rw [GS.lieBasisOver_repr]
  exact (show ∀ z : v.Completion,
    ‖z‖ ≤ 1 ↔ z ∈ Set.range ⇑(algebraMap (LocalInt v.Completion) v.Completion) from
    fun z => ⟨fun h => ⟨⟨z,h⟩, rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩) _

theorem Integral.volume (h : Integral A b) (D : Family A (Lie.ofBasis _ b)) :
    (∏ᶠ v : IPlace K, term _ _ D v) =
      Real.sqrt |(discr K : ℝ)| ^ d * A.period := by
  simpa [Basis.det_self] using ArchVolume.product A _ D _ h.reference_neron

end Minimal

theorem minimal_rat (A : AV ℚ) : Integral A A.neronBasis := fun v =>
  (Neron.Impl.basis_spans v A A.neronBasis_spec).symm

def Term (A : AV K) (b : Basis (Fin d) K A.Lie)
    (F : Type) [RCLike F] (a : Algebra K F) (r : ℝ) : Prop :=
  letI := a
  ∃ D : InfData F (Lie.ofBasis A.toGS b), archFactor _ D = r

/-- Keep the same archimedean data: the vector coordinates are unchanged. -/
theorem term_bc (A : AV K) (b : Basis (Fin d) K A.Lie)
    (L : Type) [Field L] [Algebra K L]
    (F : Type) [RCLike F] [Algebra L F] (r : ℝ) :
    Term A b F ((algebraMap L F).comp (algebraMap K L)).toAlgebra r →
      Term (A.bc (algebraMap K L)) (A.lieBasisOver L b) F inferInstance r := by
  let := ((algebraMap L F).comp (algebraMap K L)).toAlgebra
  let B := A.bc (algebraMap K L)
  have e (i) : B.lieExtend F (A.lieBasisOver L b i) = A.lieExtend F (b i) := by
    rw [GS.lieBasisOver_apply]
    exact A.lieMap_lieBaseChange (algebraMap L F) rfl _
  rintro ⟨D, rfl⟩
  refine ⟨⟨D.exp, fun v => ?_,D.n,D.P,D.lattice⟩,rfl⟩
  erw [Lie.lincomb B.toGS (A.lieBasisOver L b)]
  simp_rw [e]
  erw [← Lie.lincomb A.toGS]
  exact D.velocity v

theorem term_rat (A : AV ℚ) (a : Algebra ℚ ℝ) : Term A A.neronBasis ℝ a A.period := by
  rw [Subsingleton.elim a DivisionRing.toRatAlgebra]
  clear a
  obtain ⟨D⟩ := ArchVolume.ex A (Lie.ofBasis _ A.neronBasis) ℝ
  have t := (minimal_rat A).volume (fun _ => D)
  rw [finprod_eq_prod_of_fintype, Fintype.prod_unique] at t
  refine ⟨D, ?_⟩
  simp at t
  exact t

variable (L : Type) [Field L] [NumberField L] [Places L] [IsTotallyReal L]

open InfinitePlace

/-- Change just the archimedean completions. -/
abbrev realPlaces : Places L :=
  { (inferInstance : Places L) with
    infiniteModel := fun _ => { F := ℝ }
    alg
      | .inl v => Places.alg (.inl v)
      | .inr v => (embedding_of_isReal
          (IsTotallyReal.isReal (Places.arch v))).toAlgebra
    dense
      | .inl v => Places.dense (.inl v)
      | .inr v => by
          have dense (f : L →+* ℝ) : DenseRange f :=
            (Rat.denseRange_cast (𝕜 := ℝ)).mono (by
              rintro _ ⟨x,rfl⟩
              exact ⟨x, map_ratCast f x⟩)
          exact dense _
    finite_spec := Places.finite_spec
    infinite_spec := fun _ => norm_embedding_of_isReal _ }

public theorem main (A : AV ℚ) (h : A.GoodRam L) :
    Real.sqrt |(discr L : ℝ)| ^ A.dim * (A.bc (algebraMap ℚ L)).period =
      A.period ^ finrank ℚ L := by
  let B := A.bc (algebraMap ℚ L)
  rw [← B.period_res]
  let := realPlaces L
  rw [B.period_res]
  have hm := (minimal_rat A).bc L h
  have he (v : IPlace L) : letI := v.rclike
      Term B (A.lieBasisOver L A.neronBasis) v.Completion inferInstance A.period := by
    let := v.rclike
    exact term_bc A _ L v.Completion A.period (term_rat A _)
  choose D hD using he
  rw [← hm.volume D, show (term _ _ D) = fun _ => A.period from funext hD]
  let := Fintype.ofFinite (IPlace L)
  rw [finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ,
    Fintype.card_congr IPlace.equivInfinite, card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, IsTotallyReal.finrank]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ScaleImpl
