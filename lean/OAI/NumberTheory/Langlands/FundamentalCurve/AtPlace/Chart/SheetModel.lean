module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.ArchModel

/-!
# Sheet coordinates in a chart
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open _root_.NumberField _root_.MeasureTheory GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [HasPicard K] [Singles K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} {P : Prolong K ι v}

open TimeGroup ArithmeticGeometry.Langlands.ArchKernel LocalWeil
open scoped ENNReal

namespace Chart

open Langlands

variable (X : Chart P)

def pos : TimeGroup Circle →ₜ* P.D := X.ρ.comp (sheet _)

def neg (z : TimeGroup Circle) : P.D := X.ρ (sheetJ _ z)

@[fun_prop] lemma continuous_neg : Continuous X.neg :=
  (map_continuous _).comp (continuous_sheetJ _)

lemma neg_inj : Injective X.neg := by
  intro x y h
  exact polar.injective (injective_ofComplex _ (mul_right_cancel (X.bij.1 h)))

lemma range_pos (d) : d ∈ range X.pos ↔ P.toGal d = 1 := by
  obtain ⟨x,rfl⟩ := X.bij.2 d
  rw [X.gal,toGalois_eq_one_iff_arch]
  exact ⟨by rintro ⟨z,h⟩; exact ⟨_, X.bij.1 h⟩,
    by rintro ⟨u,rfl⟩; obtain ⟨z,rfl⟩ := polar.surjective u; exact ⟨_,rfl⟩⟩

lemma cases_d (d) : d ∈ range X.pos ∨ d ∈ range X.neg := by
  obtain ⟨x,rfl⟩ := X.bij.2 d
  induction x using arch_cases with
  | pos z =>
    obtain ⟨u,rfl⟩ := polar.surjective z
    exact .inl ⟨_,rfl⟩
  | neg _ z =>
    obtain ⟨u,rfl⟩ := polar.surjective z
    exact .inr ⟨_,rfl⟩


lemma range_neg (rv : absDegree v.Comp = 1) : range X.neg = (range X.pos)ᶜ := by
  ext d
  refine ⟨?_, fun h => (X.cases_d d).resolve_left h⟩
  rintro ⟨z,rfl⟩
  rw [mem_compl_iff,range_pos,neg,X.gal,sheetJ,sheet_apply,map_mul,
    toGalois_ofComplex,toGalois_j,one_mul]
  exact AbsGal.archConj_ne_one rv

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

lemma neg_emb : MeasurableEmbedding X.neg := by
  have hp : IsProperMap X.neg := isProperMap_of_comp_of_t2 X.continuous_neg
      (map_continuous P.time) (by
        have ht : P.time ∘ X.neg = Prod.fst := funext fun z =>
          (X.time _).trans (ntime_sheetJ _ z)
        rw [ht]
        exact isProperMap_fst_of_compactSpace)
  exact (IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨hp.continuous,X.neg_inj,hp.isClosedMap⟩).measurableEmbedding

lemma predicted (rv : absDegree v.Comp = 1) :
    (archLaw v.Comp).map X.ρ =
      (2:ℝ≥0∞)⁻¹ • plus.map X.pos + (2:ℝ≥0∞)⁻¹ • minus.map X.neg := by
  have hm := (map_continuous X.ρ).measurable
  rw [archLaw,ite_eq_left rv,Measure.map_smul _ (by fun_prop),Measure.map_add _ _ hm,
      Measure.map_map hm (map_continuous _).measurable,
      Measure.map_map hm (continuous_sheetJ _).measurable,smul_add]
  rfl

end Chart

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
