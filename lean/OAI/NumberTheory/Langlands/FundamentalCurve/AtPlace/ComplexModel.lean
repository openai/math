module

public import OAI.NumberTheory.Langlands.Picard
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.ArchModel
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.ArchInject
public import OAI.NumberTheory.Langlands.GlobalLocalization
import OAI.NumberTheory.Langlands.LocalWeil.ClassPolar
import OAI.NumberTheory.Langlands.LocalKernelBasic

/-!
# Complex presentation
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField _root_.MeasureTheory Langlands.GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} (P : Prolong K ι v)

open Langlands.LocalWeil Langlands.TimeGroup

private lemma class_inj {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsArch L]
    (h : absDegree L = 2) : Injective (classArith L) := by
  have hs : Surjective (sheet L) := (surjective_ofComplex h).comp polar.surjective
  rintro x y e
  obtain ⟨z,rfl⟩ := hs x
  obtain ⟨w,rfl⟩ := hs y
  exact congrArg _ ((classArith_sheet_bijective h).1 e)

variable [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [HasPicard K] [Singles K] [PicardLaws K] [SingledKernel K] [LocalLaws K]
  (cv : absDegree v.Comp = 2)

include cv

private lemma embedding_target : IsClosedEmbedding (target P) := by
  have hp : IsProperMap (target P) := by
    apply isProperMap_of_comp_of_t2 (map_continuous _) (map_continuous (localTime v.Comp))
    rw [show _ ∘ _ = _ from funext (time_target P)]
    exact P.time_isProperMap
  exact IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨hp.continuous,injective_target P cv,hp.isClosedMap⟩

lemma complex_chart : Nonempty (Chart P) := by
  let ρ := ContinuousMonoidHom.liftAlong (target P) (classArith v.Comp)
    (embedding_target P cv).isEmbedding (by rw [(surjective_target P).range_eq]; exact subset_univ _)
  have e (x) : target P (ρ x) = classArith v.Comp x :=
    ContinuousMonoidHom.liftAlong_apply ..
  refine ⟨⟨ρ, ⟨?_, ?_⟩, ?_, ?_, e⟩⟩
  · intro x y h
    exact class_inj cv (by rw [← e,← e,h])

  · intro d
    obtain ⟨x,h⟩ := arch_classArith_surjective (target P d)
    exact ⟨_, injective_target P cv ((e x).trans h)⟩
  · intro x
    exact (AbsGal.eq_one_of_complex cv _).trans (AbsGal.eq_one_of_complex cv _).symm
  · intro x
    rw [← time_target,e,localTime_classArith_arch]

private lemma map_target : (symmWave P).map (target P) = localKernel v.Comp := by
  ext s hs
  rw [Measure.map_apply (map_continuous _).measurable hs]
  have hz : target P ⁻¹' {1} = {1} := by
    ext d
    change target P d = 1 ↔ d = 1
    exact ⟨fun e => injective_target P cv (e.trans (map_one _).symm),fun e => by rw [e,map_one]⟩
  rw [← measure_sdiff_null (finite_symmWave P).zero,← hz,← preimage_sdiff,
      SingledKernel.off_one P _ (hs.diff (measurableSet_singleton _)) (fun h => h.2 rfl),
      measure_sdiff_null (measure_singleton _)]

variable {P}

lemma complex_formula (X : Chart P) : X.Formula := by
  apply (embedding_target P cv).measurableEmbedding.map_injective
  rw [map_target P cv, Measure.map_map (map_continuous _).measurable (map_continuous _).measurable,
      show _ ∘ _ = _ from funext X.picard,map_archLaw]

lemma complex_calibrated [GlobalWeilLaws] [WeilLocalization] (X : Chart P) : X.Calibrated := by
  intro E _ _ ι' w Q b cw Y x
  obtain ⟨l,hl⟩ := WeilLocalization.exists_loc ι v P.loc P.loc_base
  obtain ⟨a,ha⟩ := MotionArc.exists_arc GlobalWeilCompact ι ι' b.a.f
  obtain ⟨r,hr,e⟩ := hl.restrict a w Q.loc Q.loc_base b.g b.continuous (by rw [ha]; exact b.square)
  apply injective_target P cv
  apply IdeleClass.single_injective
  rw [X.picard, ← hl.classArith_apply, ← e, GlobalWeilLaws.classArith_map,
    IsWeilLocalization.classArith_apply hr,ha, ← Y.picard, single_target,single_target,
    pic_apply,pic_apply,b.coe_map,PicardLaws.norm]

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
