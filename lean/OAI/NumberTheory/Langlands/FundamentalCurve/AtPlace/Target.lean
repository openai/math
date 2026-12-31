module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Singles
import OAI.NumberTheory.Langlands.LocalKernelBasic

/-!
# Singled Picard character and kernel
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open _root_.NumberField _root_.MeasureTheory GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [HasPicard K] [Singles K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : Place F} (P : Prolong K ι v)

/-- Character valued in the local multiplicative group. -/
def target : P.D →ₜ* v.Compˣ :=
  ContinuousMonoidHom.liftAlong (IdeleClass.single v) (pic P)
    (IdeleClass.single_isClosedEmbedding v).isEmbedding
    (by rintro _ ⟨d,rfl⟩; exact Singles.hits P d)

lemma single_target (d : P.D) :
    IdeleClass.single v (target P d) = pic P d :=
  ContinuousMonoidHom.liftAlong_apply ..

lemma time_target [Picard K] (d : P.D) :
    localTime _ (target P d) = P.time d := by
  rw [← IdeleClass.time_single,single_target,time_pic]

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
class SingledKernel : Prop where
  off_one {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : Place F} (P : Prolong K ι v) (s : Set v.Compˣ) (hs : MeasurableSet s) (ho : 1 ∉ s) :
    symmWave P (target P ⁻¹' s) = localKernel v.Comp s

theorem surjective_target [Picard K] [SingledKernel K] : Surjective (target P) := by
  have hp : IsProperMap (target P) := by
    apply isProperMap_of_comp_of_t2 (map_continuous _) (map_continuous (localTime v.Comp))
    rw [show _ ∘ _ = _ from funext (time_target P)]
    exact P.time_isProperMap
  let s := (range (target P))ᶜ
  have hs : IsOpen s := hp.isClosed_range.isOpen_compl
  have ho : 1 ∉ s := not_not.mpr ⟨1,map_one _⟩
  intro x
  by_contra hx
  have h := hs.measure_pos (localKernel v.Comp) ⟨x,hx⟩
  rw [← SingledKernel.off_one P s hs.measurableSet ho, show target P ⁻¹' s = ∅ from
    eq_empty_iff_forall_notMem.mpr fun y hy => hy ⟨y,rfl⟩, measure_empty] at h
  exact lt_irrefl _ h

theorem singledKernel [WaveSum K]
    (B : ∀ F : Type, ∀ [Field F] [NumberField F], BorelSpace (IdeleClass F)) :
    SingledKernel K where
  off_one {F _ _ ι v} P s hs ho := by
    have := B F
    let C := IdeleClass.single v '' s
    have hm : MeasurableSet C :=
      (IdeleClass.single_isClosedEmbedding v).measurableEmbedding.measurableSet_image' hs
    have hone : 1 ∉ C := by
      rintro ⟨a,ha,h⟩
      exact ho (((IdeleClass.single_eq_one _ _).mp h) ▸ ha)
    obtain ⟨Q,hQ⟩ := extend_P P
    have h := WaveSum.formula Q hm hone
    simp_rw [show ∀ w (R : Prolong K ι w), pic R ⁻¹' C =
      target R ⁻¹' (IdeleClass.single w ⁻¹' C) from by
      intros; ext; simp only [mem_preimage,single_target]] at h
    have hempty (w : Place F) (ne : w ≠ v) : IdeleClass.single w ⁻¹' C = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      rintro x ⟨a,ha,he⟩
      have hz := (IdeleClass.single_mem_range ne.symm a).mp ⟨x,he.symm⟩
      exact ho (hz ▸ ha)
    rwa [tsum_eq_single v (fun w ne => by rw [hempty w ne, preimage_empty,measure_empty]),
      tsum_eq_single v (fun w ne => by rw [hempty w ne,measure_empty]),hQ,
      show IdeleClass.single v ⁻¹' C = s from preimage_image_eq _ (IdeleClass.single_injective _)] at h

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
