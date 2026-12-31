module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Remainder
public import OAI.NumberTheory.Langlands.ArtinContact
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas
import OAI.NumberTheory.Langlands.Prolong.Fiber
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Cylinder
import Mathlib.Topology.Algebra.ClopenNhdofOne
import OAI.NumberTheory.Langlands.SecondCountable
import Mathlib.Topology.Metrizable.Urysohn

/-!
# From the Artin contact calibration to the Artin law
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open MeasureTheory.Langlands

open WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

  {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v)

open LocalWeil UpperRam
open scoped ENNReal

/-- Galois channel to a finite level, via prolongation. -/
def atArtin (F : GField) : LocalWeil v.Comp →ₜ* F.G :=
  (⟨F.proj,F.continuous_proj⟩ : AbsGal ℚ →ₜ* F.G).comp (P.loc.galMap.comp (toGalois _))

private lemma sep (σ τ : AbsGal ℚ)
    (h : ∀ F : GField, F.proj σ = F.proj τ) : σ = τ := by
  by_contra hn
  have : 1 ∈ ({σ * τ⁻¹}ᶜ : Set (AbsGal ℚ)) :=
    Ne.symm (mt mul_inv_eq_one.mp hn)
  obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isClosed_singleton.isOpen_compl this
  let F := GField.fixed H.toOpenSubgroup H.2
  have hm : σ * τ⁻¹ ∈ F.U :=
    F.proj_eq_one.mp (by rw [map_mul,map_inv,h,mul_inv_cancel])
  unfold F at hm
  rw [GField.U_fixed] at hm
  exact hH hm rfl

/-- Ramification input expressed as weights in finite projections. -/
def Atoms : Prop :=
  ∀ F : GField, ∃ w : FinPlace F, P.pt.place F.base = w ∧ ∀ σ : F.G, σ ≠ 1 →
    (subHaar (inertia _) + wildMeasure _ : Measure (LocalWeil v.Comp)) (atArtin P F ⁻¹' {σ}) =
      (periodMass v)⁻¹ * ENNReal.ofReal (w.contact σ)

variable [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K] [ArtinContact K]

private lemma lhs (F : GField) (w : FinPlace F) (hw : P.pt.place F.base = w)
    (σ : F.G) (hs : σ ≠ 1) :
    ((normalized P 0).map P.toWeil) (atArtin P F ⁻¹' {σ}) =
      (periodMass v)⁻¹ * ENNReal.ofReal (w.contact σ) := by
  have hm : MeasurableSet (atArtin P F ⁻¹' {σ}) :=
    (map_continuous _).measurable (measurableSet_singleton _)
  rw [Measure.map_apply (map_continuous _).measurable hm,normalized,Measure.smul_apply,
    Measure.restrict_apply ((map_continuous _).measurable hm), smul_eq_mul]
  congr 1
  have off : 1 ∉ ({w.pitchPoint 0 σ} : Set (TimeGroup F.G)) :=
    fun h => hs ((w.pitchPoint_eq_one.mp h.symm).2)
  rw [← FinPlace.pitchWeight_zero, ← FinPlace.primeLambda_singleton,
    ← ArtinContact.prime _ _ _ hw, PlacePt.contactOn,
    mapOffOne_apply (map_continuous _).measurable (measurableSet_singleton _) off,
    ← P.map_fieldContact_rat,← P.preserving_massD.map_eq,
    Measure.map_map (map_continuous _).measurable measurable_subtype_coe,
    Measure.map_apply (by fun_prop)
      ((map_continuous _).measurable (measurableSet_singleton _))]
  congr 1
  ext d
  change (F.proj (P.loc.galMap (toGalois _ (P.toWeil d))) = σ ∧ d ∈ stepSlice P 0) ↔
    (P.time d, F.proj (TimeGroup.gal K (ZF.subtype K (.id ℚ) d))) = w.pitchPoint 0 σ
  rw [P.toGalois_toWeil,P.galMap_toGal,← ZF.galMap_gal,ClosureHom.id_galMap_apply]
  simp [stepSlice,FinPlace.pitchPoint,and_comm]

private lemma polish (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    [T2Space X] [CompactSpace X] : PolishSpace X :=
  letI := TopologicalSpace.metrizableSpaceMetric X
  inferInstance

theorem artin_of_atoms (a : Atoms P) : ArtinLaw P := by
  let μ := (normalized P 0).map P.toWeil
  let ν : Measure (LocalWeil v.Comp) := subHaar (inertia _) + wildMeasure _
  suffices μ.restrict {1}ᶜ = ν.restrict {1}ᶜ by
    intro s hs hoff
    have h := congrArg (· s) this
    dsimp only [μ,ν] at h
    rwa [Measure.restrict_apply hs,Measure.restrict_apply hs,
      inter_eq_left.mpr (subset_compl_singleton_iff.mpr hoff),
      Measure.map_apply (map_continuous _).measurable hs] at h
  have : PolishSpace (Multiplicative ℝ) := inferInstanceAs (PolishSpace ℝ)
  have := polish (AbsGal v.Comp)
  have := (isClosedEmbedding_toGalois_ntime v.Comp).polishSpace
  apply cylinder (Y := fun F : GField => F.G) (fun F => atArtin P F)
  · exact fun _ _ => (isClopen_discrete _).preimage (map_continuous _)
  · exact fun h => ⟨GField.res h, funext fun _ => (GField.res_proj _ _).symm⟩
  · intro x y h
    exact injective_toGalois _ (P.galMap_loc_injective (sep _ _ h))
  · intro F σ hs
    rw [map_one] at hs
    obtain ⟨w,hw,h⟩ := a F
    unfold μ ν
    rw [lhs P F w hw σ hs,h σ hs]
    exact ⟨rfl, ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr
      (pos_iff_ne_zero.mpr (periodMass_ne_zero _))) ENNReal.ofReal_lt_top⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
