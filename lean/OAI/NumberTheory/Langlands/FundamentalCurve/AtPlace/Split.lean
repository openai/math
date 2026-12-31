module

public import OAI.NumberTheory.Langlands.SecondCountable
public import OAI.NumberTheory.Langlands.LocalWeil.Topology

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Remainder
import OAI.NumberTheory.Langlands.SU2.PoissonTransform

/-!
# Splitting mass into regular part and remainder
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open MeasureTheory.Langlands

open WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v} (S : Presentation P)

open Wild UpperRam
open scoped ENNReal Pointwise

private lemma wild_bound {V : Type} [Group V] [TopologicalSpace V] [WeilDegree V]
  [MeasurableSpace V] [BorelSpace V] [T2Space V] [SecondCountableTopology V]
  [LocallyCompactSpace V] [UpperRam V] :
    subHaar (inertia V) (deep V : Set V)ᶜ + wildMeasure V (deep V : Set V)ᶜ ≤ 1 := by
  have := prob_subHaar (S := inertia V) compact_ker
  rw [show wildMeasure V (deep V : Set V)ᶜ = 0 from ae_iff.mp wild_ae_deep,add_zero]
  exact prob_le_one

private lemma tame {D : Type} [MeasurableSpace D] [One D]
    (μ ν : Measure D) [IsProbabilityMeasure μ]
    (s : Set D) (hs : MeasurableSet s) (hs1 : 1 ∈ s)
    (lower : ∀ {t}, MeasurableSet t → 1 ∉ t → μ t ≤ ν t)
    (hn : μ s = 0) (he : ν sᶜ ≤ 1) : μ = ν.restrict sᶜ := by
  have ae : ∀ᵐ x ∂μ, x ∈ sᶜ := by simpa [ae_iff] using hn
  have le : μ ≤ ν.restrict sᶜ := by
    rw [← Measure.restrict_eq_self_of_ae_mem ae]
    refine Measure.le_iff.mpr fun t ht => ?_
    rw [Measure.restrict_apply ht,Measure.restrict_apply ht]
    exact lower (ht.inter hs.compl) (fun h => h.2 hs1)
  refine Measure.eq_of_le_of_measure_univ_eq le ((le _).antisymm ?_)
  rwa [Measure.restrict_apply_univ,measure_univ]

namespace Presentation

omit [HasContact K] in
private lemma regular_zero_map :
    (S.regular 0).map P.toWeil = subHaar (inertia _) := by
  have he : (inertia S.W).map S.π.toMonoidHom = inertia _ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · obtain ⟨x,rfl⟩ := S.π_surjective y
      exact fun h => ⟨x,h,rfl⟩
  have hr : Real.exp (-((0 : ℕ) * Real.log v.q) / 2) ∈ Icc 0 1 := param_mem v 0
  have := SU2.probability_poissonMeasure hr
  rw [regular, Measure.map_map (map_continuous _).measurable (map_continuous _).measurable,
    show P.toWeil ∘ S.joint = S.π ∘ Prod.fst from funext S.toWeil_joint,
    ← Measure.map_map (map_continuous _).measurable measurable_fst, regSlice,
    S.q_eq, Measure.map_fst_prod, measure_univ, one_smul, degHaar,
    ← he, ← map_subHaar _ compact_ker]
  simp

variable (e : S.Estimates) (a : ArtinLaw P) (r : Rich (LocalWeil v.Comp))

include e in
lemma split_pos (m : ℕ) (hm : m ≠ 0) : normalized P m = S.regular m := by
  have z : S.regular m {1} = 0 := by
    have hne : 1 ∉ stepSlice P m := by simp [stepSlice,hm,(step_pos v).ne']
    have : ∀ᵐ d ∂S.regular m, d ≠ 1 := (S.regular_ae m).mono (by rintro _ hd rfl; exact hne hd)
    simpa [ae_iff] using this
  exact ext_offOne ((finite_normalized P m).zero.trans z.symm)
    (fun _ hs ho => (e.above m hs (fun h => (hm h).elim)).antisymm (e.below m hs ho))

include r
omit [HasContact K] in
private lemma null_locus : S.regular 0 (locus P) = 0 := by
  rw [locus,← Measure.map_apply (map_continuous _).measurable measurableSet_deep,
    S.regular_zero_map,r.null]

include e

lemma map_remainder :
    S.remainder.map Subtype.val = (normalized P 0).restrict (locus P) := by
  rw [remainder, S.emb.map_comap,Subtype.range_coe]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change ((normalized P 0).restrict (locus P)) ((S.W : Set P.D)ᶜ) = _
  have hs : MeasurableSet (S.W : Set P.D)ᶜ := S.W.isClosed'.measurableSet.compl
  rw [Measure.restrict_apply hs]
  exact le_bot_iff.mp ((e.above 0 (hs.inter (measurableSet_locus P)) (fun _ => inter_subset_left)).trans
    ((measure_mono inter_subset_right).trans (S.null_locus r).le))

include a

private lemma complement :
    S.regular 0 = (normalized P 0).restrict (locus P)ᶜ := by
  have one : 1 ∈ locus P := by rw [locus,mem_preimage,map_one]; exact Subgroup.one_mem _
  refine tame _ _ _ (measurableSet_locus P) one (fun {_} => e.below 0) (S.null_locus r) ?_
  rw [locus, ← preimage_compl]
  exact le_trans (a _ measurableSet_deep.compl (fun h => h (Subgroup.one_mem _))).le wild_bound

lemma split_zero :
    normalized P 0 = S.regular 0 + S.remainder.map Subtype.val := by
  rw [S.map_remainder e r,S.complement e a r,add_comm,
    Measure.restrict_add_restrict_compl (measurableSet_locus P)]

lemma remainder_proj (s) (hs : MeasurableSet s) (ho : 1 ∉ s) :
    S.remainder (S.π ⁻¹' s) = wildMeasure _ s := by
  have h := a s hs ho
  rw [S.split_zero e a r,Measure.add_apply,
    Measure.map_apply measurable_subtype_coe (hs.preimage (map_continuous _).measurable),
    ← S.regular_zero_map,Measure.map_apply (map_continuous _).measurable hs] at h
  exact (ENNReal.add_right_inj (measure_ne_top _ _)).mp h

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Presentation
