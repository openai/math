module

public import OAI.MeasureTheory.Langlands.SubgroupHaarComparison

/-!
# Borel dependence of subgroup Haar measures along decreasing chains
-/

noncomputable section
set_option autoImplicit false

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory Topology Set
open scoped Pointwise ENNReal
open TopologicalSpace

section Code

variable {G : Type*} [TopologicalSpace G] [SecondCountableTopology G]

private def Code (K : Set G) (F : Finset (countableBasis G)) : Prop :=
  K ⊆ ⋃ B ∈ F, (B : Set G) ∧ ∀ B ∈ F, ((B : Set G) ∩ K).Nonempty

private theorem measurableSet_code {f : ℝ → Set G} (hf : Antitone f)
    (F : Finset (countableBasis G)) :
    MeasurableSet {r | Code (f r) F} :=
  OrdConnected.measurableSet ⟨by
    intro a ha b hb r hr
    exact ⟨(hf hr.1).trans ha.1, fun B hB => (hb.2 B hB).mono
      (inter_subset_inter_right _ (hf hr.2))⟩⟩

variable [Group G] [IsTopologicalGroup G]

private theorem exists_code_small {V : Set G} (hV : V ∈ 𝓝 1) {K : Set G}
    (hK : IsCompact K) :
    ∃ F, Code K F ∧ ∀ B ∈ F, ∀ x ∈ (B : Set G), ∀ y ∈ (B : Set G), x * y⁻¹ ∈ V := by
  classical
  have (x : G) : ((fun p : G × G => p.1 * p.2⁻¹) ⁻¹' V) ∈ 𝓝 (x, x) :=
    (continuous_fst.mul continuous_snd.inv).continuousAt (by simpa)

  have h (x : G) : ∃ B : countableBasis G, x ∈ (B : Set G) ∧
      ∀ y ∈ (B : Set G), ∀ z ∈ (B : Set G), y * z⁻¹ ∈ V := by
    obtain ⟨U,hU,W,hW,h⟩ := mem_nhds_prod_iff.mp (this x)
    obtain ⟨B,hB,hx,hsub⟩ := (isBasis_countableBasis G).mem_nhds_iff.mp (Filter.inter_mem hU hW)
    exact ⟨⟨B,hB⟩, hx, fun y hy z hz => h (show (y,z) ∈ U ×ˢ W from
      ⟨(hsub hy).1, (hsub hz).2⟩)⟩
  choose B hx hsmall using h
  obtain ⟨s, hs, hcov⟩ := hK.elim_nhds_subcover (fun x => (B x : Set G))
    (fun x _ => ((isBasis_countableBasis G).isOpen (B x).2).mem_nhds (hx x))
  refine ⟨s.image B, ⟨?_, ?_⟩, ?_⟩
  · intro x hx'
    obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.mp (hcov hx')
    exact mem_iUnion₂.mpr ⟨B y, Finset.mem_image_of_mem _ hy, hy'⟩
  · intro U hU
    obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hU
    exact ⟨x,hx x, hs x hx'⟩
  · intro U hU
    obtain ⟨x,-,rfl⟩ := Finset.mem_image.mp hU
    exact hsmall x

omit [IsTopologicalGroup G] in
private theorem near_code {K L V : Set G} {F : Finset (countableBasis G)}
    (hK : Code K F) (hL : Code L F)
    (h : ∀ B ∈ F, ∀ x ∈ (B : Set G), ∀ y ∈ (B : Set G), x * y⁻¹ ∈ V) :
    K ⊆ V * L := by
  intro x hx
  obtain ⟨B, hB, hx'⟩ := mem_iUnion₂.mp (hK.1 hx)
  obtain ⟨y,hy,hy'⟩ := hL.2 B hB
  exact ⟨_, h B hB x hx' y hy, y, hy', inv_mul_cancel_right x y⟩

end Code

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [SecondCountableTopology G]
  {f : ℝ → Subgroup G}

private theorem compare {S T : Subgroup G}
    (hS : IsCompact (S : Set G)) (hT : IsCompact (T : Set G)) (hst : S ≤ T)
    {V : Set G} (hc : (T : Set G) ⊆ V * (S : Set G))
    (hv : ∀ x ∈ V, x⁻¹ ∈ V)
    {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B) (hab : V * A ⊆ B) :
    subHaar T A ≤ subHaar S B ∧ subHaar S A ≤ subHaar T B := by
  have := prob_subHaar hT
  simpa using subHaar_compare hS (subHaar T)
    (fun _ hx => map_mul_right_subHaar (hst hx))
    ((ae_subHaar T).mono fun _ hx => hc hx)
    hv hA hB hab

variable [LocallyCompactSpace G] (hf : Antitone f) (hc : ∀ r, IsCompact (f r : Set G))
include hf hc

private theorem meas_open {U : Set G} (hU : IsOpen U) :
    Measurable (fun r => subHaar (f r) U) := by
  apply measurable_of_Ioi
  intro a
  let A := {r | a < subHaar (f r) U}
  let C (F : Finset (countableBasis G)) := {r | Code (f r : Set G) F}
  have he : A = ⋃ F, ⋃ (_ : C F ⊆ A), C F := by
    refine Set.Subset.antisymm ?_ (iUnion₂_subset fun _ h => h)
    intro r hr
    change a < subHaar (f r) U at hr
    rw [hU.measure_eq_iSup_isCompact] at hr
    simp only [lt_iSup_iff] at hr
    obtain ⟨K, hku, hK, ha⟩ := hr
    obtain ⟨V,W,hV,-,h1,hW,h⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (1 : G))) hK (hU.preimage continuous_mul)
      (by rintro ⟨_,y⟩ ⟨rfl, hy⟩; exact show 1 * y ∈ U by simpa using hku hy)
    let D := V ∩ Inv.inv ⁻¹' V
    have hD : D ∈ 𝓝 1 := (hV.inter (hV.preimage continuous_inv)).mem_nhds
      ⟨h1 rfl, by simpa using h1 (mem_singleton _)⟩
    have hd (x : G) (hx : x ∈ D) : x⁻¹ ∈ D := ⟨hx.2, by simpa using hx.1⟩
    have hmul : D * K ⊆ U := by
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact h (show (x,y) ∈ V ×ˢ W from ⟨hx.1,hW hy⟩)

    obtain ⟨F, hF, hsmall⟩ := exists_code_small hD (hc r)
    have hC : C F ⊆ A := by
      intro t ht
      apply lt_of_lt_of_le ha
      rcases le_total r t with hrt | htr
      · exact (compare (hc t) (hc r) (hf hrt) (near_code hF ht hsmall) hd
          hK.measurableSet hU.measurableSet hmul).1
      · exact (compare (hc r) (hc t) (hf htr) (near_code ht hF hsmall) hd
          hK.measurableSet hU.measurableSet hmul).2
    exact mem_iUnion₂.mpr ⟨F,hC,hF⟩
  change MeasurableSet A
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    measurableSet_code (fun _ _ h => hf h) _

public theorem measurable_subHaar : Measurable (fun r => subHaar (f r)) := by
  apply Measure.measurable_of_measurable_coe
  have := fun r => prob_subHaar (hc r)
  intro A hA
  refine MeasurableSpace.induction_on_inter BorelSpace.measurable_eq isPiSystem_isOpen
    ?_ ?_ ?_ ?_ A hA
  · simp
  · exact fun _ => meas_open hf hc
  · intro U hU h
    simp_rw [measure_compl hU (measure_ne_top _ _), measure_univ]
    exact measurable_const.sub h
  · intro U hd hU h
    simp_rw [measure_iUnion hd hU]
    exact Measurable.tsum h

end OAI.MeasureTheory.Langlands
