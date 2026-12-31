module

public import OAI.NumberTheory.Langlands.SplitGenericPlaces
public import OAI.NumberTheory.Langlands.CompletelySplitBasic

import OAI.NumberTheory.Langlands.PlacesRational
/-!
# The split generic filter and the degree-one filter

The split generic filter is the infimum of restrictions of power-saving degree-one
filters from larger number fields.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open _root_.Filter

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]

lemma eventually_split_degreeOne :
    ∀ᶠ v in degreeOne F, v.Split :=
  (eventually_degreeOne.and (FinPlace.eventually_absRamIdx F).degreeOne).mono
    fun _ h ↦ FinPlace.split_iff.mpr h

lemma eventually_completelySplit_degreeOne [IsGalois ℚ F] :
    ∀ᶠ v in degreeOne F, CompletelySplit F v.p := by
  filter_upwards [eventually_split_degreeOne] with v hv
  exact completelySplit_iff_embeds.mpr ⟨(hv.exists_padic rfl).choose⟩

lemma tendsto_powerSavingPlaces_restrict (i : F →+* K) :
    Tendsto (fun w ↦ w.restrict i) (powerSavingPlaces K) (powerSavingPlaces F) := by
  rw [powerSavingPlaces_eq (F := F)]
  refine tendsto_inf.mpr ⟨(tendsto_degreeOne_restrict i).mono_left powerSavingPlaces_le_degreeOne,
    tendsto_comap_iff.mpr ?_⟩
  simpa only [Function.comp_def, FinPlace.p_restrict] using FinPlace.tendsto_powerSaving (F := K)


lemma eventually_completelySplit_splitGeneric (F : Type) [Field F] [NumberField F] :
    ∀ᶠ q in splitGeneric, CompletelySplit F q := by
  obtain ⟨K, _, _, _, ⟨i⟩, -⟩ := exists_galois_enlargement F F
  exact (eventually_embeds_splitGeneric K).mono fun _ h ↦
    (completelySplit_iff_embeds.mpr h).restrict i

lemma eventually_split_splitGenericPlaces :
    ∀ᶠ v in splitGenericPlaces F, v.Split :=
  (FinPlace.tendsto_splitGeneric.eventually (eventually_completelySplit_splitGeneric F)).mono
    fun _ h ↦ h.split rfl

lemma splitGenericPlaces_le_powerSavingPlaces :
    splitGenericPlaces F ≤ powerSavingPlaces F := by
  intro s hs
  have he := eventually_powerSavingPlaces_iff.mp hs
  filter_upwards [eventually_split_splitGenericPlaces, FinPlace.tendsto_splitGeneric.eventually
    (he.filter_mono splitGeneric_le_powerSaving)] with v hv h
  exact h v rfl hv.q_eq_p

lemma splitGenericPlaces_le_degreeOne :
    splitGenericPlaces F ≤ degreeOne F :=
  splitGenericPlaces_le_powerSavingPlaces.trans powerSavingPlaces_le_degreeOne

lemma eventually_splitGeneric_completelySplit_iff (K : Type) [Field K] [NumberField K]
    {P : Nat.Primes → Prop} :
    (∀ᶠ q in splitGeneric, P q) ↔
      ∃ (F : Type) (_ : Field F) (_ : NumberField F),
        IsGalois ℚ F ∧ Nonempty (K →+* F) ∧
        ∀ᶠ q in powerSaving, CompletelySplit F q → P q := by
  rw [eventually_splitGeneric_iff K]
  refine exists_congr fun F ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ ?_
  simp only [completelySplit_iff_embeds]


lemma eventually_splitGenericPlaces_powerSaving_iff {P : FinPlace F → Prop} :
    (∀ᶠ v in splitGenericPlaces F, P v) ↔
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (i : F →+* K),
        IsGalois ℚ K ∧ ∀ᶠ w in powerSavingPlaces K, P (w.restrict i) := by
  constructor
  · intro h
    obtain ⟨K, _, _, hg, ⟨i⟩, hK⟩ :=
      (eventually_splitGeneric_completelySplit_iff F).mp (eventually_splitGenericPlaces_iff.mp h)
    refine ⟨K, inferInstance, inferInstance, i, hg, ?_⟩
    filter_upwards [FinPlace.tendsto_powerSaving.eventually hK,
      eventually_completelySplit_degreeOne.filter_mono powerSavingPlaces_le_degreeOne] with w hp hs
    exact hp hs (w.restrict i) (w.p_restrict i)
  · rintro ⟨K, _, _, i, _, h⟩
    rw [← map_splitGenericPlaces_restrict i, eventually_map]
    exact h.filter_mono splitGenericPlaces_le_powerSavingPlaces

lemma splitGenericPlaces_neBot_of_powerSaving
    (h : ∀ (K : Type) [Field K] [NumberField K], (powerSavingPlaces K).NeBot) :
    (splitGenericPlaces F).NeBot := by
  refine ⟨fun e ↦ ?_⟩
  have hf : ∀ᶠ _ in splitGenericPlaces F, False := by rw [e]; exact eventually_bot
  obtain ⟨K, _, _, _, _, hK⟩ := eventually_splitGenericPlaces_powerSaving_iff.mp hf
  have := h K
  exact hK.exists.choose_spec

lemma splitGeneric_neBot_of_powerSaving
    (h : ∀ (K : Type) [Field K] [NumberField K], (powerSavingPlaces K).NeBot) :
    splitGeneric.NeBot :=
  haveI := splitGenericPlaces_neBot_of_powerSaving (F := ℚ) h
  (FinPlace.tendsto_splitGeneric (F := ℚ)).neBot

instance [splitGeneric.NeBot] : (splitGenericPlaces F).NeBot :=
  NeBot.comap_of_surj inferInstance FinPlace.p_surjective

end OAI.ArithmeticGeometry.Langlands
