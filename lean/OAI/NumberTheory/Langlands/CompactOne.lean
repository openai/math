module

public import OAI.NumberTheory.Langlands.MGL.Quot
import OAI.NumberTheory.Langlands.MGL.Maps
import OAI.NumberTheory.Langlands.Decompose
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness

/-!
# Compact representatives in rank one
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

variable (F : Type) [Field F] [NumberField F]

local notation "G" => MGL 1 (Adele F)

private lemma liftCompact {X Y : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [TopologicalSpace Y] {p : X → Y} (hp : IsOpenQuotientMap p)
    {s : Set Y} (hs : IsCompact s) :
    ∃ t, IsCompact t ∧ s ⊆ p '' t := by
  refine hs.induction_on ⟨∅, isCompact_empty, Set.empty_subset _⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨t, hc, ht⟩
    exact ⟨t, hc, h.trans ht⟩
  · rintro _ _ ⟨_, h₁, h⟩ ⟨_, h₂, h'⟩
    exact ⟨_, h₁.union h₂, by rw [Set.image_union]; exact Set.union_subset_union h h'⟩
  · intro y _
    obtain ⟨x, rfl⟩ := hp.surjective y
    obtain ⟨t, ht, hx⟩ := exists_compact_mem_nhds x
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (hp.isOpenMap.image_mem_nhds hx), t, ht, .rfl⟩

lemma MGL.compact_one :
    ∃ t, IsCompact t ∧ ∀ g : G, detNorm g = 1 → ∃ γ : MGL 1 F, rat γ * g ∈ t := by
  obtain ⟨t, hc, ht⟩ := liftCompact (IdeleClass.isOpenQuotientMap_mk F)
    (IdeleClass.isCompact_modOne F)
  refine ⟨_, hc.image continuous_rankOne_symm, fun g hg => ?_⟩
  have hm : IdeleClass.mk F (det g) ∈ IdeleClass.modOne F := by
    rw [IdeleClass.mem_modOne, IdeleClass.modulus_mk]
    exact Units.ext (NNReal.eq hg)
  obtain ⟨x, hx, he⟩ := ht hm
  rw [← div_eq_one, ← map_div, IdeleClass.mk_eq_one] at he
  obtain ⟨a, ha⟩ := he
  obtain ⟨γ, hγ⟩ := rankOne.surjective a
  refine ⟨γ, x, hx, ?_⟩
  apply rankOne.injective
  rw [rankOne.apply_symm_apply, rankOne_apply, map_mul, det_rat,
    ← rankOne_apply γ, hγ, ha, div_mul_cancel]

instance : CompactSpace (AutoSpace 1 F) := by
  obtain ⟨t, hc, ht⟩ := compact_one F
  have he : toAuto '' t = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro x
    obtain ⟨g, rfl⟩ := toAuto_surjective x
    obtain ⟨γ, hγ⟩ := ht _ (detNorm_centered g)
    refine ⟨_, hγ, ?_⟩
    rw [toAuto_rat_mul, ← toAuto_split_mul (logDet g) (centered g), split_mul_centered]
  constructor
  rw [← he]
  exact hc.image continuous_toAuto

end OAI.NumberTheory.Langlands
