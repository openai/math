module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Local
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Balmy

/-!
# Simple local choice criteria

Build a domain in two steps: first choose a compact set K of
basic colors. Then the assertions here provide, for any desired
finite number of palettes, the corresponding good Domain for
every sufficiently small σ (simultaneously by taking the
intersection of the eventual sets).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Clearance

variable {Leg : Type} [Fintype Leg]
variable {c : ClockData Leg} {D : Domain c}

open Filter Topology

omit [Fintype Leg] in
theorem choice_good {K : Set c.Color} (h : IsCompact K) (g : ∀ t ∈ K, c.Basic t) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), (⟨K, σ⟩ : Domain c).Good :=
  (show ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 < σ from self_mem_nhdsWithin).mono fun _ pos => ⟨pos, h, g⟩

theorem choice_balmy {K : Set c.Color} {t : c.Color} (h : K ∈ 𝓝 t) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), Balmy ⟨K, σ⟩ t := by
  have : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ i, σ < c.speed t i :=
    eventually_all.mpr fun i => gt_mem_nhds (c.speed_pos _ i)
  exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ hσ => ⟨h, hσ⟩

theorem choice_fertile {I : Type*} [Fintype I] {h : I → ℚ}
    {K : Set c.Color} {z : I → c.Color}
    (hz : Function.Surjective (c.polar z)) (hK : ∀ i, K ∈ 𝓝 (z i))
    (pos : ∀ i, 0 < h i) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), Fertile ⟨K, σ⟩ z h :=
  ((Load.local_choice pos hz).filter_mono nhdsWithin_le_nhds).mono fun _ e => ⟨hK, e⟩

theorem choice_K {I : Type*} [Finite I] {z : I → c.Color} (hz : ∀ i, c.Basic (z i))
    {P : Set c.Color} (hP : ∀ i, P ∈ 𝓝 (z i)) :
    ∃ K : Set c.Color, IsCompact K ∧ (∀ t ∈ K, c.Basic t) ∧ K ⊆ P ∧
      ∀ i, K ∈ 𝓝 (z i) := by
  have a (i) : ∃ K ∈ 𝓝 (z i), K ⊆ P ∩ {t | c.Basic t} ∧ IsCompact K :=
    local_compact_nhds (inter_mem (hP i) ((c.isOpen_basic).mem_nhds (hz i)))
  choose K n s k using a
  exact ⟨_, isCompact_iUnion k,
    fun _ h => (Set.iUnion_subset s h).2, fun _ h => (Set.iUnion_subset s h).1,
    fun i => mem_of_superset (n i) (Set.subset_iUnion _ _)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
