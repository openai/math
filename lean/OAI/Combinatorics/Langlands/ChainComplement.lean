module

public import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Order.Zorn

/-!
# Complementing an entire chain
-/

@[expose] public section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

open Set Filter Topology
open scoped RankMetric

variable {L : Type*} [CompleteLattice L] [Ranked L]

section
variable [RankCC L]

theorem disjoint_sSup_directed {s : Set L} (hs : DirectedOn (· ≤ ·) s)
    {a : L} (h : ∀ x ∈ s, Disjoint a x) : Disjoint a (sSup s) := by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp
  let := Ranked.metricSpace L
  have : Nonempty s := ⟨⟨_, ne.choose_spec⟩⟩
  have : IsDirectedOrder s := hs.isDirectedOrder
  have conv := SupConvergenceClass.tendsto_coe_atTop_isLUB _ _ (isLUB_sSup s)
  rw [disjoint_iff]
  exact (isClosed_eq (continuous_const.inf continuous_id') continuous_const).mem_of_tendsto
    conv (.of_forall fun x => disjoint_iff.mp (h x x.property))

theorem codisjoint_sInf_directed {s : Set L} (hs : DirectedOn (· ≥ ·) s)
    {a : L} (h : ∀ x ∈ s, Codisjoint a x) : Codisjoint a (sInf s) :=
  disjoint_sSup_directed (L := Lᵒᵈ) (s := s) hs h

end

variable [ComplementedLattice L]

theorem interpose_complement {a b x : L} (h : a ≤ b) (ha : Disjoint x a)
    (hb : Codisjoint x b) : ∃ c, a ≤ c ∧ c ≤ b ∧ IsCompl x c := by
  obtain ⟨z, hz, hz'⟩ := (ha.symm.mono_right (inf_le_left (b := b))).exists_isCompl
  refine ⟨z ⊓ b, le_inf hz h, inf_le_right, ?_, ?_⟩
  · rw [disjoint_iff, inf_comm z, ← inf_assoc]
    exact hz'.symm.inf_eq_bot
  · have e : x ⊓ b ⊔ z ⊓ b = b := by
      rw [← sup_inf_assoc_of_le _ inf_le_right, hz'.symm.sup_eq_top, top_inf_eq]
    rw [codisjoint_iff]
    calc
      x ⊔ z ⊓ b = x ⊔ (x ⊓ b ⊔ z ⊓ b) := by rw [← sup_assoc]; simp
      _ = ⊤ := by rw [e]; exact hb.eq_top

variable [RankCC L] {I : Type*} [LinearOrder I]

/-- Complement a chain in a complete ranked lattice admitting complements. -/
theorem exists_antitone_complements {f : I → L} (hf : Monotone f) :
    ∃ g : I → L, Antitone g ∧ ∀ i, IsCompl (f i) (g i) := by
  let S := {r : Set (I × L) | (∀ p ∈ r, IsCompl (f p.1) p.2) ∧
    ∀ p ∈ r, ∀ q ∈ r, p.1 ≤ q.1 → q.2 ≤ p.2}
  obtain ⟨r, ⟨compl, anti⟩, max⟩ := zorn_subset S (by
    intro c hc dir
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun A h => subset_sUnion_of_mem h⟩
    · rintro p ⟨A, hA, hp⟩
      exact (hc hA).1 p hp
    · rintro p ⟨A, hA, hp⟩ q ⟨B, hB, hq⟩
      rcases dir.total hA hB with h | h
      · exact (hc hB).2 p (h hp) q hq
      · exact (hc hA).2 p hp q (h hq))
  have full (i : I) : ∃ x, (i, x) ∈ r := by
    let a := {x | ∃ j, (j, x) ∈ r ∧ i ≤ j}
    let b := {x | ∃ j, (j, x) ∈ r ∧ j ≤ i}
    have ha : Disjoint (f i) (sSup a) := by
      apply disjoint_sSup_directed
      · rintro x hx y hy
        obtain ⟨j, hj, _⟩ := id hx
        obtain ⟨k, hk, _⟩ := id hy
        rcases le_total j k with h | h
        · exact ⟨x, hx, le_rfl, anti _ hj _ hk h⟩
        · exact ⟨y, hy, anti _ hk _ hj h, le_rfl⟩
      · rintro x ⟨j, hj, h⟩
        exact (compl _ hj).disjoint.mono_left (hf h)
    have hb : Codisjoint (f i) (sInf b) := by
      apply codisjoint_sInf_directed
      · rintro x hx y hy
        obtain ⟨j, hj, _⟩ := id hx
        obtain ⟨k, hk, _⟩ := id hy
        rcases le_total j k with h | h
        · exact ⟨y, hy, anti _ hj _ hk h, le_rfl⟩
        · exact ⟨x, hx, le_rfl, anti _ hk _ hj h⟩
      · rintro x ⟨j, hj, h⟩
        exact (compl _ hj).codisjoint.mono_left (hf h)
    have ab : sSup a ≤ sInf b := by
      refine sSup_le ?_
      rintro x ⟨j, hj, ij⟩
      refine le_sInf ?_
      rintro y ⟨k, hk, ki⟩
      exact anti _ hk _ hj (ki.trans ij)
    obtain ⟨x, l, u, e⟩ := interpose_complement ab ha hb
    have s : insert (i, x) r ∈ S := by
      refine ⟨?_, ?_⟩
      · rintro p (rfl | hp)
        · exact e
        · exact compl p hp
      · rintro p (rfl | hp) q (rfl | hq) h
        · exact le_rfl
        · exact le_trans (le_sSup (show q.2 ∈ a from ⟨_, hq, h⟩)) l
        · exact u.trans (sInf_le (show p.2 ∈ b from ⟨_, hp, h⟩))
        · exact anti _ hp _ hq h
    exact ⟨x, max s (subset_insert _ _) (mem_insert _ _)⟩
  choose g hg using full
  exact ⟨g, fun i j => anti _ (hg i) _ (hg j), fun i => compl _ (hg i)⟩

end OAI.Combinatorics.Langlands
