module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Budget

/-!
# Naming stocks in K

See `Naming.correspondence`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens] [VerticalSystem] {V : Venue} {special : File V → Prop}

/-- Indexing the stocks by possibly different names.

For example, indexing up to renaming of labels or slots, or distinguishing
presentation histories. The stock relation should be total in both directions,
and a name applying to multiple stocks should guarantee their mutual
reproduction. We use literally the same recipes, applying any names to the inputs.
-/
structure Naming (special : File V → Prop) (X : Type*) where
  names : X → Bundle V → Prop
  stock x a : names x a → Generated special a.file
  total_name x : ∃ a, names x a
  total_stock a : Generated special a.file → ∃ x, names x a
  reproduced x a b : names x a → names x b → a.Reproduced b

namespace Naming

variable {X : Type*} (m : Naming special X) {l : Law special}

/-- The same budget constraints, allowing every choice of name for each input
occurrence (even repeated inputs). -/
structure Feasible (l : Law special) (H : X → ℝ) : Prop where
  nonneg x : 0 ≤ H x
  le_phi x a : m.names x a → H x ≤ a.file.phi
  budget (t : l.Ticket) (x : t.I → X) (honest : ∀ i, m.names (x i) (t.u i)) :
    0 ≤ (∑ᶠ i, H (x i)) + t.step.expense - t.batch.reward

abbrev MinimalHeight (l : Law special) (H : X → ℝ) :=
  Minimal (m.Feasible l) H

def Agree (h : Bundle V → ℝ) (H : X → ℝ) :=
  ∀ x a, m.names x a → h a = H x

open Filter
open scoped Topology

/-- Take fiberwise infima to return from feasible naming heights to raw heights. -/
private lemma feasible_raw {H} (hH : m.Feasible l H) :
    ∃ f, l.Feasible f ∧ ∀ x a, m.names x a → f a ≤ H x := by
  let C a := H '' {x | m.names x a}
  let f a := if Generated special a.file then sInf (C a) else 0
  have ne a (ha : Generated special a.file) : (C a).Nonempty :=
    Set.Nonempty.image H (m.total_stock a ha)
  have nn a : 0 ∈ lowerBounds (C a) := by
    rintro _ ⟨x, _, rfl⟩
    exact hH.nonneg x
  have le x a (h : m.names x a) : f a ≤ H x := by
    rw [show f a = sInf (C a) from ite_eq_left (m.stock x a h)]
    exact csInf_le ⟨0, nn a⟩ ⟨x, h, rfl⟩
  refine ⟨f, ⟨fun _ ha => ite_eq_right ha, ?_, ?_, ?_⟩, le⟩
  · intro a
    unfold f
    split
    · exact le_csInf (ne a ‹_›) (fun _ h => nn a h)
    · exact le_rfl
  · intro a ha
    obtain ⟨x, hx⟩ := m.total_stock a ha
    exact (le x a hx).trans (hH.le_phi x a hx)
  · intro t
    let pert (ε : ℝ) (a : Bundle V) := f a + ε
    let := Fintype.ofFinite t.I
    have lim : Tendsto (fun ε => t.budget (pert ε)) (𝓝[>] 0) (𝓝 (t.budget f)) := by
      simp only [Law.Ticket.budget, finsum_eq_sum_of_fintype]
      have conv a : Tendsto (fun ε => pert ε a) (𝓝[>] 0) (𝓝 (f a)) := by
        have id0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa [pert] using id0.const_add (f a)
      exact ((tendsto_finsetSum _ (fun _ _ => conv _)).add_const _).sub_const _
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have approx i : ∃ x, m.names x (t.u i) ∧ H x ≤ pert ε (t.u i) := by
      have lt : sInf (C (t.u i)) < pert ε (t.u i) := by
        simpa [pert, f, t.generated] using (show 0 < ε from hε)
      obtain ⟨_, ⟨x, hx, rfl⟩, lt'⟩ := exists_lt_of_csInf_lt (ne _ (t.generated i)) lt
      exact ⟨x, hx, lt'.le⟩
    choose x hx cost using approx
    refine (hH.budget t x hx).trans ?_
    simp only [Law.Ticket.budget, finsum_eq_sum_of_fintype]
    exact sub_le_sub_right (add_le_add (Finset.sum_le_sum (fun i _ => cost i)) le_rfl) _

variable [BudgetPrinciple special]

private lemma to_names {h} (hh : l.MinimalHeight h) :
    ∃ H, m.Feasible l H ∧ m.Agree h H := by
  have le x a b (ha : m.names x a) (hb : m.names x b) : h a ≤ h b :=
    BudgetPrinciple.behavior l hh a b (m.stock x a ha) (m.stock x b hb)
      (m.reproduced x a b ha hb)
  choose a ha using m.total_name
  have ag : ∀ x b, m.names x b → h b = h (a x) :=
    fun x b hb => le_antisymm (le x b _ hb (ha x)) (le x _ b (ha x) hb)
  refine ⟨fun x => h (a x), ⟨fun x => hh.1.nonneg _, ?_, ?_⟩, ag⟩
  · intro x b hb
    rw [← ag x b hb]
    exact hh.1.le_phi b (m.stock x b hb)
  · intro t x hx
    rw [← finsum_congr (fun i => ag _ _ (hx i))]
    exact hh.1.budget_nonneg t

/-- Exact correspondence of minimal heights, with values agreeing under naming.
Note that agreement determines values in both directions, since naming is
total both ways (and heights extended to nonstocks by zero).
-/
theorem correspondence (l : Law special) :
    (∀ H, m.MinimalHeight l H → ∃ h, l.MinimalHeight h ∧ m.Agree h H) ∧
    (∀ h, l.MinimalHeight h → ∃ H, m.MinimalHeight l H ∧ m.Agree h H) := by
  constructor
  · intro H hH
    obtain ⟨f, hf, fl⟩ := m.feasible_raw hH.1
    obtain ⟨h, hl, hh⟩ := BudgetPrinciple.descend l hf
    obtain ⟨G, hG, ag⟩ := m.to_names hh
    have le : G ≤ H := by
      intro x
      obtain ⟨a, ha⟩ := m.total_name x
      rw [← ag x a ha]
      exact (hl a).trans (fl x a ha)
    refine ⟨h, hh, ?_⟩
    rwa [← le.antisymm (hH.2 hG le)]
  · intro h hh
    obtain ⟨H, hH, ag⟩ := m.to_names hh
    refine ⟨H, ⟨hH, ?_⟩, ag⟩
    intro G hG le
    obtain ⟨f, hf, fl⟩ := m.feasible_raw hG
    have fh : f ≤ h := by
      intro a
      by_cases ha : Generated special a.file
      · obtain ⟨x, hx⟩ := m.total_stock a ha
        rw [ag x a hx]
        exact (fl x a hx).trans (le x)
      · rw [hf.zero a ha, hh.1.zero a ha]
    intro x
    obtain ⟨a, ha⟩ := m.total_name x
    rw [← ag x a ha]
    exact (hh.2 hf fh a).trans (fl x a ha)

end Naming

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
