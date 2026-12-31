module

public import OAI.MeasureTheory.Langlands.HaarProb

/-!
# Haar probability on a finite discrete group
-/

@[expose] public section

noncomputable section

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Set

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem haarProb_real_singleton (g : G) : (haarProb G).real {g} = (Nat.card G : ℝ)⁻¹ := by
  let := Fintype.ofFinite G
  have h x : (haarProb G).real {x} = (haarProb G).real {g} := by
    rw [measureReal_def, haar_singleton, measureReal_def, haar_singleton _ g]
  have hc : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [Nat.card_eq_fintype_card, ← one_div, eq_div_iff hc.ne', mul_comm]
  calc
    _ = ∑ _x : G, (haarProb G).real {g} := by simp
    _ = ∑ x : G, (haarProb G).real {x} := Finset.sum_congr rfl fun x _ => (h x).symm
    _ = 1 := by simp

theorem haarProb_real (s : Set G) : (haarProb G).real s = s.ncard / Nat.card G := by
  let hs := s.toFinite
  rw [← hs.coe_toFinset, ncard_coe_finset, ← sum_measureReal_singleton]
  simp [haarProb_real_singleton, div_eq_mul_inv]

end OAI.MeasureTheory.Langlands

