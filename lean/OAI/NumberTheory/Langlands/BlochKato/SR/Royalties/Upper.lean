module

public import OAI.NumberTheory.Langlands.BlochKato.Order
public import OAI.NumberTheory.Langlands.BlochKato.SR.Royalties

/-!
# Assembling the rational upper bound

The book with all ticket rights on its fixed spectrum gives the
bound by that spectrum's atom (`Closing`).
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

variable [PeriodRings] [LocalWDData]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.HasLoc K]

theorem Royalties.upper [AnalyticOrders] (r : Royalties K)
    (close : Closing) : UpperRat := by
  intro p _ V ι g s w m c ext li
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using (g.normalization ι).central_nonneg w
  obtain ⟨pos, nn, _, R, atom, ⟨A, complete, book⟩, _⟩ := r g s w hm c ext li
  let : NeZero V.dim := ⟨pos.ne'⟩
  have pos' : (0 : ℝ) < V.dim := by exact_mod_cast pos
  exact_mod_cast (div_le_div_iff_of_pos_right pos').mp
    (close R _ _ nn atom A complete book)

end OAI.NumberTheory.Langlands.BlochKato.SR
