module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic

/-!
# Clear crops and slot sizes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Motif

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} {S : Space}

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma size_crop (A : Slots G J S) (P : Chart G J) (f : MP G J) (x : Cut S) :
    (A.obj (P.cut f)).size (x ⊔ A.slot P f) =
      (A.obj P).size x - (A.obj P).size (x ⊓ A.slot P f) := by
  rw [Ivl.size_change _ (A.obj P), Slots.lo_cut]
  linarith [(A.obj P).size_sup_add_size_inf x (A.slot P f)]

variable {A : Slots G J S} (h : A.MDS)
include h

lemma clear_of_onto {D : A.Divisor} {i} (d : D.Onto i) : ClearOf D i := by
  intro P f k
  have b : D.deg ≤ P.width := by linarith [f.mass_nonneg]
  have b' : D.deg ≤ (P.cut (.single i f)).width := by
    simp; linarith
  have e := size_crop A P (.single i f) (D P)
  rw [← Slots.Divisor.cut_of_onto h d, D.size h, D.size h,
    min_eq_left (le_max_of_le_left b'), min_eq_left (le_max_of_le_left b)] at e
  have t := ((D.has P).inf (h.has_slot P (.single i f))).1
  symm
  exact Ivl.eq_of_le_of_size_ge (I := A.obj P) t (by rw [Ivl.size_lo]; linarith)

end Motif
end OAI.NumberTheory.Langlands.BlochKato
