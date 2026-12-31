module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Clear
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Grammar
import OAI.NumberTheory.Langlands.CutLimit

/-!
# Cropping generated slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Convolution.Generated

open ArithmeticIntersections.Packet
open scoped Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {S : Space}

variable {A : Slots G ℝ S} (h : A.Seams)
  {u : Set Wire} {P : Chart G ℝ} {x y : Cut S}
include h

theorem crop_le {f} (g : Generated A u P (P.cut f) x y) : x ≤ y := by
  have b : (A.obj P).lo ≤ (A.obj (P.cut f)).lo := (h.mds.has_slot P f).1
  induction g with
  | atom D E => exact sup_le_sup (Cut.tensor_mono
      (le_sup_left.trans (D.le_cut h.mds P f)) le_rfl) b
  | slot t E =>
    apply sup_le_sup _ b
    rw [Slots.slot_cut]
    exact Cut.tensor_mono (h.mds.slot_mono P le_add_self) le_rfl
  | bot => exact b
  | sup _ _ a b => exact sup_le_sup a b
  | inf _ _ a b => exact inf_le_inf a b
  | @span _ _ y m a =>
    have r : BddAbove (Set.range y) :=
      ⟨_, Set.forall_mem_range.mpr fun j => ((m j).snd h).has.2⟩
    exact sup_le_sup (Cut.span_le fun j => (a j).trans (Cut.le_span r j)) b

theorem crop_eq {i : ℝ} {f : Profile G}
    (g : Generated A u P (P.cut (.single i f)) x y)
    (size : (A.obj P).size x = (A.obj (P.cut (.single i f))).size y)
    {D : A.Divisor} (clear : Motif.ClearOf D i)
    (le : x ≤ D P) (sm : D.deg + f.mass < P.width) :
    y = x ⊔ A.slot P (.single i f) := by
  symm
  apply Ivl.eq_of_le_of_size_ge (I := A.obj (P.cut (.single i f)))
  · exact sup_le (g.crop_le h) (g.snd h).has.1
  rw [Motif.size_crop, size, le_sub_self_iff]
  exact (A.obj P).size_mono (inf_le_inf le le_rfl) |>.trans (by rw [clear P f sm, Ivl.size_lo])

end Convolution.Generated
end OAI.NumberTheory.Langlands.BlochKato
