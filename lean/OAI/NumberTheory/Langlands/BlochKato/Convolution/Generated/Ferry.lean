module

public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Grammar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalFresh
import OAI.NumberTheory.Langlands.BlochKato.Inset.InsetMap

/-!
# Generated grammar travels through a horizontal isomorphism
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

variable {A : Slots G ℝ S} {u : Set Wire} {P Q : Chart G ℝ} {R x y : Cut S}
  (h : A.Seams) (l : Local u)
  (i : A.HIso P Q R) (d : Apart u R)
include h l i d

theorem low (p : Apart u P) (g : Generated A u P Q x y) : y ≤ R.image x := by
  have b := i.horizontal.hom.image_lo.ge
  induction g with
  | atom D E e s =>
    have z := D.apart p
    exact Inset.image_badge_low e (d.symm.of_support l s).symm
      (z.symm.of_support l s).symm _ _ b (D.image h.mds i).ge
  | slot f E e s =>
    have z := h.mobile.apart_slot p f
    exact Inset.image_badge_low e (d.symm.of_support l s).symm
      (z.symm.of_support l s).symm _ _ b (i.slot f).ge
  | bot => exact b
  | sup _ _ a b =>
    exact sup_le (a.trans (Cut.image_mono_right le_sup_left)) (b.trans (Cut.image_mono_right le_sup_right))
  | inf m _ a b =>
    rw [i.iso.image_inf (m.fst h).has]
    exact inf_le_inf a b
  | @span _ x _ m a =>
    have r : BddAbove (Set.range x) :=
      ⟨_, Set.forall_mem_range.mpr fun j => ((m j).fst h).has.2⟩
    exact sup_le (Cut.span_le fun j => (a j).trans (Cut.image_mono_right
      ((Cut.le_span r j).trans le_sup_left))) (b.trans (Cut.image_mono_right le_sup_right))

theorem ferry (p : Apart u P) (q : Apart u Q) (g : Generated A u P Q x y) :
    R.image x = y :=
  le_antisymm ((Cut.image_mono_right (low h l i.rev d.revK q g.symm)).trans
    (i.iso.image_rev_image (g.snd h).has).le)
    (low h l i d p g)

end Convolution.Generated
end OAI.NumberTheory.Langlands.BlochKato
