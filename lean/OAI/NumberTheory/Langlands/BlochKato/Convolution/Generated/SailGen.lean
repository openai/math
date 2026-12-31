module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.SlotCap
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Track

/-!
# Motif activation grammar
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Convolution.Generated

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} {S : Space}

variable {A : Slots G J S} {u : Set Wire} {P Q : Chart G J}

theorem batch {α : Type} {x y : α → Cut S}
    (h : ∀ i, Generated A u P Q ((A.obj P).lo ⊔ x i) ((A.obj Q).lo ⊔ y i))
    (s : Finset α) :
    Generated A u P Q ((A.obj P).lo ⊔ s.sup x) ((A.obj Q).lo ⊔ s.sup y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Generated.bot (A := A) (P := P) (Q := Q) (u := u))
  | @insert a _ _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    convert (h a).sup ih using 1 <;> rw [← sup_assoc (_ ⊔ _) _ _, sup_eq_left.mpr le_sup_left, sup_assoc]

theorem motif {M : Motif G (Cut S)} (b : M.Partition) (m : M.Based u)
    (A : Slots G J S) (P Q : Chart G J) (k : J) :
    Generated A u P Q (M.slot A k P) (M.slot A k Q) := by
  unfold Motif.slot Motif.eval
  apply batch
  intro i
  unfold Motif.Lane.eval
  rw [← sup_assoc, ← sup_assoc, sup_idem, sup_idem]
  apply batch
  intro j
  rw [sup_comm (A.obj P).lo, sup_comm (A.obj Q).lo]
  exact .slot _ _ ((b i).le_unit j) (m i j)

end Convolution.Generated
end OAI.NumberTheory.Langlands.BlochKato
