module

public import OAI.NumberTheory.Langlands.BlochKato.TriangleTinder
public import OAI.NumberTheory.Langlands.BlochKato.Motif.Eval

/-!
# Motif Tinder (D6)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent.Tinder

open ArithmeticIntersections.Packet _root_.Filter
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {J : Type} {S : Space} (A : Slots G J S) (k : J) (P : Pack)
variable {A k P}

theorem finset_sup {ι : Type*} (m : A.Mobile) (s : Finset ι) {V U : ι → Cut S}
    (h : ∀ i ∈ s, Tinder A k P (V i) (U i)) :
    Tinder A k P (s.sup V) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bot
  | @insert i s e ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact sup m (h _ (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem carry (U : Cut S) (a : Apart U P.wire) :
    Tinder A k P ((A.obj P.chart).hi ⊗ᵤ U) U := by
  refine of a (.of_forall fun t => ?_)
  rw [Cut.tensor_comm, ← Slots.slot_chart]
  exact Cut.tensor_mono (A.slot_le ..) le_rfl


theorem motif [T2Space G] [SecondCountableTopology G]
    (m : A.Mobile) (h : A.MDS)
    (M : Motif G (Cut S)) (fits : M.Fits) (part : M.Partition)
    (a : ∀ i j, Apart ((M.lane i).mark j) P.wire)
    (Q : Chart G J) (d : P.wire ≠ Q.wire)
    (H : Cut S) (e : Apart H P.wire) :
    Tinder A k P (M.square A P.chart Q H) (M.slot A k Q ⊔ H) := by
  refine sup m ?_ (carry H e)
  have base : Tinder A k P (A.box P.chart Q).lo (A.obj Q).lo :=
    (carry _ ((m.apart_obj (Chart.apart_right.mpr
      (apart_wire_wire.mpr d))).loK.symm)).mono le_sup_right
  unfold Motif.tri Motif.slot Motif.eval Motif.Lane.eval
  refine sup m base (finset_sup m _ (fun i _ => sup m base (finset_sup m _ ?_)))
  intro j _
  have l := fits.lanes i
  exact (triangle _ (l.compact.of_le (l.age_nonneg j) (l.age_le j)) h m Q d).badge
    ((part i).cover ▸ Finset.le_sup (Finset.mem_univ j))
    (a i j) (Inset.pack_direct d).symm (Cut.le_axis.mp (A.slot_le ..))

end Descent.Tinder
end OAI.NumberTheory.Langlands.BlochKato
