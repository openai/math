module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Eval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutPocket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.Analysis.Langlands.Age.Support

/-!
# Motif activation bounded by the scalar cap-slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Motif

open Analysis.Langlands

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} {S : Space}

section

variable {L : Type} {M : Motif G L}

lemma Fits.cap_nonneg (h : M.Fits) : 0 ≤ M.cap :=
  Finset.sum_nonneg fun _ _ => (h.lanes _).nonneg

lemma Fits.cap_compact (h : M.Fits) : M.cap.Compact := by
  unfold Motif.cap
  exact Finset.sum_induction _ _ (fun _ _ => Age.Compact.add) Age.Compact.zero (fun i _ => (h.lanes i).compact)

lemma Fits.cap_le (h : M.Fits) (i) : (M.lane i).cap ≤ M.cap :=
  Finset.single_le_sum (f := fun i => (M.lane i).cap)
    (fun j _ => (h.lanes j).nonneg) (Finset.mem_univ i)

lemma Fits.age_le (h : M.Fits) (i j) : (M.lane i).f j ≤ M.cap :=
  ((h.lanes i).age_le j).trans (h.cap_le i)

lemma Fits.age_compact (h : M.Fits) (i j) : ((M.lane i).f j).Compact :=
  (h.cap_compact).of_le ((h.lanes i).age_nonneg j) (h.age_le i j)

end

lemma Lane.Partition.le_unit {l : Lane G (Cut S)} (h : l.Partition) (i) :
    l.mark i ≤ Cut.unit := by
  rw [← h.cover]; exact Finset.le_sup (f := l.mark) (Finset.mem_univ i)

variable (M : Motif G (Cut S))

lemma eval_le_iff (b : Cut S) (f : Age G → Cut S) (x : Cut S) :
    M.eval b f ≤ x ↔ b ≤ x ∧ ∀ i j, f ((M.lane i).f j) ⊗ᵤ (M.lane i).mark j ≤ x := by
  simp [eval, Lane.eval, Finset.sup_le_iff]
  grind

variable (A : Slots G J S) (k : J) (P : Chart G J)

lemma slot_le_iff (x) :
    M.slot A k P ≤ x ↔ (A.obj P).lo ≤ x ∧ ∀ i j,
      A.slot P (.single k ((M.lane i).f j).toProfile) ⊗ᵤ (M.lane i).mark j ≤ x :=
  M.eval_le_iff ..

variable {M A} (h : A.MDS) (a : M.Fits) (b : M.Partition)
include h a b

lemma slot_le_cap :
    M.slot A k P ≤ A.slot P (.single k M.cap.toProfile) := by
  rw [slot_le_iff]
  refine ⟨(h.has_slot ..).1, fun i j => ?_⟩
  calc
    _ ≤ _ := Cut.tensor_le_of_le_unit ((b i).le_unit j) _
    _ ≤ _ := h.slot_mono P (Finsupp.single_le_single.mpr
      (Age.toProfile_mono (a.age_compact i j) a.cap_compact (a.age_le i j)))

lemma has_slot : (A.obj P).Has (M.slot A k P) :=
  ⟨le_sup_left, (slot_le_cap k P h a b).trans (h.has_slot ..).2⟩

end Motif
end OAI.NumberTheory.Langlands.BlochKato
