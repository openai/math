module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.QDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

/-!
# Frame consequences for binary splits of a zone
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open _root_.CategoryTheory CategoryTheory Limits P2 P3 SharedCat LegTwist
open scoped Cut

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

section Rule
variable {a b c : Cut (SBase p I)}

-- Cf. killed_frameRule in OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinCrown

lemma regular_rule (x : Wrd I) (h : FrameRule a b c) :
    QSlot.Regular (S.X x) [plainCut a, plainCut b] :=
  (S.isPMat x).toIsSheaf.regular ((S.sliceFrame x).sliced.clean_guard h)

lemma killed_rule (h : FrameRule a b c) :
    S.Killed [plainCut a,plainCut b] (plainCut c) :=
  fun x => (S.isPMat x).toIsSheaf.killed_qslot
    (S.regular_rule x h) ((S.sliceFrame x).sliced.guarded h).2

end Rule

section Pair
variable {i j : I} {e f : Cut Seam} {q r : Cut Pole}

lemma regular_edge_pair (x : Wrd I) (hne : i ≠ j)
    (he : edge e.val) (hf : edge f.val) (ha : apart e.val f.val) :
    QSlot.Regular (S.X x) [edgeCut i j e, edgeCut i j f] :=
  let ⟨_,ht⟩ := RefinesPole.exists_costEdges (RefinedPole p) he hf ha
  S.regular_rule x (.costEdges hne he hf ha ht)

omit [Finite I] [LinearOrder I] in
lemma ordPin_base (p : Nat.Primes) (i : I) (q : Cut Pole) :
    STw.ordPin p i q = plainCut (unaryCut i ((TMap.ofHom (ordinary _)).cut q)) := rfl

lemma killed_edge_pair (hne : i ≠ j)
    (he : edge e.val) (hf : edge f.val) (ha : apart e.val f.val)
    (ht : costEdges e.val f.val q.val) :
    S.Killed [edgeCut i j e, edgeCut i j f] (STw.ordPin p j q) := by
  rw [ordPin_base]
  exact S.killed_rule (.costEdges hne he hf ha ⟨q.val, rfl, (Seam.costEdges_pole ..).mp ht⟩)

lemma acyclic_ordPin_pair (x : Wrd I) (i : I) (ha : apart q.val r.val) :
    SlotAcyclic (RΓ (S.X x)) [STw.ordPin p i q, STw.ordPin p i r] := by
  rw [STw.ordPin_apply, STw.ordPin_apply]
  exact (S.sliceFrame x).sliced.cr i (RefinesPole.apart_ordinary ha)

end Pair

lemma iso_inc_of_acyclic (x : Wrd I) {a b : Cut (STw p I)} {ps}
    (ha : SlotAcyclic (RΓ (S.X x)) [a,b]) (hk : S.Killed ps a) :
    ∀ t, IsIso (QSlot.inc (S.slot x ps) b t) := by
  have h : S.Restr [a] ps := by simpa
  exact (h x).iso_inc ((QSlot.regular_singleton.mpr (S.reg x a)).iso_of_mem
    (S.isPMat x).toIsSheaf (by simp) ha)

lemma reg_of_acyclic (x : Wrd I) {a b : Cut (STw p I)} {ps}
    (ha : SlotAcyclic (RΓ (S.X x)) [a,b]) (hk : S.Killed ps a) :
    QSlot.Reg (S.slot x ps) b :=
  fun t => by have := S.iso_inc_of_acyclic x ha hk t; infer_instance

lemma isZero_slot (x : Wrd I) {ps} (h : S.Killed ps 0) :
    IsZero (S.slot x ps) :=
  QSlot.isZero_of_killed_zero (h x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
