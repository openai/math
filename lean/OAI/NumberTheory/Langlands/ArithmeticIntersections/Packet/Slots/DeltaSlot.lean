module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaStitch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall

/-!
# Seam slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S}
variable {P Q : Chart G ι} {F X Y : MP G ι}

lemma Generated.deltaSlot_inf (h : A.Generated) (k : ℕ) (d : Apart Q P)
    (hx : (X ⊔ Y).mass ≤ P.width) :
    A.deltaSlot k P Q (X ⊓ Y) = A.deltaSlot k P Q X ⊓ A.deltaSlot k P Q Y := by
  let w := h.mobile.coat k Q
  have dx (Z) := w.apart (h.mobile.apart_slot d Z)
  simp only [A.deltaSlot_eq]
  rw [h.mds.slot_inf _ hx,(w.ok h.mobile d).ampSub_inf
    (h.mds.has_slot ..) (h.mds.has_slot ..) (dx _) (dx _)]
  rw [← inf_inf_inf_comm, inf_idem]

namespace Seams

variable (h : A.Seams) (d : P.wire ≠ Q.wire) (hq : 0 < Q.width)
include h d hq

lemma ker_pitch (e : F.mass = Q.width) (l : F.mass < P.width) :
    (A.pitch 1 P Q F).ker = A.deltaSlot 1 P Q F :=
  let hp := F.mass_nonneg.trans_lt l
  Fold.uniq h d hp hq (h.mds.fold_ker_pitch hp hq e) (h.mds.fold_deltaSlot hq l)

lemma pitch_deltaSlot (e : F.mass = Q.width) (r : Disjoint X F)
    (l : X.mass + F.mass < P.width) :
    (A.pitch 1 P Q F).image (A.deltaSlot 1 P Q X) =
      (A.obj P).ampSub (A.zTab 1 Q F) (A.slot P X) := by
  have dx := Chart.apart_iff.mpr d.symm
  have hx : X.mass < P.width := by linarith
  have hf : F.mass < P.width := by linarith [X.mass_nonneg]
  have hp := F.mass_nonneg.trans_lt hf
  have ha := h.mds.hom_pitch P Q 1 F
  apply Ivl.eq_of_le_of_size_ge (I := (A.obj P).amp (A.zTab 1 Q F))
  · rw [ha.image_le_iff (A.has_deltaSlot ..) ((h.mds.has_slot ..).ampSub _)]
    exact Fold.mono h d hp hq (h.mds.fold_deltaSlot hq hx) (h.mds.fold_pitch hq e hx)
      le_add_self
  · let w := h.mobile.tab 1 Q F
    have l' : (X ⊔ F).mass ≤ P.width :=
      (MP.mass_sup_le_add ..).trans l.le
    rw [ha.size_image (A.has_deltaSlot ..),h.ker_pitch d hq e hf,
      ← h.deltaSlot_inf _ dx l', r.eq_bot,bot_eq_zero,h.mds.deltaSlot_zero,Ivl.size_lo,sub_zero,
      h.size_deltaSlot d hq hx,
      (w.ok h.mobile dx).size (h.mds.has_slot ..) (w.apart (h.mobile.apart_slot dx _)),
      h.mds.rk_zTab _ _ hq e,h.mds.size_slot]
    simp [hx.le,hp.le,ZRank.lead_apply]

lemma fill_deltaSlot (e : F.mass = Q.width) (r : Disjoint X F)
    (l : X.mass + F.mass < P.width) :
    A.deltaSlot 1 P Q X ⊔ ((A.obj P).amp (A.zTab 1 Q F)).lo =
      (A.obj P).ampSub (A.zTab 1 Q F) (A.slot P X) := by
  rw [← h.pitch_deltaSlot d hq e r l,h.mds.pitch_eq,
    (h.mds.fwd_pitch ..).image_step (A.has_deltaSlot ..)]

lemma stitch_slot_le [Infinite ι] (e : F.mass = Q.width) (l : F.mass < P.width) (X) :
    (A.stitch P Q F).image ((A.obj P).ampSub (A.zTab 1 Q F) (A.slot P X)) ≤
      A.deltaSlot 1 (P.cut F) Q X ⊓ A.deltaSlot 1 Q (P.cut F) X := by
  have w := h.stitch d (F.mass_nonneg.trans_lt l) hq e l
  have hp : 0 < (P.cut F).width := by rw [Chart.width_cut]; linarith
  let u := h.mobile.tab 1 Q F
  have d' : (P.cut F).wire ≠ Q.wire := d
  have dx (Z) := u.apart (h.mobile.apart_slot (Chart.apart_iff.mpr d.symm) Z)
  let z := A.deltaSlot 1 (P.cut F) Q X ⊓ A.deltaSlot 1 Q (P.cut F) X
  refine MP.single_induction_le (lt_min hp hq) X (P := fun Y =>
    (A.stitch P Q F).image ((A.obj P).ampSub (A.zTab 1 Q F) (A.slot P Y)) ≤ z) ?_ ?_
  · intro Y Z _ _ hy hz
    rw [h.mds.slot_sup,Ivl.ampSub_sup _ u.bare (dx _) (dx _),
      w.iso.hom.image_sup ((h.mds.has_slot ..).ampSub _)]
    exact sup_le hy hz
  intro i f hx hf
  rw [← MP.mass_single i] at hf
  obtain ⟨a,b⟩ := lt_min_iff.mp hf
  rw [w.slot a]
  refine le_inf (h.mds.deltaSlot_mono _ _ _ hx) ?_
  rw [h.deltaSlot_comm d' a b]
  exact h.mds.deltaSlot_mono _ _ _ hx

end Seams
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
