module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Arm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaSlot

/-!
# Stitch ferries triangles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

open Langlands

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}

variable [Zoom] {B C : Ivl (zoom S 1)}

structure Prism (A : Slots G ι S) (P R : Chart G ι) (F : MP G ι) :
    Prop extends A.Seams where
  pr : Apart P R
  pos : 0 < R.width
  mass : F.mass = R.width
  room : F.mass < P.width

namespace Prism

variable (h : A.Prism P R F)
include h

omit [Zoom] in
lemma dif : P.wire ≠ R.wire := Chart.apart_iff.mp h.pr

lemma tabP : Apart (A.zTab 1 R F) P := (h.mobile.tab ..).apart h.pr.symm

lemma cutR : Apart (A.zObj 1 (P.cut F)) R :=
  (h.mobile.dzo ((Chart.cut_apart F).mpr h.pr).symm).symm

variable (pq : Apart P Q) (rq : Apart R Q)

include pq rq in
lemma before : A.Arm P Q (A.zTab 1 R F) :=
  ⟨h.toGenerated, pq, h.tabP, (h.mobile.tab ..).apart rq, A.bare_zTab ..⟩

include pq rq in
lemma after : A.Arm R Q (A.zObj 1 (P.cut F)) :=
  ⟨h.toGenerated, rq, h.cutR, (h.mobile.dzo ((Chart.cut_apart F).mpr pq).symm).symm, A.bare_zObj ..⟩

variable [T2Space G] [SecondCountableTopology G] [ZoomGeometry] [Infinite ι]

lemma laws : A.StitchLaws P R F :=
  h.toSeams.stitch h.dif ((h.pos.trans_eq h.mass.symm).trans h.room) h.pos h.mass h.room

lemma hom : (A.stitch P R F).Hom (A.wing P (A.zTab 1 R F))
    (A.wing R (A.zObj 1 (P.cut F))) := by
  have g := h.laws.iso.hom
  have := g.seq (A.sub_delta ..).incl
  rwa [g.rel.seq_ident, Ivl.amp, Ivl.amp,
    Ivl.tensor_comm _ (A.zObj 1 R)] at this

include pq rq in
lemma ferry : A.Ferry Q P (A.zTab 1 R F) R (A.zObj 1 (P.cut F)) (A.stitch P R F) := by
  refine Ferry.of_slot (h.before pq rq) (h.after pq rq)
    (h.mds.rk_zTab _ _ h.pos h.mass)
    (Apart.stitch h.mobile pq.symm rq.symm _) h.hom (fun X => ?_)
  refine le_trans ((h.toSeams.stitch_slot_le h.dif h.pos h.mass h.room X).trans inf_le_right) ?_
  rw [deltaSlot_eq]
  exact inf_le_right

end Prism
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
