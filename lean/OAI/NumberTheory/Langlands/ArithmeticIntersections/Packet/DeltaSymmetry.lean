module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaKnee
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.HorizontalSmul

/-!
# Symmetries of the seam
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
variable (A : Slots G ι S) (k : ℕ) (P Q R : Chart G ι)

omit [Zoom] in
lemma bandObj_comm (i) : A.bandObj P Q i = A.bandObj Q P i := by
  unfold bandObj
  rw [← A.tri_dual Q, (lens G).symm, A.box_comm]

lemma delta_comm : A.delta k P Q = A.delta k Q P := by
  unfold delta
  rw [A.box_comm]
  simp_rw [← A.tri_dual Q P, (lens G).symm]

variable {A P Q}

lemma Fold.symm {X x} (h : A.Fold P Q X x) : A.Fold Q P X x := by
  obtain ⟨Y,Z,Y₀,Z₀,hy,hz,rfl,h⟩ := h
  refine ⟨Z,Y,Z₀,Y₀,hz,hy,add_comm ..,?_⟩
  simp_rw [← A.kernel_dual P Q, (lens G).symm]
  exact h

lemma Seams.deltaSlot_comm (h : A.Seams) (d : P.wire ≠ Q.wire)
    {X : MP G ι} (hp : X.mass < P.width) (hq : X.mass < Q.width) :
    A.deltaSlot 1 P Q X = A.deltaSlot 1 Q P X :=
  Fold.uniq h d (X.mass_nonneg.trans_lt hp) (X.mass_nonneg.trans_lt hq)
    (h.mds.fold_deltaSlot (X.mass_nonneg.trans_lt hq) hp)
    (h.mds.fold_deltaSlot (X.mass_nonneg.trans_lt hp) hq).symm

namespace Mobile

variable (m : A.Mobile) (g : Sym) (P Q)
include m

omit [Zoom] in
lemma smul_bandObj (i) : g • A.bandObj P Q i = A.bandObj (g • P) (g • Q) i := by
  rw [bandObj,Ivl.smul_sub,m.smul_box,m.smul_tri]; rfl

lemma smul_delta : g • A.delta k P Q = A.delta k (g • P) (g • Q) := by
  have h := (A.zRep_delta k P Q).smul g
  simp only [m.smul_bandObj] at h
  exact h.uniq (A.zRep_delta ..)

lemma smul_deltaSlot (X) :
    g • A.deltaSlot k P Q X = A.deltaSlot k (g • P) (g • Q) X := by
  rw [deltaSlot_eq,deltaSlot_eq,Cut.smul_inf,Ivl.smul_ampSub,m.smul_obj,m.smul_slot]
  simp only [zObj,Ivl.smul_zStd,m.smul_obj,← Ivl.smul_hi,m.smul_delta]

lemma smul_deltaAct (a) :
    g • A.deltaAct k P Q R a = A.deltaAct k (g • P) (g • Q) (g • R) (g • a) := by
  simp only [deltaAct,Cut.smul_seq,Cut.smul_ident,m.smul_delta,Ivl.smul_ampRel,
    zObj,Ivl.smul_zStd,m.smul_obj]

lemma smul_clip (F) : g • A.clip k P Q F = A.clip k (g • P) (g • Q) F := by
  rw [clip,m.smul_deltaAct,m.smul_proj]; rfl

lemma smul_pitch (F) : g • A.pitch k P Q F = A.pitch k (g • P) (g • Q) F := by
  simp only [pitch,Cut.smul_seq,Cut.smul_ident,m.smul_delta,Cut.smul_wk,m.smul_zTab,
    zObj,Ivl.smul_zStd,m.smul_obj]

lemma smul_stitch (F) : g • A.stitch P Q F = A.stitch (g • P) (g • Q) F := by
  rw [stitch,Cut.smul_seq,Cut.smul_rev,m.smul_pitch,m.smul_clip]; rfl

lemma smul_theta (F) : g • A.theta P Q F = A.theta (g • P) (g • Q) F := by
  rw [theta,Cut.smul_seq,Cut.smul_rev,m.smul_pitch,m.smul_pitch]; rfl

end Mobile
end Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S}
variable (m : A.Mobile) (k : ℕ) {P Q R : Chart G ι} {a : Cut S}
include m

namespace Supports

variable {s : Set Wire} (p : Supports s P) (q : Supports s Q)
include p q

lemma delta : Supports s (A.delta k P Q) :=
  fun g hg => by rw [m.smul_delta, p g hg, q g hg]

lemma deltaSlot (F) : Supports s (A.deltaSlot k P Q F) :=
  fun g hg => by rw [m.smul_deltaSlot, p g hg, q g hg]

lemma pitch (F) : Supports s (A.pitch k P Q F) :=
  fun g hg => by rw [m.smul_pitch, p g hg, q g hg]

lemma clip (F) : Supports s (A.clip k P Q F) :=
  fun g hg => by rw [m.smul_clip, p g hg, q g hg]

lemma stitch (F) : Supports s (A.stitch P Q F) :=
  fun g hg => by rw [m.smul_stitch, p g hg, q g hg]

lemma theta (F) : Supports s (A.theta P Q F) :=
  fun g hg => by rw [m.smul_theta, p g hg, q g hg]

end Supports

namespace Apart

variable {α : Type*} [MulAction Sym α] {v : α} (p : Apart v P) (q : Apart v Q)
include p q

lemma delta : Apart v (A.delta k P Q) :=
  (p.prod q).mono (fun _ _ h => (supports_prod.mp h).1.delta m _ (supports_prod.mp h).2)

lemma deltaSlot (F) : Apart v (A.deltaSlot k P Q F) :=
  (p.prod q).mono (fun _ _ h => (supports_prod.mp h).1.deltaSlot m _ (supports_prod.mp h).2 _)

lemma pitch (F) : Apart v (A.pitch k P Q F) :=
  (p.prod q).mono (fun _ _ h => (supports_prod.mp h).1.pitch m _ (supports_prod.mp h).2 _)

lemma clip (F) : Apart v (A.clip k P Q F) :=
  (p.prod q).mono (fun _ _ h => (supports_prod.mp h).1.clip m _ (supports_prod.mp h).2 _)

lemma stitch (F) : Apart v (A.stitch P Q F) :=
  (p.prod q).mono (fun _ _ h => (supports_prod.mp h).1.stitch m (supports_prod.mp h).2 _)

lemma theta (F) : Apart v (A.theta P Q F) :=
  (p.prod q).mono (fun _ _ h => (supports_prod.mp h).1.theta m (supports_prod.mp h).2 _)

end Apart

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
