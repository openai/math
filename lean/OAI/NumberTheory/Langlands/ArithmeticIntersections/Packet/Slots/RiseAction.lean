module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaStitch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Rise

/-!
# The lifted action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable {F F' : MP G ι}

section
omit [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry]
lemma Port.apart (p : A.Port P R F) : Apart R P := Chart.apart_iff.mpr p.ne.symm

lemma Port.act (p : A.Port P R F) (q : A.Port Q R F') (ha : A.Horizontal P Q a) (d : Apart a R) :
    A.Act R P Q a :=
  ⟨p.toGenerated,ha,p.apart,q.apart,d.symm⟩

lemma Berth.width_pos (p : A.Berth P R F) : 0 < P.width := F.mass_nonneg.trans_lt p.lt

lemma Berth.act (p : A.Berth P R F) (q : A.Berth Q R F')
    (ha : A.Horizontal (P.cut F) (Q.cut F') a) (d : Apart a R) :
    A.Act R (P.cut F) (Q.cut F') a :=
  (p.cut F).act (q.cut F') ha d
end

lemma Port.thetaLaws (p : A.Port P Q F) (q : A.Port Q P F) : A.ThetaLaws P Q F :=
  p.toSeams.theta p.ne q.pos p.pos p.eqn q.eqn

variable [Infinite ι]

namespace Berth

variable (p : A.Berth P R F)
include p

lemma stitchLaws : A.StitchLaws P R F :=
  p.toSeams.stitch p.ne p.width_pos p.pos p.eqn p.lt

lemma stitch_pitch :
    A.stitch P R F ≫ₖ A.pitch 1 (P.cut F) R F =
    (A.obj P).ampRel (A.obj (P.cut F)) (A.zTab 1 R F) (A.proj P F) :=
  p.toGenerated.stitch_pitch p.apart p.stitchLaws

lemma rise_stitch (q : A.Berth Q R F')
    (ha : A.Horizontal (P.cut F) (Q.cut F') a) (d : Apart a R) :
    A.rise R P F Q F' a ≫ₖ A.stitch Q R F' =
      A.stitch P R F ≫ₖ A.deltaAct 1 (P.cut F) R (Q.cut F') a := by
  rw [rise,Cut.seq_assoc,Cut.seq_assoc,q.stitchLaws.iso.rev_seq_self,
    ((p.act q ha d).subaction 1).hom.rel.seq_ident]

end Berth

lemma riseLawsOf : A.RiseLaws where
  hom p q ha d := p.stitchLaws.iso.hom.seq
    (((p.act q ha d).subaction 1).hom.seq q.stitchLaws.iso.rev_hom)
  iso p q ha d := p.stitchLaws.iso.seq
    (((p.act q ha.horizontal d).iso 1 ha).seq q.stitchLaws.iso.rev)
  slot p q ha d X hx := by
    obtain ⟨hp,hq⟩ := lt_min_iff.mp hx
    unfold Port.upSlot Side.payload
    change (A.rise _ _ _ _ _ _).image ((A.obj _).ampSub (A.zTab _ _ _) _) ≤
      (A.obj _).ampSub (A.zTab _ _ _) _
    rw [rise,Cut.image_seq,p.stitchLaws.slot hp,Cut.image_seq]
    refine (Cut.image_mono le_rfl ((p.act q ha d).deltaSlot_le ..)).trans ?_
    rw [← q.stitchLaws.slot hq,q.stitchLaws.iso.rev_image_image
      ((p.mds.has_slot ..).ampSub _)]
  seq p q t ha da hb db := by
    conv_lhs => rhs; rw [rise]
    rw [← Cut.seq_assoc,p.rise_stitch q ha da,rise,
      (p.act q ha da).seq_deltaAct _ (q.act t hb db)]
    simp only [Cut.seq_assoc]
  proj p q ha d := by
    rw [← q.stitch_pitch,← Cut.seq_assoc,p.rise_stitch q ha d,Cut.seq_assoc,
      (p.act q ha d).pitch_left,← Cut.seq_assoc,p.stitch_pitch]

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
