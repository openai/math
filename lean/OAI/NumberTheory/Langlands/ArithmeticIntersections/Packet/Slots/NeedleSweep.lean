module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Sweep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forge.ForgeLaunch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.RiseAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaStitch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DeltaSymmetry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutInterchange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.Subaction

/-!
# Sweeps synthesized along stitches
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S}
variable {P Q R : Chart G ι} {F : MP G ι}
variable {W : Chart G ι → Cut S} {x y a : Cut S}
section
variable [Infinite ι]

open Forge

lemma Berth.launch (p : A.Berth P R F) :
    Launch (A.forge R F) (A.obj P) (A.obj (P.cut F)) {(P.cut F).wire}
      (A.stitch P R F) := by
  refine .of_iso (p.ready p.pos p.eqn) (p.link (p.cut F).ne.symm F)
    (A.sub_delta ..) ?_ p.stitchLaws.iso
  rw [A.delta_comm]
  exact (A.zRep_hi_delta ..).zCut_eq.symm

lemma Berth.stitch_slot (p : A.Berth P R F) (X) :
    (A.stitch P R F).image (p.upSlot X) ≤
      (A.obj (P.cut F)).ampSub (A.zObj 1 R) (A.slot (P.cut F) X) ⊓
      (A.obj R).ampSub (A.zObj 1 (P.cut F)) (A.slot R X) := by
  have l := p.stitch_slot_le p.ne p.pos p.eqn p.lt X
  rw [A.deltaSlot_eq,A.deltaSlot_eq] at l
  exact l.trans (inf_le_inf inf_le_right inf_le_right)

variable {ψ : Cut (zoom S 1)}

abbrev spear (A : Slots G ι S) (R : Chart G ι) (F : MP G ι)
    (ψ : Cut (zoom S 1)) (P : Chart G ι) : Cut (zoom S 1) :=
  (A.forge R F).shot (A.obj (P.cut F)) ψ (A.stitch P R F)

/-- Interchange synthesis with a passenger action. -/
lemma Act.synthesis (h : A.Act R P Q a) (s : Solution (A.forge R F) ψ) :
    A.deltaAct 1 P R Q a ≫ₖ (A.zObj 1 R).wk (A.zTab 1 R F) ψ (A.zObj 1 Q) ≤
      (A.zObj 1 R).wk (A.zTab 1 R F) ψ (A.zObj 1 P) ≫ₖ
      (A.obj P).ampRel (A.obj Q) (A.zTab 1 R F) a := by
  apply (Cut.seq_mono (h.subaction 1).le le_rfl).trans
  refine ((h.horiz.hom.map (zStd 1)).interchange s.hom (A.bare_zObj ..)
     (A.bare_zObj ..) (A.bare_zObj ..) (A.bare_zTab ..) ?_).le
  have d := (((h.mob.apart_obj h.dp).stdIvl (k := 1)).prod
     (((h.mob.apart_obj h.dr).stdIvl (k := 1)).prod (h.da.stdCut (k := 1)))).symm
  exact (apart_singleton.mpr (Chart.apart_right.mp d)).of_support (.singleton _)
    (((h.mob.supports_obj R).zStdI 1).prod ((h.mob.supports_zTab 1 R F).prod s.supports))

lemma spear_sweep (s : Solution (A.forge R F) ψ) :
    A.Sweep R F (A.spear R F ψ) where
  epic p := p.launch.epic s
  slot p X _ := p.launch.pass s (p.mds.has_slot ..) (p.mobile.supports_slot _ _)
    ((p.stitch_slot X).trans inf_le_left)
  natural p q ha d := by
    have h := p.toPort.act q.toPort ha d
    have b := p.mobile.tab 1 R F
    refine ((b.hom h).seq (q.launch.epic s).hom).eq_of_le
      ((p.launch.epic s).hom.seq (b.hom (h.res F))) ?_
    unfold Target.shot
    rw [← Cut.seq_assoc,h.stitch_left p.stitchLaws q.stitchLaws,
        Cut.seq_assoc,Cut.seq_assoc]
    exact Cut.seq_mono le_rfl ((h.res F).synthesis s)

end

lemma Berth.synthesize [Uncountable ι] [Replay S 1] [A.DetectionLaws]
    (p : A.Berth P R F) {ψ} (s : Forge.Solution (A.forge R F) ψ)
    (hx : (A.obj P).Has x) (dx : Apart x R)
    {v} (hv : (A.stitch P R F).image ((A.obj P).ampSub (A.zTab 1 R F) x) ≤
      (A.zObj 1 R).cyl (A.zObj 1 (P.cut F)) v)
    (kv : v ≤ ψ.ker) {X} (ks : (A.slot R X).map (zStd 1) ≤ ψ.ker) :
    ∃ a, A.Good P (P.cut F) a ∧ x ≤ a.ker ∧ A.slot P X ≤ a.ker := by
  have hy := p.mds.has_slot P X
  exact (spear_sweep s).kill p hx dx hy (p.mobile.apart_slot p.apart X).symm
    (p.launch.kill s (hx.ampSub _) kv hv)
    (p.launch.kill s (hy.ampSub _) ks ((p.stitch_slot X).trans inf_le_right))

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
