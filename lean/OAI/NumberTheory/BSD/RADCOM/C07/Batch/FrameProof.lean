module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Frame
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push

/-!
# Frame law

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul
set_option linter.unusedSectionVars false

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}
  [VMark.JointTheory]

private theorem frame (h : k.Active L D) : k.Frame L D := by
  let v := W.vertex P (.slot L.B L.w)
  have vp := h.ready.pd
  have j := h.ready.jointLaw h.plays.apart
  have sub : L.fieldDom D ⊆ (L.v.joint (legs D)).dom := by
    rw [j.joint_pd.dom]
    exact dpHull_subset
  have ff : (L.fieldRF D).Fine :=
    ⟨j.joint_pd.toEx.over sub (tail_domain ..), j.joint_pd.toLinear.over sub,
      ⟨_, tail_self h.plays.field_dp⟩⟩
  obtain ⟨bf,prod⟩ := VMark.JointTheory.action ff
    (k.tests.fine h.plays.compatible.batch)
    (by rw [k.tests.supp h.plays.compatible.batch]; exact h.plays.fresh.disjoint)
  exact {
    vertical := ⟨vp.toEx.pushT v, vp.toLinear.pushT v, vp.supp, vp.dom⟩
    slot := j.slot_pd _ _
    joint := (j.slot_product _ _).toJoint
    field := ⟨ff.toEx.pushT v, ff.toLinear.pushT v, ff.nonempty⟩
    bench := ⟨bf.toEx.pushT v, bf.toLinear.pushT v, bf.nonempty⟩
    product := prod.push v W.NIncl (W.ob_vertex_star P _) (W.arr_vertex_star P _)
  }

theorem frameLaw : FrameLaw where
  get := frame

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
