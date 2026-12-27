module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WeaveHas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft.WeftAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# The underlying pure product

In clear glass, before applying the weave, we have a pure stack,
whose point comparison is compatible with the pure stacks on sensors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {L M : W.Limb}

namespace Weft
variable {x : W.α → Wrd L.I} {y : W.α → Wrd M.I} {z : W.α → Wrd W.I}
variable (w : Weft L M x y z)

/-- Underlying comparison before reordering. -/
abbrev core := pure w.apart w.left w.right

lemma stack_pure (h : L.Apart M) (hx : L.wx.Valid x) (hy : M.wx.Valid y) :
    (pure h hx hy).stack (.clear _) = h.chart hx hy rfl := by
  rw [stack_eq, stackImpl_clear]
  exact castClear_pure ..

lemma clear_pt (p : Pt (L.wx.XG (.clear _) x)) (q : Pt (M.wx.XG (.clear _) y)) :
    (w.stack (.clear _)).pt p q =
      ((w.apart.chart w.left w.right rfl).pt p q).ap (W.station.weaveMap w.w) := by
  rw [stack_eq, stackImpl_clear]
  exact pt_castClear ..

lemma pt_core (p : Pt (L.wx.XG (.clear _) x)) (q : Pt (M.wx.XG (.clear _) y)) :
    (w.stack (.clear _)).pt p q =
      ((w.core.stack (.clear _)).pt p q).ap (W.station.weaveMap w.w) := by
  unfold core
  rw [stack_pure]
  exact w.clear_pt ..

end Weft

namespace QWeft
variable {x : L.wx.Tray} {y : M.wx.Tray} {z : W.Tray}
variable (w : QWeft L M (.clear _) x y z)

abbrev coreTray (_ : QWeft L M (.clear _) x y z) : W.Tray :=
  ⟨L.joinWord M x.w y.w,z.ps⟩

include w in
lemma core_blank : w.coreTray.Blank :=
  ⟨w.toWeft.core.final, w.final_blank.regular.of_iso
    (W.station.weaveIso w.toWeft.core.final w.final w.w).symm⟩

abbrev core : QWeft L M (.clear _) x y w.coreTray :=
  ⟨w.toWeft.core,w.left_blank,w.right_blank,w.core_blank,w.cuts⟩

lemma core_solid (hz : z.Solid) : w.coreTray.Solid :=
  hz.via_weave w.toWeft.core.final (fun i => (w.w i).symm)

lemma pt_core (p : Pt x.slot) (q : Pt y.slot) :
    w.stack.pt p q =
      (w.core.stack.pt p q).ap (QSlot.map z.ps (W.station.weaveMap w.w)) := by
  refine Pt.eq_slot w.left_blank.ambient w.left_blank.regular w.final_blank.pm.toIsWeak
    (w.stack.flow_right q (L.raysRight M _))
    ((w.core.stack.flow_right q (L.raysRight M _)).trans (Pt.flow_ap _ _))
    ?_ p
  intro a
  refine Pt.eq_slot w.right_blank.ambient w.right_blank.regular w.final_blank.pm.toIsWeak
    (w.stack.flow_left _ (L.raysLeft M _))
    ((w.core.stack.flow_left _ (L.raysLeft M _)).trans (Pt.flow_ap _ _))
    ?_ q
  intro b
  dsimp only
  rw [pt_π, pt_π, w.toWeft.pt_core]
  erw [← Pt.ap_comp, ← Pt.ap_comp, QSlot.π_map z.ps (W.station.weaveMap w.w)]
  rfl

variable (t : W.Probe)

include w in
lemma probe_cuts (p) :
    p ∈ t.cuts W.dial z.ps ↔
      p ∈ ((L.probe t).cuts L.wx.dial x.ps).map ((L.probeJoin M t).right 0).cut ++
        ((M.probe t).cuts M.wx.dial y.ps).map ((L.probeJoin M t).left 0).cut := by
  change _ ↔ p ∈ ((L.step.probe t).cuts L.wx.dial x.ps).map (L.step.probeTM t).cut ++
    ((M.step.probe t).cuts M.wx.dial y.ps).map (M.step.probeTM t).cut
  rw [← Step.cuts_tm, ← Step.cuts_tm]
  unfold Sonde.cuts
  rw [← List.map_append, List.mem_map, List.mem_map]
  simp only [w.cuts,List.mem_append]

lemma stacks_core (hx : x.Solid) (hy : y.Solid) (hz : w.coreTray.Solid) :
    hx.Stacks L.e M.e L.sub M.sub w.apart hy hz w.core.stack := by
  intro t
  have h := w.apart.stacks_chart w.left w.right w.core.final rfl t
  have d := (w.apart.probeChart (x := x.w) (y := y.w) t rfl).descends_day
    h.rays_left' h.rays_right'
    ((L.wx.scan w.left).pmSense _) ((M.wx.scan w.right).pmSense _)
    ((W.scan w.core.final).pmSense _)
    (hx.regSense _) (hy.regSense _) (hz.regSense _)
    (w.probe_cuts t) (hx.scan.pmSense _)
  have e : w.core.toWeft.stack (.clear _) = w.apart.chart w.left w.right rfl :=
    Weft.stack_pure ..
  erw [← e] at h
  exact ⟨d,h.qslot hx.reg hx.regSense hy.reg hy.regSense hz.reg hz.regSense
    w.core.descends d⟩

end QWeft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
