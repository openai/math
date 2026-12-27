module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Concert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Walk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Walk.Stairs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WordFrame

/-! # A walk at a joint slot -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul Log BSD.Bound
open scoped SharedCat.Cut

open QSlot
variable {α I : Type} [Finite I] [LinearOrder I] {b : Budget α}
variable {C : Context} {B : α → AxBlock ℝ I} {V : Primary} {x : I} {c : α → ℝ}
variable (f : Loop b.loose I) (u : Bill C V b B x c)

lemma slot : u.table.Slot f.joint u.word := f.slot u.valid

lemma regular : Regular u.dress.Y f.joint :=
  u.frame.regular_contact u.pmat.toIsSheaf (f.E.contact f.E.x_mem (f.p.pole f.a))

private lemma pm_slot {ps} (h : Regular u.dress.Y ps) :
    IsPMat (blankRays b I) (u.dress.slot ps).Y := u.pmat.qslot h

lemma pm_joint : IsPMat (blankRays b I) (u.dress.slot f.joint).Y :=
  pm_slot u (regular f u)

private lemma mut_unit {ps p} (h : UnitCut (QSlot u.dress.Y ps) p) :
    UnitCut (u.dress.slot ps).Y p := h

local notation "D" => Dial.ord b.loose I

private lemma units (fee) (h : apart (f.p.pole f.a).val fee.val) :
    UnitCut (QSlot u.X f.joint) (unaryCut f.x fee) ∧
    UnitCut (u.dress.slot f.joint).Y (unaryCut f.x fee) ∧
    ∀ s : Sonde C.R b.loose B, UnitCut (s.sense.slot (u.word s.i) (s.cuts D f.joint))
      ((s.tw D).cut (unaryCut f.x fee)) := by
  have mem : unaryCut f.x (f.p.pole f.a) ∈ f.joint := List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨UnitCut.iff_inc.mpr ?_,mut_unit u (UnitCut.iff_inc.mpr ?_),fun s => ?_⟩
  · exact (slot f u).reg.iso_of_mem (C.model.isPMat u.valid).toIsSheaf mem
      ((C.model.frame u.valid).cr _ h)
  · exact (regular f u).iso_of_mem u.pmat.toIsSheaf mem (u.frame.cr _ h)
  · have e p : (s.tw D).cut (unaryCut f.x p) = _ := s.tw_cut_unaryCut D f.x p
    rw [e,UnitCut.iff_inc]
    apply s.sense.iso_inc_of_acyclic _
      (s.sense.acyclic_ordPin_pair _ f.x (q := (f.p.pole f.a).atIndex s.i) (r := fee.atIndex s.i) (h s.i))
    rw [← e]
    exact s.sense.killed (List.mem_map_of_mem mem)


private lemma reclaimed {p} {X Y} {u : Dress (booth C.R b B) X} {v : Dress (booth C.R b B) Y}
    (mx : IsPMat (blankRays b I) u.Y) (my : IsPMat (blankRays b I) v.Y)
    (a : UnitCut Y p) (b : UnitCut v.Y p) {g : Sat X Y p.val} (h : u.Paid v g) :
    u.Paid v (reclaim g a) := by
  apply Dress.paid_high mx my
  filter_upwards with d
  let i := homOfLE (le_add_of_nonneg_right (a := d+0) p.2)
  have : IsIso ((Γ v.Y).map i) := (b.map _).map_iso i rfl
  refine ((v.match_rise i).psm inferInstance).paid_of_comp ?_
  rw [Sat.post]
  have k := h.app d (d+0+p.val) (by simp)
  rwa [← reclaim_eq g a,Sat.Γ_relax,Sat.relax_app] at k

variable {s : I → α → ℝ} {t : Trip b.loose I}

lemma air (w : Walk C b B t s) (r : w.src.table.Restr t.cuts f.joint)
    (fee) (eqn : (unaryCut f.x fee).val = t.fee)
    (h : apart (f.p.pole f.a).val fee.val) :
    ∃ p z, Receipt w.src.table f.joint t.op p z ∧
      (w.src.dress.slot f.joint).Paid (w.tgt.dress.slot f.joint) z := by
  have x := slot f w.src
  have y := slot f w.tgt
  obtain ⟨a,d,k⟩ := units f w.tgt fee h
  refine ⟨_,reclaim _ a,⟨eqn ▸ w.has.res x y r,k,reclaim_eq ..⟩,
    reclaimed (C := C) (pm_joint f _) (pm_joint f _) a d ?_⟩
  erw [eqn,← w.has.eval_descend x y r]
  exact Dress.Paid.descend (pm_joint ..) (pm_joint ..) w.paid _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
