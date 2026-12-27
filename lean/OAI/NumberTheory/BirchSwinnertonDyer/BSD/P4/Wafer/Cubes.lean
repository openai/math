module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Ware
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Negative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.AbsoluteCell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Shelf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Table.Stake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sweep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Dice

/-!
Insertion and squeeze on all diagonal grades.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open _root_.CategoryTheory CategoryTheory Limits SharedCat

open P2 Ribbon

variable {C : Context} {ι : Type} [LinearOrder ι] {J : Finset ι} {f : ι → ℝ}

theorem insertion (X : Subsets J ⥤ Ware C)
    (h : Ribbon.Negative (fun t => (X.obj t).val) f) (n : ℤ) (hn : n < J.card) :
    AbsoluteExactAt ((cubeFr J).cochain (X ⋙ casesTri C ⋙ diag)) n := by
  have B := (X.obj (finish J)).valid.block
  choose p w using fun t => shelve B (X.obj t) ((h.toFinish t).live _)
  have : Nonempty (shelf B).α := ⟨(0:ℤ)⟩
  let d : (shelf B).Table (fun t => (X.obj t).val) f := ⟨h,p,w⟩
  refine .of_map trade (reflectsGInv_of_fully_faithful _) ?_
  have abs := (cubeFr J).absoluteExactAt_map (bundle B) (d.absoluteB arch bead.k bead.l n hn)
  refine abs.onIso ((cubeFr J).cochainFunctor.mapIso (Iso.symm ?_) ≪≫
    ((cubeFr J).cochainIso trade _).symm)
  refine NatIso.ofComponents (fun t => see (w t) bead) ?_
  intro i j g
  exact (see_diag (w i) (w j) (X.map g) (d.refines g.le)).trans
    (congrArg (fun u => (see (w i) bead).hom ≫ (bundle B).map u)
      (d.deal.B_map arch bead.k bead.l g).symm)

theorem shrinking (X : Subsets J ⥤ Ware C)
    (h : Positive (fun t => (X.obj t).val) f) (n : ℤ) (hn : 0 < n) :
    AbsoluteExactAt ((cubeFr J).cochain (X ⋙ casesTri C ⋙ diag)) n := by
  have B := (X.obj (finish J)).valid.block
  choose p w using fun t => shelve B (X.obj t) ((h.toFinish t).live _)
  have : Nonempty (shelf B).α := ⟨(0:ℤ)⟩
  let d : Dice (shelf B) (fun t => (X.obj t).val) f :=
    ⟨h,p,w,fun i hi =>
      ⟨⟨f i, .inl (((X.obj (finish J)).val.mem_leaves.mp (h.mem_leaf hi)).1)⟩, fun _ => rfl⟩⟩
  refine .of_map trade (reflectsGInv_of_fully_faithful _) ?_
  have abs := (cubeFr J).absoluteExactAt_map (bundle B) (d.squeeze arch bead.k bead.l n hn)
  refine abs.onIso ((cubeFr J).cochainFunctor.mapIso (Iso.symm ?_) ≪≫
    ((cubeFr J).cochainIso trade _).symm)
  refine NatIso.ofComponents (fun t => see (w t) bead) ?_
  intro i j g
  exact (see_diag (w i) (w j) (X.map g) (d.deal.refines g.le)).trans
    (congrArg (fun u => (see (w i) bead).hom ≫ (bundle B).map u)
      (d.deal.B_map arch bead.k bead.l g).symm)


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
