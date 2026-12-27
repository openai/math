module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Steady

/-! # Pulling back posts and jumps -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open _root_.CategoryTheory CategoryTheory P2 P3 P4 BSD.Bound Log SharedCat

variable {α β I : Type} [Finite I] [LinearOrder I] {b : Budget α} {C : Context} {P : Primary}
variable {c c' : α → ℝ} {B : α → AxBlock ℝ I} {x : I}
variable (q : β → α) (s : Cut (Ctrl b.loose.u ℝ))

theorem Bill.pullJump (u : Bill C P b B x c) (v : Bill C P b B x c') (h : c ≤ c') (q : β → α) :
    (u.pullTxn q).NatRel (v.pullTxn q) (u.jump v) ((u.pull q).jump (v.pull q)) :=
  (C.model.reindex_evalX q .rfl (u.jump_works v h).has
    ((u.pull q).jump_works (v.pull q) (fun _ => h _)).has rfl).nat

abbrev copy (q : β → α) {a : α → ℝ} (s : Cut (Ctrl a ℝ)) :
    Cut (Ctrl (a ∘ q) ℝ) :=
  ⟨Ctrl.reindex q (.refl _) s.val, fun _ => s.2 _⟩

namespace Draft
variable (u : Draft C P b B x c)

abbrev exitTxn :=
  (u.pullTxn q).qslot (C.model.reindex_descends q .rfl
    (u.exit_has s).src ((u.pull q).exit_has (copy q s)).src rfl)

abbrev rollTxn :=
  (u.blankPullTxn q).qslot (C.model.reindex_descends q .rfl
    (u.exit_has s).tgt ((u.pull q).exit_has (copy q s)).tgt rfl)

theorem pullExit :
    (u.exitTxn q s).NatRel (u.rollTxn q s) (u.exit s) ((u.pull q).exit (copy q s)) :=
  (C.model.reindex_eval q .rfl (u.exit_has s) ((u.pull q).exit_has (copy q s)) rfl rfl).nat

@[reassoc]
theorem pullPost (d : OTb b.loose I) :
    (Obj.change (VP.reindex q)).map (u.post d s) ≫ ((u.rollTxn q s).app d).hom =
      ((u.pullTxn q).app d).hom ≫ (u.pull q).post (d.reindex q (.refl _)) (copy q s) := by
  unfold post
  rw [Functor.map_comp, Category.assoc, u.pullExit q s d]
  rw [← Category.assoc, (u.pullTxn q).natRel_π _ d, Category.assoc]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Draft
