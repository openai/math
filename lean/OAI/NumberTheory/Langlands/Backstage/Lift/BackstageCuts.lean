module

public import OAI.NumberTheory.Langlands.Backstage.Lift.BackstageSum
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.AFBasic

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Backstage.Lift

open CategoryTheory.Langlands

open scoped Ac

variable {C M : Ac} [Tensor C] [Abel C] [Abel M] {W : Backstage C M}
  {X Y : C} {A : W.Lift X} {B : W.Lift Y}

/-- Realize a cut of a lift. -/
@[expose] def cut (A : W.Lift X) (S : Sb A.obj) : Sb X :=
  A.iso.hom.push (W.see.sub S)

@[simp] lemma cut_top (A : W.Lift X) : A.cut ⊤ = ⊤ := by
  simp [cut, A.iso.hom_epic.range]

@[simp] lemma cut_bot (A : W.Lift X) : A.cut ⊥ = ⊥ := by
  simp [cut]

lemma cut_mono (A : W.Lift X) : Monotone A.cut :=
  A.iso.hom.push_mono.comp W.see.sub_mono

variable (hw : W.Good)
include hw

lemma Shows.cut_push {g : Mor A.obj B.obj} {f : Mor X Y}
    (h : A.Shows B g f) (S : Sb A.obj) :
    B.cut (g.push S) = f.push (A.cut S) := by
  rw [cut, hw.see_exact.sub_push, ← Mor.seq_push, h, Mor.seq_push]; rfl

lemma Shows.cut_pull {g : Mor A.obj B.obj} {f : Mor X Y}
    (h : A.Shows B g f) (T : Sb B.obj) :
    A.cut (g.pull T) = f.pull (B.cut T) := by
  apply A.iso.hom_epic.pull_injective
  rw [cut, A.iso.hom_monic.pull_push, hw.see_exact.sub_pull,
    ← Mor.seq_pull, ← h, Mor.seq_pull, cut, B.iso.hom_monic.pull_push]

lemma Shows.cut_range {g : Mor A.obj B.obj} {f : Mor X Y}
    (h : A.Shows B g f) :
    B.cut g.range = f.range := by
  simpa using h.cut_push hw ⊤

lemma cut_pad [TensorExact C] (A : W.Lift X) (Y : C) (S : Sb A.obj) :
    (A.pad Y).cut ((W.act.left Y).sub S) = (tLeft Y).sub (A.cut S) := by
  let f := W.see.map S.incl ≫ₐ A.iso.hom
  have hf : (W.plain S.obj).Shows A S.incl f := by simp [Shows, plain, f]
  rw [← S.range_incl, hf.cut_range hw, (tLeft_exact _).sub_range,
    (hw.act_exact.left _).sub_range]
  exact (hf.pad hw (aid Y)).cut_range hw

lemma cut_pad_right [TensorExact C] (A : W.Lift X) (S : Sb Y) :
    (A.pad Y).cut ((W.act.right A.obj).sub S) = (tRight X).sub S := by
  rw [← S.range_incl, (tRight_exact X).sub_range,
    (hw.act_exact.right _).sub_range]
  exact (A.shows_aid.pad hw S.incl).cut_range hw

lemma cut_sup (A : W.Lift X) (S T : Sb A.obj) :
    A.cut (S ⊔ T) = A.cut S ⊔ A.cut T := by
  simp [cut, hw.see_exact.sub_sup, Mor.push_sup]

lemma cut_inf (A : W.Lift X) (S T : Sb A.obj) :
    A.cut (S ⊓ T) = A.cut S ⊓ A.cut T := by
  simp [cut, hw.see_exact.sub_inf, A.iso.hom_monic.push_inf]

omit hw in
lemma cut_move (A : W.Lift X) (e : IsoA X Y) (S : Sb A.obj) :
    (A.move e).cut S = e.hom.push (A.cut S) := by simp [cut, move, Mor.seq_push]

end OAI.NumberTheory.Langlands.Backstage.Lift
