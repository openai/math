module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Change

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Frame

open _root_.CategoryTheory CategoryTheory Log P3.Vol

variable {R : P2.Realization} {X Y : Raw R.A} {ι : Type} [Fintype ι]
  (f : Frame X ι) (e : X ≅ Y)

/-- Carry a frame across an isomorphism. -/
def convey : Frame Y ι where
  arch := f.arch.post ((Raw.baseChange R.W.aAQ ⋙ Raw.baseChange R.W.archAQ).mapIso e)
  fin p := (f.fin p).post ((Raw.baseChange R.W.aAQ ⋙ Raw.baseChange (R.af p)).mapIso e)

lemma convey_arch (i) : (f.convey e).arch.col i = f.arch.col i ≫ e.hom.real := rfl

lemma convey_fin (p i) : ((f.convey e).fin p).col i = (f.fin p).col i ≫ e.hom.finite p := rfl

lemma key_convey : (f.convey e).key = f.key :=
  (f.key_col _ ((Raw.baseChange R.W.aAQ).mapIso e) (.refl _)
    (fun _ => rfl) (fun _ _ => rfl)).symm

lemma Mild.convey {f : Frame X ι} (h : f.Mild) (e : X ≅ Y) : (f.convey e).Mild where
  col i y x := by
    rw [convey_arch, Proj.Hom.matrix_comp, Matrix.mul_apply]
    exact .sum (fun j _ => (R.W.tame_archAQ (e.hom.rational.matrix y j)).mul (h.col i j x))
  row i y x := by
    change Tame ((e.inv.real ≫ f.arch.row i).matrix y x)
    rw [Proj.Hom.matrix_comp, Matrix.mul_apply]
    exact .sum (fun j _ => (h.row i y j).mul (R.W.tame_archAQ (e.inv.rational.matrix j x)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Frame
