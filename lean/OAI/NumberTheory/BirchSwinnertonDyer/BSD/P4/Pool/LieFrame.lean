module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.CR

/-!
# Local Lie frames from a single rational basis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Common _root_.CategoryTheory CategoryTheory Log Lambda
open Module

variable {C : Context} (P : Pool C)
variable (Y : GS ℚ) [Y.IsSplitSemiAV]
variable {ι : Type} [Fintype ι] (b : Basis ι ℚ Y.Lie)

def lieFrame : Frame (P.J Y.primary) ι where
  arch := (P.archLie Y.emptyMotive).onBasis b
  fin p := (P.finLie Y.emptyMotive p).onBasis b

lemma lieFrame_arch_col (i) :
    (P.lieFrame Y b).arch.col i = (P.archLie Y.emptyMotive).col (b i) := rfl

lemma lieFrame_arch_row (i) :
    (P.lieFrame Y b).arch.row i = (P.archLie Y.emptyMotive).row (b.coord i) := rfl

lemma lieFrame_fin_col (p i) :
    ((P.lieFrame Y b).fin p).col i = (P.finLie Y.emptyMotive p).col (b i) := rfl

lemma lieFrame_fin_row (p i) :
    ((P.lieFrame Y b).fin p).row i = (P.finLie Y.emptyMotive p).row (b.coord i) := rfl

open P3.Vol in
lemma mild_lieFrame : (P.lieFrame Y b).Mild where
  col i y x := ScaledWeight.tame
    (shows_archLie_col C Y.emptyMotive (b i)).good.tame ⟨P,y,x⟩
  row i y x := ScaledWeight.tame
    (shows_archLie_row C Y.emptyMotive (b.coord i)).good.tame ⟨P,y,x⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
