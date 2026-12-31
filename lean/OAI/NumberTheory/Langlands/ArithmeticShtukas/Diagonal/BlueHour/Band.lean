module

public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# A commuting band with invertible vertical arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour

open scoped Ac

variable {C : Ac} {X Y Z X' Y' Z' : C}

def Band (i : IsoA X X') (j : IsoA Y Y') (f : Mor X Y) (g : Mor X' Y') : Prop :=
  i.hom ≫ₐ g = f ≫ₐ j.hom

variable {i : IsoA X X'} {j : IsoA Y Y'} {k : IsoA Z Z'} {f : Mor X Y} {g : Mor X' Y'}

theorem Band.band (i : IsoA X X') (j : IsoA Y Y') (f : Mor X Y) :
    Band i j f (i.inv ≫ₐ f ≫ₐ j.hom) := by simp [Band]

namespace Band
variable (b : Band i j f g)
include b

theorem flip : Band i.symm j.symm g f := by
  change i.inv ≫ₐ f = g ≫ₐ j.inv
  rw [← i.hom_isIso.cancel_left, ← Mor.seq_assoc, i.hom_inv, Mor.aid_seq, ← Mor.seq_assoc,
    b, Mor.seq_assoc, j.hom_inv, Mor.seq_aid]

theorem seq {f' : Mor Y Z} {g' : Mor Y' Z'} (b' : Band j k f' g') :
    Band i k (f ≫ₐ f') (g ≫ₐ g') := by
  rw [Band, ← Mor.seq_assoc, b, Mor.seq_assoc, b', Mor.seq_assoc]

theorem add {f' : Mor X Y} {g' : Mor X' Y'} (b' : Band i j f' g') :
    Band i j (f + f') (g + g') := by
  rw [Band, Mor.seq_add, Mor.add_seq, b, b']

theorem sub {f' : Mor X Y} {g' : Mor X' Y'} (b' : Band i j f' g') :
    Band i j (f - f') (g - g') := by
  rw [Band, Mor.seq_sub, Mor.sub_seq, b, b']

theorem map {D : Ac} (F : AF C D) :
    Band (F.iso i) (F.iso j) (F.map f) (F.map g) := by
  change F.map _ ≫ₐ F.map _ = F.map _ ≫ₐ F.map _
  rw [← F.map_seq, ← F.map_seq, b]

variable [Abel C]

theorem push (a : Sb X) : j.hom.push (f.push a) = g.push (i.hom.push a) := by
  rw [← Mor.seq_push, ← Mor.seq_push, b]

theorem pull (a : Sb Y) : i.hom.push (f.pull a) = g.pull (j.hom.push a) := by
  rw [i.push_eq_pull, j.push_eq_pull, ← Mor.seq_pull, ← Mor.seq_pull]
  exact congrArg (fun h => Mor.pull h a) b.flip

theorem ker : i.hom.push f.ker = g.ker := by
  rw [← Mor.pull_bot, b.pull, Mor.push_bot, Mor.pull_bot]

theorem range : j.hom.push f.range = g.range := by
  rw [← Mor.range_seq, ← b, i.hom_epic.range_seq]

end Band

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
