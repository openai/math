module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Late
import OAI.NumberTheory.Langlands.Active.ActiveMore

/-!
# Appending a spectator

Operations on slot actions and their interference `gap`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}
variable {X Y Z : B.N}
local notation "R" => B.R.active.wr
local notation "Pu" => B.R.stored.Supports ⊥

local notation "Δ" => B.W.Delay

local notation "L" => B.R.active.wl
variable {A C : B.N}

local notation "fw" => AF.map B.W.wire

def bind (f : B.W.Mat (A ⊗ₒ X) (C ⊗ₒ Y)) (Z : B.N) :
    B.W.Mat (A ⊗ₒ (X ⊗ₒ Z)) (C ⊗ₒ (Y ⊗ₒ Z)) :=
  fw (tAssoc A X Z).inv ≫ₐ R f Z ≫ₐ fw (tAssoc C Y Z).hom

lemma bind_fwd (f : B.W.Mat (A ⊗ₒ X) (C ⊗ₒ Y)) (Z : B.N) :
    fw (tAssoc A X Z).hom ≫ₐ bind f Z = R f Z ≫ₐ fw (tAssoc C Y Z).hom := by
  rw [bind, ← Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_seq]

lemma outside_bind (A : B.N) (f : B.W.Mat X Y) (Z : B.N) :
    L A (R f Z) = bind (L A f) Z := by
  rw [bind, Active.w_assoc, ← Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom, AF.map_aid, Mor.aid_seq]

lemma inside_bind (f : B.W.Mat A C) (X Z : B.N) :
    R f (X ⊗ₒ Z) = bind (R f X) Z := by
  rw [bind, Active.wr_assoc, ← Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom, AF.map_aid, Mor.aid_seq]

lemma bind_seq {D Q : B.N} (f : B.W.Mat (A ⊗ₒ X) (C ⊗ₒ Y))
    (g : B.W.Mat (C ⊗ₒ Y) (D ⊗ₒ Q)) (Z : B.N) :
    bind f Z ≫ₐ bind g Z = bind (f ≫ₐ g) Z := by
  rw [bind, Mor.seq_assoc, Mor.seq_assoc, bind_fwd, bind, Active.wr_seq, Mor.seq_assoc]

lemma bind_move (m : B.S.Move) (f : B.W.Mat (A ⊗ₒ X) (C ⊗ₒ Y)) (Z : B.N) :
    B.R.stored.move m (bind f Z) = bind (B.R.stored.move m f) Z := by
  simp [bind]

def gap (p : B.W.Mat A C)
    (f : B.W.Mat (A ⊗ₒ X) (A ⊗ₒ Y)) (g : B.W.Mat (C ⊗ₒ X) (C ⊗ₒ Y)) :=
  f ≫ₐ R p Y - R p X ≫ₐ g

lemma gap_outside {p : B.W.Mat A C} (hp : Pu p) (f : B.W.Mat X Y) :
    gap p (L A f) (L C f) = 0 :=
  sub_eq_zero.mpr (hp.commute_all f).eq.symm

variable (p : B.W.Mat A C)
    (f : B.W.Mat (A ⊗ₒ X) (A ⊗ₒ Y)) (g : B.W.Mat (C ⊗ₒ X) (C ⊗ₒ Y))

lemma gap_add (f' : B.W.Mat (A ⊗ₒ X) (A ⊗ₒ Y)) (g' : B.W.Mat (C ⊗ₒ X) (C ⊗ₒ Y)) :
    gap p (f + f') (g + g') = gap p f g + gap p f' g' := by
  rw [gap, Mor.add_seq, Mor.seq_add, add_sub_add_comm, gap, gap]

lemma gap_seq (f' : B.W.Mat (A ⊗ₒ Y) (A ⊗ₒ Z)) (g' : B.W.Mat (C ⊗ₒ Y) (C ⊗ₒ Z)) :
    gap p (f ≫ₐ f') (g ≫ₐ g') = f ≫ₐ gap p f' g' + gap p f g ≫ₐ g' := by
  simp only [gap, Mor.seq_sub, Mor.sub_seq, Mor.seq_assoc, sub_add_sub_cancel]

lemma gap_bind (Z : B.N) :
    gap p (bind f Z) (bind g Z) = bind (gap p f g) Z := by
  rw [gap, inside_bind, inside_bind p X, bind_seq, bind_seq]
  simp only [bind, gap, sub_eq_add_neg, Active.wr_add, Active.wr_neg,
    Mor.add_seq, Mor.seq_add, Mor.neg_seq, Mor.seq_neg]

lemma dBind {f : B.W.Mat (A ⊗ₒ X) (C ⊗ₒ Y)} {d : ℝ} (h : Δ f d) (Z : B.N) :
    Δ (bind f Z) d := dL (dR (dWr h Z) _) _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
