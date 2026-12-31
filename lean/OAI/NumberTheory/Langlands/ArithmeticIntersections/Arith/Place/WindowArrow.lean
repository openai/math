module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AbelRebase

/-!
# One-sided cylinders of window arrows

Insert a spectator bundle on the left or right; source and target
windows may differ. As with `v.lft`, left and right refer to input
slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} (v : Place R) (a b : ℝ)
variable (A B C : R.Bundle)

def lftComb : IsoA (v.reduce a b A.obj ⊗ₒ B.obj) (v.reduce a b (A.tensor B).obj) :=
  tSwapRight A.obj (v.window a b) B.obj

def rgtComb : IsoA (A.obj ⊗ₒ v.reduce a b B.obj) (v.reduce a b (A.tensor B).obj) :=
  (tAssoc A.obj B.obj (v.window a b)).symm

variable {a b} {c d e t : ℝ}

/-- Apply f on left slot. -/
def lftMap (f : Mor (v.reduce a b A.obj) (v.reduce c d C.obj)) :=
  (v.lftComb a b A B).inv ≫ₐ (tRight B.obj).map f ≫ₐ (v.lftComb c d C B).hom

/-- Apply g on right slot. -/
def rgtMap (g : Mor (v.reduce a b B.obj) (v.reduce c d C.obj)) :=
  (v.rgtComb a b A B).inv ≫ₐ (tLeft A.obj).map g ≫ₐ (v.rgtComb c d A C).hom

section
variable (f : Mor (v.reduce a b A.obj) (v.reduce c d C.obj))

lemma lftMap_square :
    (tRight B.obj).map f ≫ₐ (v.lftComb c d C B).hom =
      (v.lftComb a b A B).hom ≫ₐ v.lftMap A B C f := by
  rw [lftMap, ←Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]

lemma lftMap_push (X) :
    (v.lftMap A B C f).push (v.lft a b A B X) = v.lft c d C B (f.push X) :=
  ((R.exact_right B.obj).rebase_push (v.lftMap_square A B C f) X).symm

lemma lftMap_pull (Y) :
    (v.lftMap A B C f).pull (v.lft c d C B Y) = v.lft a b A B (f.pull Y) :=
  ((R.exact_right B.obj).rebase_pull (v.lftMap_square A B C f) Y).symm

lemma lftMap_range : (v.lftMap A B C f).range = v.lft c d C B f.range :=
  ((R.exact_right B.obj).rebase_range (v.lftMap_square A B C f)).symm

lemma lftMap_ker : (v.lftMap A B C f).ker = v.lft a b A B f.ker :=
  ((R.exact_right B.obj).rebase_ker (v.lftMap_square A B C f)).symm

end

section
variable (f : Mor (v.reduce a b B.obj) (v.reduce c d C.obj))

lemma rgtMap_square :
    (tLeft A.obj).map f ≫ₐ (v.rgtComb c d A C).hom =
      (v.rgtComb a b A B).hom ≫ₐ v.rgtMap A B C f := by
  rw [rgtMap, ←Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]

lemma rgtMap_push (X) :
    (v.rgtMap A B C f).push (v.rgt a b A B X) = v.rgt c d A C (f.push X) :=
  ((R.exact_left A.obj).rebase_push (v.rgtMap_square A B C f) X).symm

lemma rgtMap_pull (Y) :
    (v.rgtMap A B C f).pull (v.rgt c d A C Y) = v.rgt a b A B (f.pull Y) :=
  ((R.exact_left A.obj).rebase_pull (v.rgtMap_square A B C f) Y).symm

lemma rgtMap_range : (v.rgtMap A B C f).range = v.rgt c d A C f.range :=
  ((R.exact_left A.obj).rebase_range (v.rgtMap_square A B C f)).symm

lemma rgtMap_ker : (v.rgtMap A B C f).ker = v.rgt a b A B f.ker :=
  ((R.exact_left A.obj).rebase_ker (v.rgtMap_square A B C f)).symm

end

lemma lftMap_iso {f : Mor (v.reduce a b A.obj) (v.reduce c d C.obj)} (m : f.IsIso) : (v.lftMap A B C f).IsIso :=
  (IsoA.inv_isIso _).seq (((tRight B.obj).map_isIso m).seq (IsoA.hom_isIso _))

lemma lftMap_seq (D : R.Bundle) (f : Mor (v.reduce a b A.obj) (v.reduce c d C.obj))
    (g : Mor (v.reduce c d C.obj) (v.reduce e t D.obj)) :
    v.lftMap A B D (f ≫ₐ g) = v.lftMap A B C f ≫ₐ v.lftMap C B D g := by
  simp [lftMap,Mor.seq_assoc]

variable (a b c d) in
lemma lftMap_window (f : Mor A.obj C.obj) (g : Mor (v.window a b) (v.window c d)) :
    v.lftMap A B C (a:=a) (b:=b) (c:=c) (d:=d) (f ⊗ₐ g) = (f ▷ₐ B.obj) ⊗ₐ g := by
  apply (v.lftComb a b A B).hom_isIso.cancel_left.mp
  rw [←lftMap_square]
  exact tSwapRight_nat f g (aid B.obj)

variable (a b) in
lemma lftMap_reduce (f : Mor A.obj C.obj) :
    v.lftMap A B C ((v.reduce a b).map f) = (v.reduce a b).map (f ▷ₐ B.obj) :=
  v.lftMap_window a b A B C a b f _

lemma rgtMap_iso {f : Mor (v.reduce a b B.obj) (v.reduce c d C.obj)} (m : f.IsIso) : (v.rgtMap A B C f).IsIso :=
  (IsoA.inv_isIso _).seq (((tLeft A.obj).map_isIso m).seq (IsoA.hom_isIso _))

lemma rgtMap_seq (D : R.Bundle) (f : Mor (v.reduce a b B.obj) (v.reduce c d C.obj))
    (g : Mor (v.reduce c d C.obj) (v.reduce e t D.obj)) :
    v.rgtMap A B D (f ≫ₐ g) = v.rgtMap A B C f ≫ₐ v.rgtMap A C D g := by
  simp [rgtMap,Mor.seq_assoc]

variable (a b c d) in
lemma rgtMap_window (f : Mor B.obj C.obj) (g : Mor (v.window a b) (v.window c d)) :
    v.rgtMap A B C (a:=a) (b:=b) (c:=c) (d:=d) (f ⊗ₐ g) = (A.obj ◁ₐ f) ⊗ₐ g := by
  apply (v.rgtComb a b A B).hom_isIso.cancel_left.mp
  rw [←rgtMap_square]
  exact tAssoc_inv_nat (aid A.obj) f g

variable (a b) in
lemma rgtMap_reduce (f : Mor B.obj C.obj) :
    v.rgtMap A B C ((v.reduce a b).map f) = (v.reduce a b).map (A.obj ◁ₐ f) :=
  v.rgtMap_window a b A B C a b f _

variable (a b) in
lemma lftMap_aid : v.lftMap A B A (aid (v.reduce a b A.obj)) = aid _ := by
  rw [lftMap, AF.map_aid]
  erw [Mor.aid_seq, IsoA.inv_hom]

variable (a b) in
lemma rgtMap_aid : v.rgtMap A B B (aid (v.reduce a b B.obj)) = aid _ := by
  rw [rgtMap, AF.map_aid]
  erw [Mor.aid_seq, IsoA.inv_hom]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
