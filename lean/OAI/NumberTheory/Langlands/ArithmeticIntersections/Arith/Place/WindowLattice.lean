module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedTensor
public import OAI.NumberTheory.Langlands.WindowLeft
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.Spectate
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl

/-!
# Window cylinders as lattice maps

Transport laws from `redTensor`. Names `lft`, `rgt` refer to the input
slot, not where the spectator sits!
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) (a b : ℝ)
variable (A B C : R.Bundle)

lemma lft_eq (X) :
    v.lft a b A B X = (v.redTensor a b).cyl B.inB (X := A.inB) X := rfl

lemma rgt_eq (X) :
    v.rgt a b A B X = (v.redTensor a b).lcyl A.inB (Y := B.inB) X :=
  (v.redTensor_lcyl a b A.inB (B := B.inB) X).symm

@[simp] lemma lft_top : v.lft a b A B ⊤ = ⊤ := by
  rw [lft_eq]
  exact (v.redTensor a b).cyl_top (X := A.inB) B.inB

@[simp] lemma lft_bot : v.lft a b A B ⊥ = ⊥ := by
  rw [lft_eq]
  exact (v.redTensor a b).cyl_bot (X := A.inB) B.inB

lemma lft_sup (X Y) :
    v.lft a b A B (X ⊔ Y) = v.lft a b A B X ⊔ v.lft a b A B Y := by
  simp only [lft_eq]
  exact (v.redTensor a b).cyl_sup (X := A.inB) B.inB X Y

lemma lft_inf (X Y) :
    v.lft a b A B (X ⊓ Y) = v.lft a b A B X ⊓ v.lft a b A B Y := by
  simp only [lft_eq]
  exact (v.redTensor a b).cyl_inf (X := A.inB) B.inB X Y

lemma lft_mono : Monotone (v.lft a b A B) := by
  intro X Y k
  exact inf_eq_left.mp (by rw [← lft_inf, inf_eq_left.mpr k])

@[simp] lemma rgt_top : v.rgt a b A B ⊤ = ⊤ := by
  rw [rgt_eq]
  exact (v.redTensor a b).lcyl_top (Y := B.inB) A.inB

@[simp] lemma rgt_bot : v.rgt a b A B ⊥ = ⊥ := by
  rw [rgt_eq]
  exact (v.redTensor a b).lcyl_bot (Y := B.inB) A.inB

lemma rgt_sup (X Y) :
    v.rgt a b A B (X ⊔ Y) = v.rgt a b A B X ⊔ v.rgt a b A B Y := by
  simp only [rgt_eq]
  exact (v.redTensor a b).lcyl_sup (Y := B.inB) A.inB X Y

lemma rgt_inf (X Y) :
    v.rgt a b A B (X ⊓ Y) = v.rgt a b A B X ⊓ v.rgt a b A B Y := by
  simp only [rgt_eq]
  exact (v.redTensor a b).lcyl_inf (Y := B.inB) A.inB X Y

lemma rgt_mono : Monotone (v.rgt a b A B) := by
  intro X Y k
  exact inf_eq_left.mp (by rw [← rgt_inf, inf_eq_left.mpr k])

lemma braid_lft (X) :
    ((v.reduce a b).map (tBraid A.obj B.obj).hom).push (v.lft a b A B X) =
      v.rgt a b B A X := by
  rw [rgt_eq]
  rfl

lemma braid_rgt (Y) :
    ((v.reduce a b).map (tBraid A.obj B.obj).hom).push (v.rgt a b A B Y) =
      v.lft a b B A Y := by
  rw [rgt_eq]
  exact (v.redTensor a b).braid_lcyl (Y := B.inB) A.inB Y

lemma slide_lft (c d X) :
    (v.slide a b c d (A.tensor B).obj).push (v.lft a b A B X) =
      v.lft c d A B ((v.slide a b c d A.obj).push X) :=
  (v.red_cyl_slide a b c d B.inB (A := A.inB) X).symm

lemma slide_rgt (c d Y) :
    (v.slide a b c d (A.tensor B).obj).push (v.rgt a b A B Y) =
      v.rgt c d A B ((v.slide a b c d B.obj).push Y) := by
  rw [rgt_eq,rgt_eq]
  exact (v.red_lcyl_slide a b c d A.inB (B := B.inB) Y).symm

lemma assoc_left (X) :
    ((v.reduce a b).map (tAssoc A.obj B.obj C.obj).hom).push
        (v.lft a b (A.tensor B) C (v.lft a b A B X)) =
      v.lft a b A (B.tensor C) X :=
  (v.redTensor a b).cyl_assoc (X := A.inB) X B.inB C.inB

lemma assoc_mid (Y) :
    ((v.reduce a b).map (tAssoc A.obj B.obj C.obj).hom).push
        (v.lft a b (A.tensor B) C (v.rgt a b A B Y)) =
      v.rgt a b A (B.tensor C) (v.lft a b B C Y) := by
  rw [rgt_eq,rgt_eq]
  exact ((v.redTensor a b).lcyl_cyl_eq (X := B.inB) A.inB C.inB Y).symm

lemma assoc_right (Z) :
    ((v.reduce a b).map (tAssoc A.obj B.obj C.obj).hom).push
        (v.rgt a b (A.tensor B) C Z) =
      v.rgt a b A (B.tensor C) (v.rgt a b B C Z) := by
  rw [rgt_eq,rgt_eq,rgt_eq]
  exact (v.redTensor a b).assoc_lcyl (Y := C.inB) A.inB B.inB Z


variable (D : R.Bundle)

lemma map_lft (f : Mor A.obj C.obj) (g : IsoA B.obj D.obj) (X) :
    ((v.reduce a b).map (f ⊗ₐ g.hom)).push (v.lft a b A B X) =
      v.lft a b C D (((v.reduce a b).map f).push X) :=
  (v.redTensor a b).map_cyl (X := A.inB) (X' := C.inB)
    (Y := B.inB) (Y' := D.inB) f ⟨g.hom,g.inv,g.hom_inv,g.inv_hom⟩ X

lemma map_rgt (f : IsoA A.obj C.obj) (g : Mor B.obj D.obj) (Y) :
    ((v.reduce a b).map (f.hom ⊗ₐ g)).push (v.rgt a b A B Y) =
      v.rgt a b C D (((v.reduce a b).map g).push Y) := by
  rw [rgt_eq,rgt_eq]
  exact (v.redTensor a b).map_lcyl (X := A.inB) (X' := C.inB)
    (Y := B.inB) (Y' := D.inB) ⟨f.hom,f.inv,f.hom_inv,f.inv_hom⟩ g Y

lemma map_lft_le (f : Mor A.obj C.obj) (g : Mor B.obj D.obj) (X) :
    ((v.reduce a b).map (f ⊗ₐ g)).push (v.lft a b A B X) ≤
      v.lft a b C D (((v.reduce a b).map f).push X) :=
  (v.redTensor a b).map_cyl_le (X := A.inB) (X' := C.inB)
    (Y := B.inB) (Y' := D.inB) f g X

lemma map_rgt_le (f : Mor A.obj C.obj) (g : Mor B.obj D.obj) (Y) :
    ((v.reduce a b).map (f ⊗ₐ g)).push (v.rgt a b A B Y) ≤
      v.rgt a b C D (((v.reduce a b).map g).push Y) := by
  rw [rgt_eq,rgt_eq]
  exact (v.redTensor a b).map_lcyl_le (X := A.inB) (X' := C.inB)
    (Y := B.inB) (Y' := D.inB) f g Y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
