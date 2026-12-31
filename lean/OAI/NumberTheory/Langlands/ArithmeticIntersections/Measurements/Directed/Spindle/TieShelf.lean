module
public import OAI.NumberTheory.Langlands.Ribbon.Tie
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Motor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Shelf
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BoxAlg
import OAI.CategoryTheory.Langlands.TensorInterchange

/-! Tie on horizontal stacks. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open CategoryTheory.Langlands
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {I : Type} {c : Clock I}
  (J : Ribbon C) (a b : Cable c) (i : I)


def holdBasis :
    BiproData (fun _ : (a.box i).Ix ↦ J.obj (a.energy i)) :=
  ((tRight (J.obj (a.energy i))).mapBipro ((a.box i).basis C)).replace
    (fun _ ↦ (tLUnit _).symm)

def tieShelf :
    J.Tie ((a.box i).obj C) (a.energy i) (shelf J a.wire i).obj :=
  ⟨(holdBasis J a i).iso.symm⟩

theorem tie_incl (j) :
    (shelf J a.wire i).incl j ≫ₐ (tieShelf J a i).iso.hom =
      (tLUnit _).inv ≫ₐ (a.box i).incl C j ▷ₐ _ :=
  (holdBasis J a i).incl_iso_inv j

theorem tie_proj (j) :
    (tieShelf J a i).iso.inv ≫ₐ (shelf J a.wire i).proj j =
      (a.box i).proj C j ▷ₐ _ ≫ₐ (tLUnit _).hom :=
  (holdBasis J a i).iso_hom_proj j

private theorem tensor_rat [QLinear C] {X X' Y Y' : C}
    (f : Mor X X') (g : Mor Y Y') (q : ℚ) :
    (q • f) ⊗ₐ g = q • (f ⊗ₐ g) :=
  let F : Mor X X' →+ Mor (X ⊗ₒ Y) (X' ⊗ₒ Y') :=
    AddMonoidHom.mk' (fun f ↦ f ⊗ₐ g) (fun _ _ ↦ add_tMap ..)
  map_rat_smul F q f

theorem shelf_nor_mat [QLinear C] (m) :
    (tieShelf J a i).nor (tieShelf J b i) ((a.box i).mat C (b.box i) m) =
      shelfMap J a.wire b.wire i m := by
  apply ((shelf J a.wire i).eq_mat_iff (shelf J b.wire i) _ _ _).mpr
  intro j k
  rw [Ribbon.Tie.nor, Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc]
  erw [tie_proj J b i j, tie_incl J a i k, Ribbon.holdMap, Mor.seq_assoc,
    ← Mor.seq_assoc (_ ⊗ₐ _) (_ ⊗ₐ _) ((tLUnit _).hom),
    ← tMap_seq, ← Mor.seq_assoc (_ ⊗ₐ _) (_ ⊗ₐ _), ← tMap_seq]

  erw [Box.mat_spec, Mor.aid_seq, Mor.seq_aid, tensor_rat, Mor.qsmul_seq,
    Mor.seq_qsmul, tLUnit_nat]
  simp


private theorem fold_unit (X Y : C) :
    (tLUnit X).hom ⊗ₐ (tLUnit Y).hom =
      (tInterchange ..).hom ≫ₐ (tLUnit _).hom ▷ₐ _ ≫ₐ (tLUnit _).hom := by
  rw [← tInterchange_lUnit X Y, ← tInterchange_inv (tUnit C) (tUnit C) X Y]
  simp

private theorem fold_product {X Y : C} (f : Mor X (tUnit C)) (g : Mor Y (tUnit C)) (x y : ℝ) :
    (f ▷ₐ _ ≫ₐ (tLUnit _).hom) ⊗ₐ (g ▷ₐ _ ≫ₐ (tLUnit _).hom) ≫ₐ (J.mul x y).hom =
      (J.holdMul _ _ _ _ _ rfl).hom ≫ₐ
        ((f ⊗ₐ g) ≫ₐ (tLUnit _).hom) ▷ₐ _ ≫ₐ (tLUnit _).hom := by
  rw [tMap_seq, fold_unit, ← Mor.seq_assoc (_ ⊗ₐ _) (tInterchange ..).hom,
    tInterchange_nat, tMap_aid]
  simp [Ribbon.holdMul, IsoA.tensor]
  rw [← tLUnit_nat, ← Mor.seq_assoc (_ ⊗ₐ _) (_ ⊗ₐ _), ← tMap_seq,
    ← Mor.seq_assoc (_ ⊗ₐ _) (_ ⊗ₐ _), ← tMap_seq,
    ← Mor.seq_assoc (_ ⊗ₐ _) (_ ⊗ₐ _), ← tMap_seq]
  simp [Ribbon.changeIso]


theorem tie_shelf_pair :
    (tieShelf J a i).iso.inv ⊗ₐ (tieShelf J b i).iso.inv ≫ₐ
        (shelfMul J a.wire b.wire i).hom =
      (J.holdMul _ _ _ _ _ rfl).hom ≫ₐ (tieShelf J (a.pair b) i).iso.inv := by
  apply (shelf J (a.wire.tensor b.wire) i).ext_in
  intro ⟨j, k⟩
  erw [Mor.seq_assoc, shelfMul_proj, ← Mor.seq_assoc, ← tMap_seq,
    tie_proj, tie_proj]
  have p := tie_proj J (a.pair b) i (j, k)
  erw [Box.proj_prod (C := C) (a.box i) (b.box i)] at p
  erw [Mor.seq_assoc (J.holdMul ..).hom, p]
  exact fold_product ..

set_option backward.isDefEq.respectTransparency.types false in
theorem shelf_nor_fuse :
    ((tieShelf J a i).pair (tieShelf J b i)).nor (tieShelf J (a.pair b) i) (aid _) =
      (shelfMul J a.wire b.wire i).hom := by
  erw [Ribbon.Tie.nor, J.holdMap_id, Mor.aid_seq, Ribbon.Tie.pair_hom, Mor.seq_assoc,
    ← tie_shelf_pair, ← Mor.seq_assoc, ← tMap_seq]
  simp; try rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
