module

public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.TensorDense
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.TensorTransformations
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT
import OAI.NumberTheory.Langlands.TransformationBasic

/-!
## Extending tensor isomorphisms across subquotient density
-/

namespace OAI.NumberTheory.Langlands.TensorFactor

open CategoryTheory.Langlands

open scoped Ac

variable {B : Ac} {R : Ac} {V : Ac} [Tensor B] [Abel V] [Tensor V] [Abel R] [Tensor R]
  [TensorExact R] {F : TFun B R}
variable {g h : TFun R V}

def cell (b : AI h.toAF g.toAF) (X Y) : Mor (h (X ⊗ₒ Y)) (g (X ⊗ₒ Y)) :=
  (h.mul X Y).inv ≫ₐ (b.app X).hom ⊗ₐ (b.app Y).hom ≫ₐ (g.mul X Y).hom

omit [Abel V] [Abel R] [TensorExact R] in
lemma cell_mul (b : AI h.toAF g.toAF) (X Y) :
    (h.mul X Y).hom ≫ₐ cell b X Y =
      (b.app X).hom ⊗ₐ (b.app Y).hom ≫ₐ (g.mul X Y).hom := by
  rw [cell, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]

omit [Abel R] [TensorExact R] in
lemma cell_nat (b : AI h.toAF g.toAF) {X X' Y Y'} (u : Mor X X') (v : Mor Y Y') :
    h.map (u ⊗ₐ v) ≫ₐ cell b X' Y' = cell b X Y ≫ₐ g.map (u ⊗ₐ v) := by
  apply (h.mul X Y).hom_epic.cancel.mp
  rw [← Mor.seq_assoc, ← h.mul_nat, Mor.seq_assoc, cell_mul,
    ← Mor.seq_assoc, tMap_seq_tMap, b.natural, b.natural, tMap_seq,
    Mor.seq_assoc, g.mul_nat, ← Mor.seq_assoc, ← cell_mul, Mor.seq_assoc]

lemma cell_ext (d : F.SubquotDense) (eh : h.Exact) (eg : g.Exact)
    (b : AI h.toAF g.toAF)
    (hb : ∀ X Y, (b.app (F X ⊗ₒ F Y)).hom = cell b (F X) (F Y)) (X Y : R) :
    (b.app (X ⊗ₒ Y)).hom = cell b X Y := by
  obtain ⟨U,C,i,p,hi,hp⟩ := d X
  obtain ⟨W,D,j,q,hj,hq⟩ := d Y
  have epi : (p ⊗ₐ q).Epic := by
    rw [← wr_seq_wl]
    exact ((tRight_exact D).map_epic hp).seq ((tLeft_exact X).map_epic hq)
  have mono : (i ⊗ₐ j).Monic := by
    rw [← wr_seq_wl]
    exact ((tRight_exact D).map_monic hi).seq ((tLeft_exact (F U)).map_monic hj)
  have k : (b.app (C ⊗ₒ D)).hom = cell b C D := by
    rw [← (eg.map_monic mono).cancel, ← b.natural, hb, cell_nat]
  rw [← (eh.map_epic epi).cancel, b.natural, cell_nat, k]

public theorem _root_.OAI.NumberTheory.Langlands.AF.SubquotDense.exists_tensor_iso
    (d : F.SubquotDense) (eh : h.Exact) (eg : g.Exact)
    (i : TI (F.seq h) (F.seq g))
    (hi : ∀ {X} (p : Sb (F X)), (i.app X).hom.push (h.sub p) = g.sub p) :
    ∃ b : TI h g, ∀ X, b.app (F X) = i.app X := by
  obtain ⟨b,hb⟩ := d.exists_ai eh eg i.toAI hi
  have k (X Y) : (b.app (F X ⊗ₒ F Y)).hom = cell b (F X) (F Y) := by
    rw [← (h.mul (F X) (F Y)).hom_epic.cancel, cell_mul, hb, hb]
    have mono := (g.iso (F.mul X Y)).hom_monic
    change (g.map (F.mul X Y).hom).Monic at mono
    rw [← mono.cancel, Mor.seq_assoc, Mor.seq_assoc, ← b.natural, hb, ← Mor.seq_assoc]
    exact i.mul X Y
  refine ⟨⟨⟨b,?_⟩, ?_⟩,hb⟩
  · intro X Y
    rw [cell_ext d eh eg b k, cell_mul]
  · have mono := (g.iso F.unit).hom_monic
    change (g.map F.unit.hom).Monic at mono
    rw [← mono.cancel, Mor.seq_assoc, ← b.natural, hb, ← Mor.seq_assoc]
    exact i.unit

end OAI.NumberTheory.Langlands.TensorFactor
