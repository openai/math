module

import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.Ac.Quiver.Tensor
public import OAI.CategoryTheory.Langlands.Arrow
public import OAI.CategoryTheory.Langlands.Projection.TensorProjection
public import OAI.CategoryTheory.Langlands.BiexactTensor

/-!
# Taking kernels of a projection formula
-/

public noncomputable section

namespace OAI.CategoryTheory.Langlands.Projection

open NumberTheory.Langlands

open scoped Ac
open Arrow

variable {A C D : Ac} [Tensor A] [Tensor C] [Tensor D]
  {i : TFun A C} {j : TFun A D} {F : AF C (Arrow D)}
  (P : Projection i (j.seq (shape.constT D)) F)

section

@[simp]
theorem eval_mul_hom (v) (a b : A) :
    (shape.eval v).map ((j.seq (shape.constT D)).mul a b).hom = (j.mul a b).hom :=
  Mor.aid_seq _

@[simp]
theorem eval_unit_inv (v) :
    (shape.eval v).map (j.seq (shape.constT D)).unit.inv = j.unit.inv :=
  Mor.seq_aid _

@[expose] def eval (v : Bool) : Projection i j (F.seq (shape.eval v)) where
  move X a := (shape.eval v).iso (P.move X a)
  natural f g := congrArg (shape.eval v).map (P.natural f g)
  assoc X a b := by
    have h := congrArg (shape.eval v).map (P.assoc X a b)
    rw [AF.map_seq, AF.map_seq _ _ (_ ◁ₐ _ ≫ₐ _), AF.map_seq _ (_ ◁ₐ _),
      Ac.Quiver.eval_map_tensor _ _ (_ : Mor (_ ⊗ₒ _) _), eval_mul_hom] at h
    exact h
  unit X := by
    have h := congrArg (shape.eval v).map (P.unit X)
    rw [AF.map_seq (shape.eval v) (_ ◁ₐ _), Ac.Quiver.eval_map_tensor, eval_unit_inv] at h
    exact h

theorem eval_move_hom (v X a) :
    ((P.eval v).move X a).hom = (shape.eval v).map (P.move X a).hom := rfl

end

variable [Abel D] [TensorExact D]


private def kerMul (X : Arrow D) (a : D) :
    IsoA (ker X ⊗ₒ a) (ker (X ⊗ₒ const D a)) :=
  ((tRight_exact a).map_monic (inc_monic X)).iso (inc_monic _) (by
    rw [((tRight_exact a).map_exact (exact_inc X)).range, (exact_inc _).range]
    rfl)

private theorem kerMul_inc (X : Arrow D) (a : D) :
    (kerMul X a).hom ≫ₐ inc _ = inc X ▷ₐ a :=
  Mor.Monic.iso_hom ..

private def kerMove (X a) :
    IsoA (ker (F X) ⊗ₒ j a) (ker (F (X ⊗ₒ i a))) :=
  (kerMul (F X) (j a)).trans (ker.iso (P.move X a))

private theorem kerMove_inc (X a) :
    (P.kerMove X a).hom ≫ₐ inc _ =
      inc (F X) ▷ₐ j a ≫ₐ ((P.eval false).move X a).hom := by
  rw [kerMove, IsoA.trans_hom, AF.iso_hom, Mor.seq_assoc, ker_map_inc, ← Mor.seq_assoc]
  erw [kerMul_inc]
  rfl

omit [TensorExact D] in
private theorem slide {X Y : Arrow D} {a b : D} (f : Mor X Y) (g : Mor a b) :
    ker.map f ⊗ₐ g ≫ₐ inc Y ▷ₐ b =
    inc X ▷ₐ a ≫ₐ src.map f ⊗ₐ g := by simp [tMap_seq_tMap]

/-- Projection formula on passing to kernels. -/
def kernels : Projection i j (F.seq ker) where
  move := P.kerMove
  natural {X Y a b} f g := by
    apply (inc_monic _).cancel.mp
    rw [Mor.seq_assoc, kerMove_inc, AF.seq_map, ← Mor.seq_assoc,
      slide, Mor.seq_assoc]
    erw [(P.eval false).natural f g,
      ← Mor.seq_assoc, ← kerMove_inc, Mor.seq_assoc, AF.seq_map, ← ker_map_inc]
    rw [Mor.seq_assoc]
    rfl
  assoc X a b := by
    apply (inc_monic _).cancel.mp
    rw [Mor.seq_assoc, Mor.seq_assoc, AF.seq_map, ker_map_inc, ← Mor.seq_assoc _ (inc _),
      kerMove_inc, Mor.seq_assoc, ← Mor.seq_assoc (_ ▷ₐ _), tMap_seq_tMap, kerMove_inc]
    have H := (P.eval false).assoc X a b
    rw [tMap_seq, Mor.seq_assoc]
    erw [H]
    simp only [AF.seq_obj]
    rw [← Mor.seq_assoc, tAssoc_nat, tMap_aid]
    simp only [Mor.seq_assoc, kerMove_inc]
    simp only [← Mor.seq_assoc (_ ⊗ₐ _) (_ ⊗ₐ _), tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq]
  unit X := by
    apply (inc_monic _).cancel.mp
    rw [Mor.seq_assoc, AF.seq_map, ker_map_inc, ← Mor.seq_assoc, kerMove_inc, Mor.seq_assoc]
    erw [(P.eval false).unit X]
    simp only [AF.seq_obj]
    rw [Mor.seq_assoc, ← tRUnit_nat]
    simp only [← Mor.seq_assoc, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq]

theorem kernels_move_inc (X a) :
    (P.kernels.move X a).hom ≫ₐ inc _ =
      inc (F X) ▷ₐ j a ≫ₐ src.map (P.move X a).hom :=
  P.kerMove_inc ..

variable {P} {G : AF C (Arrow D)} {Q : Projection i (j.seq (shape.constT D)) G}
  {t : AT F G}

omit [TensorExact D] [Abel D] in
theorem Compatible.eval (h : P.Compatible Q t) (v) :
    (P.eval v).Compatible (Q.eval v) (t.post (shape.eval v)) :=
  fun X a => congrArg (shape.eval v).map (h X a)

theorem Compatible.kernels (h : P.Compatible Q t) :
    P.kernels.Compatible Q.kernels (t.post ker) := by
  intro X a
  apply (inc_monic _).cancel.mp
  simp only [AT.post_app, Mor.seq_assoc, kernels_move_inc, ker_map_inc]
  rw [← Mor.seq_assoc, slide, Mor.seq_assoc]
  have e := congrArg src.map (h X a)
  rw [AF.map_seq, AF.map_seq, Ac.Quiver.eval_map_tensor, AF.map_aid] at e
  erw [e]
  rw [← Mor.seq_assoc, ← kernels_move_inc, Mor.seq_assoc]

end OAI.CategoryTheory.Langlands.Projection
