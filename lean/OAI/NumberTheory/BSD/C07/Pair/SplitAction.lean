module
public import OAI.NumberTheory.BSD.C07.Horiz.Action
public import OAI.NumberTheory.BSD.C07.Pair.BoardSplit
public import OAI.NumberTheory.BSD.C07.Melt.RightComm
import OAI.NumberTheory.BSD.Cat.Pt

/-!
# Splitting off spectators: actions

Swap the horizontal blocks; naturality for a generic vertical endomorphism;
naturality for a single-axis marker operator with spectator identified.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C07
open AC Bundle

variable {η α β : Type}

/-- Split off one axis on the left. Computes forward on both sides. -/
@[implicit_reducible]
def axisSplit (i : η) : Unit ⊕ {j : η // j ≠ i} ≃ η := by
  classical
  exact (Equiv.sumComm _ _).trans
    ((Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe i))

@[simp] theorem axisSplit_inl (i : η) (x : Unit) : axisSplit i (.inl x) = i := rfl
@[simp] theorem axisSplit_inr (i : η) (j) : axisSplit i (.inr j) = j.val := rfl

variable [Finite η] [Finite α] [Finite β]

section

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (c : η → ℚ)

theorem horizSplit_swap (e : α ⊕ β ≃ η) :
    (horizSplit C c e).trans (braid _ _) =
      horizSplit C c ((Equiv.sumComm _ _).trans e) := by
  apply Iso.ext
  simp only [horizSplit, horizObj, tensor_obj, tens_obj, Iso.trans_obj,
    tensorEquiv_obj, Iso.symm_obj, tensorSum_obj, braid_obj]
  refine Obj.TPt.test_iso (.tensor fun _ => .all) ?_
  intro x
  erw [Obj.Iso.trans_pt, Obj.Iso.trans_pt, Obj.Iso.trans_pt]
  erw [Obj.tensorEquiv_symm_pt, Obj.tensorSum_pt, Obj.braid_pt,
    Obj.tensorEquiv_symm_pt, Obj.tensorSum_pt]
  rfl

end

section
open Horiz
variable {A : AC} [A.Tensor] (C : A.Coord ⊤)
  {a b : η → ℚ}

/-- Identify horizontal objects by pointwise equality of widths. -/
@[implicit_reducible]
def horizCast (h : ∀ i, a i = b i) : horizObj C a ≅ᵦ horizObj C b :=
  (funext h) ▸ Iso.refl (horizObj C a)

@[simp] theorem horizCast_refl (a : η → ℚ) :
    horizCast C (fun i => Eq.refl (a i)) = Iso.refl _ := rfl

variable [PlainAPI] [UnaryAPI] [OKAPI] [MarkAPI]
  (F : Geo) {z : Axis}

theorem tensor_Zop_one (hz : z.div = true) (h : ∀ i, a i = b i) :
    Hom.tensor (fun i => Zop C F z (a i) (b i) 1) = (horizCast C h).hom := by
  obtain rfl : a = b := funext h
  simp only [Zop_one C F hz]
  exact tensor_id _

variable (e : α ⊕ β ≃ η)

theorem horizSplit_op (hz : z.div = true) (k : α) (s : MarkVal)
    (h : ∀ i, a (e (.inr i)) = b (e (.inr i))) :
    (horizSplit C b e).hom ∘ᵦ horizOp C F z (e (.inl k)) a b s =
      horizOp C F z k (fun i => a (e (.inl i))) (fun i => b (e (.inl i))) s ⊗ₕᵦ
        (horizCast C h).hom ∘ᵦ (horizSplit C a e).hom := by
  classical
  rw [horizOp_def, horizOp_def, horizSplit_nat]
  simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, reduceCtorEq, ite_false]
  rw [tensor_Zop_one C F hz h]

theorem horizSplit_op' (hz : z.div = true) (k : β) (s : MarkVal)
    (h : ∀ i, a (e (.inl i)) = b (e (.inl i))) :
    (horizSplit C b e).hom ∘ᵦ horizOp C F z (e (.inr k)) a b s =
      (horizCast C h).hom ⊗ₕᵦ
        horizOp C F z k (fun i => a (e (.inr i))) (fun i => b (e (.inr i))) s ∘ᵦ
        (horizSplit C a e).hom := by
  classical
  rw [horizOp_def, horizOp_def, horizSplit_nat]
  simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, reduceCtorEq, ite_false]
  rw [tensor_Zop_one C F hz h]

end

namespace Board

variable [_root_.OAI.NumberTheory.BSD.RFClosed]
variable {S : ArithSys} {E : Geo} {κ : Type} [Finite κ]
  (T : Board S E κ η) (e : α ⊕ β ≃ η)

theorem split_swap :
    (T.split e).trans (rightComm T.vert _ _) =
      T.split ((Equiv.sumComm _ _).trans e) := by
  apply Iso.hom_injective
  rw [← (assoc T.vert (T.right e) (T.left e).horiz).cancel_left,
    Iso.trans_hom, ← Hom.comp_assoc, assoc_rightComm, Hom.comp_assoc, assoc_split,
    Hom.tens_comp_tens, Hom.id_comp, ← Iso.trans_hom, horizSplit_swap]
  exact (T.assoc_split _).symm

theorem split_vertical (f : T.vert.fiber ⟶ₒ T.vert.fiber) :
    (T.split e).fiber.hom ∘ₒ f ⊗ₕ T.horiz.fiber.id =
      (f ⊗ₕ (T.left e).horiz.fiber.id) ⊗ₕ (T.right e).fiber.id ∘ₒ (T.split e).fiber.hom := by
  simp only [split, Iso.trans_fiber, Iso.tens_fiber, Iso.refl_fiber, Iso.symm_fiber,
    assoc_fiber, Obj.Iso.trans_hom, Obj.Iso.tens_hom]
  have s : Sq (horizSplit S.coord T.c e).fiber.hom (horizSplit S.coord T.c e).fiber.hom
      T.horiz.fiber.id ((T.left e).horiz.fiber.id ⊗ₕ (T.right e).fiber.id) := by
    rw [Obj.id_tens_id]
    exact Sq.hid _
  exact (((Sq.vid f).tens s).vert (Obj.assoc_sq ..).vinv).w

open Horiz

variable [PlainAPI] [UnaryAPI] [OKAPI] [MarkAPI]
  {E' : Geo} {κ' : Type} [Finite κ'] (T' : Board S E' κ' η)
  (F : Geo) {z : Axis}

theorem split_op (f : T.vert ⟶ᵦ T'.vert)
    (hz : z.div = true) (k : α) (s : MarkVal)
    (h : ∀ i, T.c (e (.inr i)) = T'.c (e (.inr i))) :
    (T'.split e).hom ∘ᵦ f ⊗ₕᵦ horizOp S.coord F z (e (.inl k)) T.c T'.c s =
      (f ⊗ₕᵦ horizOp S.coord F z k (T.left e).c (T'.left e).c s) ⊗ₕᵦ
        (horizCast S.coord h).hom ∘ᵦ (T.split e).hom :=
  split_nat_of_sq e _ _ _ _ (horizSplit_op S.coord F e hz k s h)

theorem split_op' (f : T.vert ⟶ᵦ T'.vert)
    (hz : z.div = true) (k : β) (s : MarkVal)
    (h : ∀ i, T.c (e (.inl i)) = T'.c (e (.inl i))) :
    (T'.split e).hom ∘ᵦ f ⊗ₕᵦ horizOp S.coord F z (e (.inr k)) T.c T'.c s =
      (f ⊗ₕᵦ (horizCast S.coord h).hom) ⊗ₕᵦ
        horizOp S.coord F z k (fun i => T.c (e (.inr i))) (fun i => T'.c (e (.inr i))) s ∘ᵦ
        (T.split e).hom :=
  split_nat_of_sq e _ _ _ _ (horizSplit_op' S.coord F e hz k s h)

end Board
end OAI.NumberTheory.BSD.C07
