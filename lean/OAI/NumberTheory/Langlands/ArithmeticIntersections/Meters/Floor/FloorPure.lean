module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor
public import OAI.NumberTheory.Langlands.LabelCat.LabelCatBasic
public import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Flattening the labelled category — pure arrows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open scoped Ac SG

namespace Floor

variable {D : Type} [Finite D] {C : Ac.{0}} [Tensor C]
variable {L : LabelCat C (Shelf D)} (R : LabelCat C Floor)
variable {X Y Z W : L.cat}

open LabelCat

def erase {A s} : Expr C (Shelf D) A s → Expr C Floor A (lot s) :=
  Expr.rec .zero .one (fun _ _ => .atom _ _) (fun _ _ => Expr.sum) (fun _ _ => Expr.mul)

@[instance_reducible] def mat (X : L.cat) : R.cat :=
  ⟨L.base X, lot (L.lab X), erase (Obj.expr X)⟩

lemma mat_pure (p : L.Pure X) : R.Pure (mat R X) := by
  obtain ⟨_,_,e⟩ := X
  change (erase e).IsPure
  change e.IsPure at p
  induction e with
  | zero => exact p
  | one => exact p
  | atom => exact p
  | sum _ _ i j => exact ⟨i p.1, j p.2.1, cl_lot p.2.2⟩
  | mul _ _ i j => exact ⟨i p.1, j p.2⟩

def gloss (x : L.Pure X) (y : L.Pure Y) : Mor X Y →+ Mor (mat R X) (mat R Y) :=
  L.lift x y (fun g => R.single (mat_pure R x) (mat_pure R y) (door g))

lemma gloss_single (x : L.Pure X) (y : L.Pure Y) (g f) :
    gloss R x y (L.single x y g f) =
      R.single (mat_pure R x) (mat_pure R y) (door g) f :=
  L.lift_single ..

variable [L.Law] [R.Law]

lemma gloss_id (x : L.Pure X) : gloss R x x (aid X) = aid _ := by
  rw [aid_eq x, gloss_single]
  exact (aid_eq (mat_pure R x)).symm

lemma gloss_seq (x : L.Pure X) (y : L.Pure Y) (z : L.Pure Z)
    (a : Mor X Y) (b : Mor Y Z) :
    gloss R x z (a ≫ₐ b) = gloss R x y a ≫ₐ gloss R y z b := by
  induction a using L.mor_induction x y with
  | zero => simp
  | add _ _ ia ib => simp only [Mor.add_seq, map_add, ia, ib]
  | single =>
    induction b using L.mor_induction y z with
    | zero => simp
    | add _ _ ia ib => simp only [Mor.seq_add, map_add, ia, ib]
    | single =>
      simp only [gloss_single, single_seq]
      rfl

lemma gloss_tensor (x : L.Pure X) (y : L.Pure Y) (z : L.Pure Z) (w : L.Pure W)
    (a : Mor X Y) (b : Mor Z W) :
    gloss R (x.mul z) (y.mul w) (a ⊗ₐ b) = gloss R x y a ⊗ₐ gloss R z w b := by
  induction a using L.mor_induction x y with
  | zero => simp; rfl
  | add _ _ ia ib => simp only [add_tMap, map_add, ia, ib]; rfl
  | single =>
    induction b using L.mor_induction z w with
    | zero => simp; rfl
    | add _ _ ia ib => simp only [tMap_add, map_add, ia, ib]; rfl
    | single =>
      simp only [gloss_single, single_tensor]
      rfl

end Floor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
