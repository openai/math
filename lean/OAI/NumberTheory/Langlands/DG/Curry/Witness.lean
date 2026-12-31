module

public import OAI.NumberTheory.Langlands.DG.Curry.Maps

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Curry

open Shape Shape.Box Diag

variable {K L : Shape} {D : DGCat} {f g h : K.Obj → Diag L D}


/-- Indexed functor data. -/
structure Indexed {A B : DGCat} {I : Type*} (s : I → A.Obj) (t : I → B.Obj) where
  map (x y : I) : Chain (A.hom (s x) (s y)) (B.hom (t x) (t y))
  id (x) : map x x (A.id (s x)) = B.id (t x)
  comp (x y z) (q : A.hom (s y) (s z)) (p : A.hom (s x) (s y)) :
    map x z (A.comp q p) = B.comp (map y z q) (map x y p)

variable {I : Type*}

def OutSpec (s : I → Diag K (L ⤇ D)) (t : I → Diag (K.tensor L) D) : Prop :=
  (∀ x {i k j l} (a : K.edge i k), K.eps a = 0 → ∀ b : L.edge j l,
    (t x).on (pair K L a b) ≍ eval ((s x).on a) b) ∧
  (∀ x i {j l} (b : L.edge j l), (t x).on (pair K L (K.point i) b) ≍ ((s x).ob i).on b) ∧
  ∃ w : Indexed s t, ∀ x y (p) {i k j l} (a : K.edge i k) (b : L.edge j l),
    eval (w.map x y p) (pair K L a b) ≍ eval (eval p a) b


def InSpec (s : I → Diag K (L ⤇ D)) (t : I → Diag (K.tensor L) D) : Prop :=
  (∀ x {i k j l} (a : K.edge i k), K.eps a = 0 → ∀ b : L.edge j l,
    eval ((s x).on a) b ≍ (t x).on (pair K L a b)) ∧
  ∃ w : Indexed t s, ∀ x y (p) {i k j l} (a : K.edge i k) (b : L.edge j l),
    eval (eval (w.map x y p) a) b ≍ eval p (pair K L a b)

variable (F : I → K.Obj → Diag L D) (u : ∀ x, InD (F x)) (v : ∀ x, OutD (F x))
  (H : ∀ x, Matches (u x) (v x))
include H

theorem outSpec : OutSpec (fun x => (u x).out) (fun x => (v x).out) := by
  refine ⟨?_,?_, ⟨fun x y => outward (H x) (H y), fun x => id_out (H x),
    fun x y z => comp_out (H x) (H y) (H z)⟩, ?_⟩
  · intro x _ _ _ _ a h b; exact heq_of_eq (on_ker (H x) a h b)
  · intro x i _ _ b; exact heq_of_eq (on_pt (H x) i b)
  · intro x y p _ _ _ _ a b; exact heq_of_eq (eval_out (H x) (H y) p a b)

theorem inSpec : InSpec (fun x => (u x).out) (fun x => (v x).out) := by
  refine ⟨?_, ⟨fun x y => inward (H x) (H y), fun x => id_in (H x),
    fun x y z => comp_in (H x) (H y) (H z)⟩, ?_⟩

  · intro x _ _ _ _ a h b; exact heq_of_eq (on_ker (H x) a h b).symm
  · intro x y p _ _ _ _ a b; exact heq_of_eq (eval_in (H x) (H y) p a b)

end Curry
end OAI.NumberTheory.Langlands.DG
