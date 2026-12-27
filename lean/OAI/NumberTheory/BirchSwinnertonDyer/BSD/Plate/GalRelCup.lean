module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Hom.GalRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber

/-!
# Galois comparisons: relative cup

Compatibility of `j.relGal` with relative times absolute cup.

-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

namespace Theory

variable {C : Type*} [Category* C] {X Y : C}

-- As in Sing.relCupWith
def Pair.wet {T : Theory C} (p : T.Pair T T) (j : X ⟶ Y) :
    (T.pull j).Fiber.Pair (T.obj Y) (T.pull j).Fiber :=
  .mk'
    (fun x y => (p.app Y x.1 y, p.app X x.2 (T.pull j y)))
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)
    (by
      intro k l x y hx hy
      obtain ⟨h₁,h₂⟩ := (DG.Hom.Fiber.deg_iff _).mp hx
      refine (DG.Hom.Fiber.deg_iff _).mpr ⟨(p.app Y).deg h₁ hy, ?_⟩
      exact ((p.app X).deg h₂ ((T.pull j).deg₀ hy)).cast (by omega))
    (by
      intro x y
      ext
      · simp
      · simp [p.natural,sub_eq_add_neg]
        abel)

variable (j : X ⟶ Y)

lemma wet_app {T U : Theory C} (p : T.Pair T T) (q : U.Pair U U)
    (i : T.Hom U) (h : p.CommSq q i i i) (x y) :
    i.eval (.pair j) (p.wet j x y) = q.wet j (i.eval (.pair j) x) (i.app Y y) := by
  rw [i.eval_pair₀, i.eval_pair₀]
  refine Prod.ext (h Y _ _) ?_
  change _ = q.app X (i.app X x.2) (U.pull j (i.app Y y))
  rw [← i.natural]
  exact h X _ _


lemma onH {A B C A' B' C' : DG}
    {p : A.Pair B C} {p' : A'.Pair B' C'}
    {i : A.Hom A'} {j : B.Hom B'} {k : C.Hom C'}
    (h : ∀ x y, k (p x y) = p' (i x) (j y)) (x y) :
    k.H (p.H x y) = p'.H (i.H x) (j.H y) := by
  induction x using DG.H_induction
  induction y using DG.H_induction
  simp only [DG.Hom.H_cl,DG.Pair.H_cl]
  exact DG.cl_congr (h _ _)

def PairRule.relative : PairRule (.pair j) (.of Y) (.pair j) where
  pair _ p := (p.wet j).H
  comm _ _ p q i h :=
    onH (i := i.eval (.pair j)) (j := i.app Y) (wet_app j p q i h)


end Theory

open Sing

variable {R k : Type} [CommRing R]
variable [Field k] [IsAlgClosed k]
variable {X Y : QP R} (j : X ⟶ Y)

namespace QP.Hom


variable (r : R →+* k) (σ τ : k →+* ℂ)
variable (A : Type) [CommRing A] [GalTag A]

lemma relGal_bRelCup :
    ∀ x y,
      j.relGal A r σ τ (bRelCup (j.cont (σ.comp r)) A x y) =
        bRelCup (j.cont (τ.comp r)) A (j.relGal A r σ τ x) (Y.gal A r σ τ y) :=
  (Theory.PairRule.relative j).gal_ptPair r σ τ A


end QP.Hom

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
