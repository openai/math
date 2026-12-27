module

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Scene

/-!
# Twist functors on diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C]

variable {X Y : T ⥤ C}

def twFunctor (d : T) : (T ⥤ C) ⥤ (T ⥤ C) where
  obj X := tw X d
  map f := twMap f d
  map_id _ := rfl
  map_comp _ _ := rfl

instance [Abelian C] (d : T) : PreservesFiniteLimits (twFunctor (C := C) d) :=
  inferInstanceAs (PreservesFiniteLimits ((Functor.whiskeringLeft T T C).obj (Sat.translate d)))

instance [Abelian C] (d : T) : PreservesFiniteColimits (twFunctor (C := C) d) :=
  inferInstanceAs (PreservesFiniteColimits ((Functor.whiskeringLeft T T C).obj (Sat.translate d)))

instance (f : X ⟶ Y) [IsIso f] (d : T) : IsIso (twMap f d) :=
  (twFunctor d).map_isIso f

instance isIso_inMul_zero (X : T ⥤ C) : IsIso (inMul X 0) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro t
  let e : t + -((0 : Cut T) : T) = t := by simp
  exact X.map_isIso (eqToHom e)

/-- Split a down twist. -/
def inSplit (X : T ⥤ C) (p q : Cut T) :
    tw X (-((p + q : Cut T) : T)) ≅ tw (tw X (-(q : T))) (-(p : T)) :=
  NatIso.ofComponents (fun t =>
    X.mapIso (eqToIso (show t + -((p + q : Cut T) : T) =
      t + -(p : T) + -(q : T) by rw [add_assoc, ← neg_add]; rfl)))
    fun {s t} f => by
      erw [Functor.mapIso_hom, Functor.mapIso_hom]
      dsimp [tw]
      erw [← X.map_comp, ← X.map_comp]
      rfl

@[reassoc]
lemma inSplit_mul (X : T ⥤ C) (p q : Cut T) :
    (inSplit X p q).hom ≫ twMap (inMul X q) (-(p : T)) ≫ inMul X p =
      inMul X (p + q) := by
  ext t
  dsimp [inSplit, twMap, inMul, tw]
  erw [← X.map_comp, ← X.map_comp]
  rfl

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
