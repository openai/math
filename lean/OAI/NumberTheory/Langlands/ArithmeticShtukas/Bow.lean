module

public import OAI.NumberTheory.Langlands.TriCat

/-!
# Bows: the full-arrow package of a path

Common bookkeeping for detection/visibility. Fresh supports are intended to
be intrinsic to the operation, e.g., by shifting old ingredients into a
payload reservoir.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory

/-- Typically, a full arrow `β` of exact endofunctors, the source a passive
operation `A`, target a transfer operation `T`. -/
structure Bow (C : TriCat.{0}) where
  A : C ⥤ C
  T : C ⥤ C
  β : A ⟶ T
  exactA : TriCat.Exact A
  exactT : TriCat.Exact T

namespace Bow

variable {C : TriCat.{0}}

instance : One (Bow C) where
  one := ⟨𝟭 _,𝟭 _,𝟙 _,fun _ _ _ _ _ t => t,fun _ _ _ _ _ t => t⟩

/-- Composition in path order: apply `a` first. -/
instance : Mul (Bow C) where
  mul a b := ⟨a.A ⋙ b.A, a.T ⋙ b.T, NatTrans.hcomp a.β b.β,
    fun _ _ _ _ _ t => b.exactA (a.exactA t), fun _ _ _ _ _ t => b.exactT (a.exactT t)⟩

variable (a b c : Bow C)

lemma mul_beta (X) :
    (a*b).β.app X = b.A.map (a.β.app X) ≫ b.β.app (a.T.obj X) :=
  NatTrans.hcomp_app' _ _ _

lemma mul_beta' (X) :
    (a*b).β.app X = b.β.app (a.A.obj X) ≫ b.T.map (a.β.app X) :=
  NatTrans.hcomp_app _ _ _

lemma mk_congr {A T : C ⥤ C} {hA : TriCat.Exact A} {hT : TriCat.Exact T} {u v : A ⟶ T}
    (e : ∀ X, u.app X = v.app X) : mk A T u hA hT = mk A T v hA hT := by
  congr 1
  ext
  exact e _

instance : Monoid (Bow C) where
  mul_assoc a b c := by
    apply mk_congr
    intro X
    change ((a.β.hcomp b.β).hcomp c.β).app X = (a.β.hcomp (b.β.hcomp c.β)).app X
    simp only [NatTrans.hcomp_app, Functor.comp_obj, Functor.comp_map, Functor.map_comp,
      Category.assoc]
  mul_one a := by
    apply mk_congr
    intro X
    exact NatTrans.hcomp_id_app (H := 𝟭 _) a.β X
  one_mul a := by
    apply mk_congr
    intro X
    exact NatTrans.id_hcomp_app (H := 𝟭 _) a.β X

@[simp] lemma one_A : (1 : Bow C).A = 𝟭 _ := rfl
@[simp] lemma one_T : (1 : Bow C).T = 𝟭 _ := rfl
@[simp] lemma mul_A : (a*b).A = a.A ⋙ b.A := rfl
@[simp] lemma mul_T : (a*b).T = a.T ⋙ b.T := rfl

end Bow
end OAI.NumberTheory.Langlands.ArithmeticShtukas
