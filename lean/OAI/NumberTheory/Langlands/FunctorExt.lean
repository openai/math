module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Strict equality of functors

By pointwise equality of components. Particularly useful when the object maps are defeq.
-/

public section

namespace OAI.NumberTheory.Langlands

variable {C D : Ac}

theorem AF.hext {F G : AF C D}
    (ho : ∀ X, F X = G X)
    (hm : ∀ {X Y} (f : Mor X Y), HEq (F.map f) (G.map f)) : F = G := by
  cases F; cases G
  have := funext ho
  dsimp at this
  subst this
  have := funext fun X => funext fun Y => funext fun f => eq_of_heq (@hm X Y f)
  dsimp at this
  subst this
  rfl

theorem STFun.hext [SemTensor C] [SemTensor D] {F G : STFun C D}
    (ho : ∀ X, F X = G X)
    (hm : ∀ {X Y} (f : Mor X Y), HEq (F.map f) (G.map f))
    (ht : ∀ X Y, HEq (F.mul X Y) (G.mul X Y)) : F = G := by
  cases F; cases G
  have := AF.hext ho hm
  dsimp at this
  subst this
  have := funext fun X => funext fun Y => eq_of_heq (ht X Y)
  dsimp at this
  subst this
  rfl

theorem TFun.hext [Tensor C] [Tensor D] {F G : TFun C D}
    (ho : ∀ X, F X = G X)
    (hm : ∀ {X Y} (f : Mor X Y), HEq (F.map f) (G.map f))
    (ht : ∀ X Y, HEq (F.mul X Y) (G.mul X Y))
    (hu : HEq F.unit G.unit) : F = G := by
  have hs : F.toSTFun = G.toSTFun := STFun.hext ho hm ht
  cases F; cases G
  dsimp at hs
  subst hs
  have := eq_of_heq hu
  dsimp at this
  subst this
  rfl

end OAI.NumberTheory.Langlands
