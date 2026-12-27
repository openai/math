module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.Bound

universe v u₀

namespace BSD


/-- Designation of good (controlled/tame) families. -/
structure TameSys (C : Type u₀) [Category.{v} C] where
  GoodObj {I : Type} (u : I → ℝ) (X : I → C) : Prop
  GoodMap {I : Type} (u : I → ℝ) {X Y : I → C} (f : ∀ i, X i ⟶ Y i) : Prop

namespace TameSys

variable {C : Type u₀} [Category.{v} C] [Preadditive C]

/-- Closure properties. -/
class Law (T : TameSys C) : Prop where
  obj_reindex {I J} {u} {X : I → C} (h : T.GoodObj u X) (e : J → I) :
    T.GoodObj (fun j => u (e j)) (fun j => X (e j))
  obj_mono {I} {u u'} {X : I → C} (h : T.GoodObj u X) (hu : Poly u' u) : T.GoodObj u' X
  obj_empty {I} [IsEmpty I] {u} {X : I → C} : T.GoodObj u X
  obj_glue {I} {u : I → ℝ} {X : I → C} (p : I → Prop)
    (h : T.GoodObj (fun i : {i // p i} => u i) (fun i => X i))
    (h' : T.GoodObj (fun i : {i // ¬p i} => u i) (fun i => X i)) :
    T.GoodObj u X

  reindex {I J} {u} {X Y : I → C} {f : ∀ i, X i ⟶ Y i} (h : T.GoodMap u f) (e : J → I) :
    T.GoodMap (fun j => u (e j)) (fun j => f (e j))
  mono {I} {u u'} {X Y : I → C} {f : ∀ i, X i ⟶ Y i}
    (h : T.GoodMap u f) (hu : Poly u' u) : T.GoodMap u' f
  glue {I} {u : I → ℝ} {X Y : I → C} {f : ∀ i, X i ⟶ Y i} (p : I → Prop)
    (h : T.GoodMap (fun i : {i // p i} => u i) (fun i => f i))
    (h' : T.GoodMap (fun i : {i // ¬p i} => u i) (fun i => f i)) :
    T.GoodMap u f

  zero {I} {u} {X Y : I → C} : T.GoodMap u (fun i => (0 : X i ⟶ Y i))
  id {I} {u} {X : I → C} (h : T.GoodObj u X) : T.GoodMap u (fun i => 𝟙 (X i))
  neg {I} {u} {X Y : I → C} {f : ∀ i, X i ⟶ Y i} (h : T.GoodMap u f) :
    T.GoodMap u (fun i => -f i)
  add {I} {u} {X Y : I → C} {f g : ∀ i, X i ⟶ Y i}
    (h : T.GoodMap u f) (h' : T.GoodMap u g) :
    T.GoodMap u (fun i => f i + g i)
  comp {I} {u} {X Y Z : I → C} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (h : T.GoodMap u f) (h' : T.GoodMap u g) :
    T.GoodMap u (fun i => f i ≫ g i)
  sum {I} {u} {X Y : I → C} {J : I → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → (X i ⟶ Y i)} (hc : Moderate u fun i => Fintype.card (J i))
    (h : T.GoodMap (fun p : Σ i, J i => u p.1) (fun p => f p.1 p.2)) :
    T.GoodMap u (fun i => ∑ j, f i j)
  chain_pos {I} {u} {n : I → ℕ} {X : ∀ i, Fin (n i + 1) → C}
    {f : ∀ i j, X i (src j) ⟶ X i (tgt j)}
    (hn : Poly u fun i => n i) (hpos : ∀ i, 0 < n i)
    (h : T.GoodMap (fun p : Σ i, Fin (n i) => u p.1) (fun p => f p.1 p.2)) :
    T.GoodMap u (fun i => chain (X := X i) (f i))

namespace GoodMap
export Law (reindex mono glue zero id neg add comp sum chain_pos)
end GoodMap

variable {T : TameSys C} {I : Type} {u u' : I → ℝ} {X Y : I → C}

omit [Preadditive C] in
theorem GoodObj.congr (h : T.GoodObj u X) (he : ∀ i, X i = Y i) : T.GoodObj u Y :=
  funext he ▸ h

omit [Preadditive C] in
theorem GoodMap.congr {f g : ∀ i, X i ⟶ Y i} (h : T.GoodMap u f)
    (he : ∀ i, f i = g i) : T.GoodMap u g :=
  funext he ▸ h

variable [T.Law]

namespace GoodObj
export Law (id)

theorem reindex (h : T.GoodObj u X) {J} (e : J → I) :
    T.GoodObj (fun j => u (e j)) (fun j => X (e j)) :=
  Law.obj_reindex h e

theorem mono (h : T.GoodObj u X) (hu : Poly u' u) : T.GoodObj u' X :=
  Law.obj_mono h hu

theorem empty [IsEmpty I] : T.GoodObj u X :=
  Law.obj_empty

theorem glue (p : I → Prop)
    (h : T.GoodObj (fun i : {i // p i} => u i) (fun i => X i))
    (h' : T.GoodObj (fun i : {i // ¬p i} => u i) (fun i => X i)) :
    T.GoodObj u X :=
  Law.obj_glue p h h'

end GoodObj

namespace GoodMap

theorem sub {f g : ∀ i, X i ⟶ Y i} (h : T.GoodMap u f) (h' : T.GoodMap u g) :
    T.GoodMap u (fun i => f i - g i) :=
  (h.add h'.neg).congr fun _ => (sub_eq_add_neg ..).symm

end GoodMap

end TameSys
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
