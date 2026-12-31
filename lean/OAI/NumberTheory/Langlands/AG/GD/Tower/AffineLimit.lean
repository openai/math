module

public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.GD.CanNet
public import OAI.NumberTheory.Langlands.AG.InvSystem.System

/-! # Groupoid towers -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.GD
open Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι] {X : Space k}

/-- A tower of groupoids over an inverse system of spaces. -/
structure Tower (G : GD X) {S : InvSystem k ι} (π : ∀ i, X ⟶ S.obj i) where
  stage (i : ι) : GD (S.obj i)
  proj (i : ι) : Map G (stage i) (π i)
  map {i j} (a : i ≤ j) : Map (stage j) (stage i) (S.map a)
  comm {i j} (a : i ≤ j) : (proj j).arr ≫ (map a).arr = (proj i).arr
  trans {i j l} (a : i ≤ j) (b : j ≤ l) :
    (map b).arr ≫ (map a).arr = (map (a.trans b)).arr

variable {G : GD X} {S : InvSystem k ι} {π : ∀ i, X ⟶ S.obj i}

structure Tower.IsAffineLimit (T : G.Tower π) : Prop where
  limit : S.IsLimit π
  transition {i j} (a : i ≤ j) : Affine (S.map a)
  proj (i : ι) : (T.proj i).Cart
  map {i j} (a : i ≤ j) : (T.map a).Cart

end OAI.NumberTheory.Langlands.AG.GD
