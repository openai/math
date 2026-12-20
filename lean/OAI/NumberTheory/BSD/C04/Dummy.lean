module

public import OAI.NumberTheory.BSD.C05.TensorWall.Defs

@[expose] public section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.SymWall

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [StarRing R] [TrivialStar R] [Algebra R ℝ] {C : Stage} {c : ℝ}

/-- One way to adjoin axes of identity width, preserving the old diagram. -/
structure Dummy (W : SymWall R C c) where
  app {ι κ : Type} [Finite ι] [Finite κ] {A : Herm ι R} {B : Herm (ι ⊕ κ) R}
      (h : A.block 1 = B) : W.obj A ≅ₒ W.obj B
  wall {ι κ : Type} [Finite ι] [Finite κ] {A A' : Herm ι R} {B B' : Herm (ι ⊕ κ) R}
      (p : WallPos ι R) (h : A.block 1 = B) (h' : A'.block 1 = B') :
    (app h').hom ∘ₒ (W.D p).run A A' =
      (W.D (p.pad .inl)).run B B' ∘ₒ (app h).hom
  perm {ι ι' κ : Type} [Finite ι] [Finite ι'] [Finite κ]
      {A : Herm ι R} {A' : Herm ι' R} {B : Herm (ι ⊕ κ) R} {B' : Herm (ι' ⊕ κ) R}
      (e : ι ≃ ι') (h : A.block 1 = B) (h' : A'.block 1 = B')
      (ha : A.reindex e = A') (hb : B.reindex (e.sumCongr (.refl κ)) = B') :
    (app h').hom ∘ₒ (W.reindex e ha).hom =
      (W.reindex (e.sumCongr (.refl κ)) hb).hom ∘ₒ (app h).hom

end OAI.NumberTheory.BSD.SymWall
