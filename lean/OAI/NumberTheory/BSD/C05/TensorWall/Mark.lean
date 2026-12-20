module
public import OAI.NumberTheory.BSD.C05.TensorWall.Defs
public import OAI.NumberTheory.BSD.C04.Wall.Marker
public import OAI.NumberTheory.BSD.C05.Mark.Basic

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.TensorWall

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [StarRing R] [TrivialStar R] [Algebra R ℝ] {C : Stage} [C.Tensor]

/-- Marker payload on a tensor wall system. -/
structure Mark (W : TensorWall R C) (M : MarkAlg) (K : C.Scalars Kalg) where
  act {ι : Type} [Finite ι] : MarkerAct M (Herm.castAdd R) (W.sys ι).obj
  linear (ι : Type) [Finite ι] : (act (ι := ι)).Linear K
  commutes (ι : Type) [Finite ι] : act.Commutes (W.sys ι).D
  cover (ι : Type) [Finite ι] : (act (ι := ι)).Cover
  reindex_nat {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) (a : M.Lbl ι) {A A' : Herm ι R} {B B' : Herm κ R}
      (h : A.reindex e = B) (h' : A'.reindex e = B') (ha : A + a.wt.cast R = A') :
    (W.reindex e h').hom ∘ₒ (act a).run A A' =
      (act (a.pad e.toEmbedding)).run B B' ∘ₒ (W.reindex e h).hom
  split_nat {ι κ : Type} [Finite ι] [Finite κ]
      (a : M.Lbl ι) (b : M.Lbl κ)
      {A A' : Herm ι R} {B B' : Herm κ R} {S S' : Herm (ι ⊕ κ) R}
      (h : A.block B = S) (h' : A'.block B' = S')
      (ha : A + a.wt.cast R = A') (hb : B + b.wt.cast R = B') :
    (W.split h').hom ∘ₒ (act (a.pad .inl * b.pad .inr)).run S S' =
      (act a).run A A' ⊗ₕ (act b).run B B' ∘ₒ (W.split h).hom

end OAI.NumberTheory.BSD.TensorWall
