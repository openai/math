module
public import OAI.NumberTheory.BSD.C04.Wall.Defs
public import OAI.NumberTheory.BSD.Cat.Tensor

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [StarRing R] [TrivialStar R] [Algebra R ℝ] (C : Stage)

/-- Wall systems of a fixed factor `c`, equivariant under reindexing. -/
structure SymWall (c : ℝ) where
  sys (ι : Type) [Finite ι] : WallSys ι R C c
  reindex {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) {A : Herm ι R} {B : Herm κ R} (h : A.reindex e = B) :
    (sys ι).obj A ≅ₒ (sys κ).obj B
  reindex_id {ι : Type} [Finite ι] (A : Herm ι R) (h : A.reindex (.refl _) = A) :
    (reindex (.refl _) h).hom = ((sys ι).obj A).id
  reindex_trans {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]
      (e : ι ≃ κ) (f : κ ≃ μ) {A : Herm ι R} {B : Herm κ R} {D : Herm μ R}
      (he : A.reindex e = B) (hf : B.reindex f = D) (h : A.reindex (e.trans f) = D) :
    (reindex (e.trans f) h).hom = (reindex f hf).hom ∘ₒ (reindex e he).hom
  reindex_nat {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) (p : WallPos ι R) {A A' : Herm ι R} {B B' : Herm κ R}
      (h : A.reindex e = B) (h' : A'.reindex e = B') (ha : A + p.weight = A') :
    (reindex e h').hom ∘ₒ ((sys ι).D p).run A A' =
      ((sys κ).D (p.pad e.toEmbedding)).run B B' ∘ₒ (reindex e h).hom

namespace SymWall

variable {R C} {c : ℝ} (W : SymWall R C c) {ι : Type} [Finite ι]

abbrev obj : Herm ι R → C.Obj := (W.sys ι).obj

abbrev D := (W.sys ι).D

end SymWall

variable [C.Tensor]

/-- A tensor wall system, given by binary compatibility data. -/
structure TensorWall extends SymWall R C 1 where
  unit : (sys Empty).obj 0 ≅ₒ C.unit
  split {ι κ : Type} [Finite ι] [Finite κ]
      {A : Herm ι R} {B : Herm κ R} {S : Herm (ι ⊕ κ) R} (h : A.block B = S) :
    (sys _).obj S ≅ₒ (sys ι).obj A ⊗ₒ (sys κ).obj B
  split_nat {ι κ : Type} [Finite ι] [Finite κ]
      (p : WallPos ι R) (q : WallPos κ R)
      {A A' : Herm ι R} {B B' : Herm κ R} {S S' : Herm (ι ⊕ κ) R}
      (h : A.block B = S) (h' : A'.block B' = S')
      (ha : A + p.weight = A') (hb : B + q.weight = B') :
    (split h').hom ∘ₒ ((sys _).D (p.pad .inl + q.pad .inr)).run S S' =
      ((sys ι).D p).run A A' ⊗ₕ ((sys κ).D q).run B B' ∘ₒ (split h).hom

  split_reindex {ι κ ι' κ' : Type} [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
      (e : ι ≃ ι') (f : κ ≃ κ')
      {A : Herm ι R} {B : Herm κ R} {S : Herm (ι ⊕ κ) R}
      {A' : Herm ι' R} {B' : Herm κ' R} {S' : Herm (ι' ⊕ κ') R}
      (h : A.block B = S) (h' : A'.block B' = S')
      (ha : A.reindex e = A') (hb : B.reindex f = B')
      (hs : S.reindex (e.sumCongr f) = S') :
    (split h').hom ∘ₒ (reindex (e.sumCongr f) hs).hom =
      (reindex e ha).hom ⊗ₕ (reindex f hb).hom ∘ₒ (split h).hom
  assoc {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]
      {A : Herm ι R} {B : Herm κ R} {E : Herm μ R}
      {AB : Herm (ι ⊕ κ) R} {BE : Herm (κ ⊕ μ) R}
      {L : Herm ((ι ⊕ κ) ⊕ μ) R} {T : Herm (ι ⊕ κ ⊕ μ) R}
      (h₁ : A.block B = AB) (h₂ : B.block E = BE)
      (hl : AB.block E = L) (ht : A.block BE = T)
      (he : L.reindex (Equiv.sumAssoc ι κ μ) = T) :
    ((sys ι).obj A).id ⊗ₕ (split h₂).hom ∘ₒ (split ht).hom ∘ₒ
      (reindex (Equiv.sumAssoc ι κ μ) he).hom =
    (Obj.assoc _ _ _).hom ∘ₒ (split h₁).hom ⊗ₕ ((sys μ).obj E).id ∘ₒ (split hl).hom

  braid {ι κ : Type} [Finite ι] [Finite κ]
      {A : Herm ι R} {B : Herm κ R} {S : Herm (ι ⊕ κ) R} {T : Herm (κ ⊕ ι) R}
      (h : A.block B = S) (h' : B.block A = T)
      (he : S.reindex (Equiv.sumComm ι κ) = T) :
    (split h').hom ∘ₒ (reindex (Equiv.sumComm ι κ) he).hom =
      (Obj.braid _ _).hom ∘ₒ (split h).hom
  unitLeft {ι : Type} [Finite ι]
      {A : Herm ι R} {S : Herm (Empty ⊕ ι) R}
      (h : Herm.block 0 A = S) (he : S.reindex (Equiv.emptySum Empty ι) = A) :
    (reindex (Equiv.emptySum Empty ι) he).hom =
      (Obj.unitLeft _).hom ∘ₒ unit.hom ⊗ₕ ((sys ι).obj A).id ∘ₒ (split h).hom
  unitRight {ι : Type} [Finite ι]
      {A : Herm ι R} {S : Herm (ι ⊕ Empty) R}
      (h : A.block 0 = S) (he : S.reindex (Equiv.sumEmpty ι Empty) = A) :
    (reindex (Equiv.sumEmpty ι Empty) he).hom =
      (Obj.unitRight _).hom ∘ₒ ((sys ι).obj A).id ⊗ₕ unit.hom ∘ₒ (split h).hom

namespace TensorWall

variable {R C} (W : TensorWall R C)

/-- Inverse direction of split. -/
def join {ι κ : Type} [Finite ι] [Finite κ]
    {A : Herm ι R} {B : Herm κ R} {S : Herm (ι ⊕ κ) R} (h : A.block B = S) :
    W.obj A ⊗ₒ W.obj B ≅ₒ W.obj S :=
  (W.split h).symm

def Triangle : Prop :=
  (W.sys (Fin 2)).D.TriangleAt (Herm.diag fun _ => 4) 0 1

theorem vol {ι : Type} [Finite ι] (A : Herm ι R) :
    (W.obj A).vol = algebraMap R ℝ A.delta := by
  simpa only [one_mul] using (W.sys ι).vol A

variable {D : Stage} [D.Tensor]

/-- Compatible links between tensor wall systems across a monoidal functor. -/
structure Link (F : AddFun C D) [F.Monoidal] (V : TensorWall R D) where
  app {ι : Type} [Finite ι] (A : Herm ι R) : F.Link (W.obj A) (V.obj A)
  rel_wall {ι : Type} [Finite ι] (p : WallPos ι R) (A B : Herm ι R) :
    (app A).relHom (app B) ((W.D p).run A B) ((V.D p).run A B)
  rel_reindex {ι κ : Type} [Finite ι] [Finite κ]
      (e : ι ≃ κ) {A : Herm ι R} {B : Herm κ R} (h : A.reindex e = B) :
    (app A).relIso (app B) (W.reindex e h) (V.reindex e h)
  rel_unit : (app 0).relIso F.unitLink W.unit V.unit
  rel_split {ι κ : Type} [Finite ι] [Finite κ]
      {A : Herm ι R} {B : Herm κ R} {S : Herm (ι ⊕ κ) R} (h : A.block B = S) :
    (app S).relIso ((app A).tens (app B)) (W.split h) (V.split h)

end TensorWall
end OAI.NumberTheory.BSD
