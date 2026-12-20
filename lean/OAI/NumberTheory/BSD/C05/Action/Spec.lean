module

public import OAI.NumberTheory.BSD.C05.TensorWall.Mark
public import OAI.NumberTheory.BSD.C05.Mark.Rich
public import OAI.NumberTheory.BSD.C05.Env.Instances
public import OAI.NumberTheory.BSD.C05.Sep.Tests
public import OAI.NumberTheory.BSD.C04.Herm.Pad

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05
open ShaFiniteness Stage

/-- Ability to set up the second tensor wall with its marker. -/
def Ripe (M : MarkAlg) : Prop :=
  ∀ (A : Env) (_ : TensorWall ℚ A.C),
    ∃ (B : Env) (I : Type) (u : Ultrafilter I) (_ : A.Ext B u)
      (Z : TensorWall ℚ B.C),
        Z.Triangle ∧ Nonempty (Z.Mark M B.scalars)

namespace Action

variable {b ι κ σ : Type} [Finite b] [Finite ι] [Finite κ] [Finite σ] {C : Stage}

/-- Single level of the output auxiliary system:
wall system with marker action on the first block included via `i`. -/
structure Level (M : MarkAlg) (k : C.Scalars Kalg) (i : b ↪ ι)
    extends WallSys ι ℚ C 1 where
  act : MarkerAct M (Herm.padAdd i) obj
  linear : act.Linear k
  commutes : act.Commutes D
  marker_cover : act.Cover

variable [C.Tensor] {M : MarkAlg} {k : C.Scalars Kalg} {i : b ↪ ι} {j : b ↪ σ}

/-- Split identification, intertwining wall actions on both factors
and marker action on the first factor. Used where `e` takes the
distinguished embedding `i` to `j`. -/
structure Split (e : ι ⊕ κ ≃ σ)
    (V : Level M k i) (W : WallSys κ ℚ C 1) (X : Level M k j) where
  iso {A : Herm ι ℚ} {B : Herm κ ℚ} {S : Herm σ ℚ}
      (h : (A.block B).reindex e = S) : X.obj S ≅ₒ V.obj A ⊗ₒ W.obj B
  wall (p : WallPos ι ℚ) (q : WallPos κ ℚ)
      {A A' : Herm ι ℚ} {B B' : Herm κ ℚ} {S S' : Herm σ ℚ}
      (h : (A.block B).reindex e = S) (h' : (A'.block B').reindex e = S')
      (hp : A + p.weight = A') (hq : B + q.weight = B') :
    (iso h').hom ∘ₒ (X.D (p.pad (Function.Embedding.inl.trans e.toEmbedding)
      + q.pad (Function.Embedding.inr.trans e.toEmbedding))).run S S' =
    (V.D p).run A A' ⊗ₕ (W.D q).run B B' ∘ₒ (iso h).hom
  marker (a : M.Lbl b)
      {A A' : Herm ι ℚ} {B : Herm κ ℚ} {S S' : Herm σ ℚ}
      (h : (A.block B).reindex e = S) (h' : (A'.block B).reindex e = S')
      (ha : A + a.wt.pad i = A') :
    (iso h').hom ∘ₒ (X.act a).run S S' =
      (V.act a).run A A' ⊗ₕ (W.obj B).id ∘ₒ (iso h).hom

/-- Three levels X, XL and XLR, with associative splitting.
The factors on L, R, L+R when split off to the right
come from a prescribed tensor wall system `Y`. -/
structure Trio (b : Type) [Finite b] (M : MarkAlg) (k : C.Scalars Kalg)
    (Y : TensorWall ℚ C) where
  X : Level M k (.refl b)
  XL : Level M k (.inl : b ↪ b ⊕ b)
  XLR : Level M k (.inl : b ↪ b ⊕ b ⊕ b)
  xL : Split (.refl _) X (Y.sys b) XL
  xlR : Split (Equiv.sumAssoc ..) XL (Y.sys b) XLR
  xLR : Split (.refl _) X (Y.sys (b ⊕ b)) XLR
  assoc
      {A B E : Herm b ℚ}
      {AB BE : Herm (b ⊕ b) ℚ} {S : Herm (b ⊕ b ⊕ b) ℚ}
      (h₁ : (A.block B).reindex (.refl _) = AB)
      (h₂ : (AB.block E).reindex (Equiv.sumAssoc ..) = S)
      (h₃ : (A.block BE).reindex (.refl _) = S)
      (h₄ : B.block E = BE) :
    (Obj.assoc _ _ _).hom ∘ₒ (xL.iso h₁).hom ⊗ₕ (Y.obj E).id ∘ₒ (xlR.iso h₂).hom =
      (X.obj A).id ⊗ₕ (Y.split h₄).hom ∘ₒ (xLR.iso h₃).hom

end Action

class EllipticAction : Prop where
  trio {M : MarkAlg} (hM : M.Rich) (hm : Ripe M)
      (A : Env) (hs : Sep.Admissible A.C)
      (Y : TensorWall ℚ A.C) (hy : Y.Triangle)
      {n : ℕ} (hn : 2 ≤ n) :
    ∃ (B : Env) (I : Type) (u : Ultrafilter I) (e : A.Ext B u)
      (Y' : TensorWall ℚ B.C),
      B.C.Full ∧ Nonempty (Y.Link e.F Y') ∧
      Nonempty (Action.Trio (Fin n) M B.scalars Y')

end OAI.NumberTheory.BSD.C05
