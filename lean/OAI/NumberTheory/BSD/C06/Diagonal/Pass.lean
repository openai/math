module

public import OAI.NumberTheory.BSD.C06.Diagonal.Test
public import OAI.NumberTheory.BSD.C05.Action.Spec

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C06.Diagonal
open C05 ShaFiniteness Stage Obj
open scoped Corr

variable {C : Stage} [C.Tensor] {α : Type} [Finite α] {M : MarkAlg}

abbrev InLeft (α : Type) : α ↪ α ⊕ α := .inl

abbrev pieces (α : Type) [Finite α] (S : C.Obj) (Y : TensorWall ℚ C) (A : Herm α ℚ) :=
  S ⊗ₒ Y.obj A

variable {S : C.Obj} {Y : TensorWall ℚ C}

def splitIso (S : C.Obj) (Y : TensorWall ℚ C) (A B : Herm α ℚ) :
    S ⊗ₒ Y.obj (A.block B) ≅ₒ (S ⊗ₒ Y.obj A) ⊗ₒ Y.obj B :=
  ((Iso.refl S).tens (Y.split rfl)).trans (Obj.assoc ..).symm

/-- Graphs at widths split from R arise by tensoring with Y on R. -/
def SplitGraphs [C.TensorFlat]
    (r : RawActs M (InLeft α) (pieces _ S Y)) : Prop :=
  ∀ (A A' B : Herm α ℚ) (a : M.Lbl α)
    (h : A.block B + a.wt.pad (.inl) = A'.block B),
    ∃ t : Corr (S ⊗ₒ Y.obj A) (S ⊗ₒ Y.obj A'),
      Corr.ofCut (r a h) =
        ((splitIso S Y A B).hom.corr ;;ₒ t.tensRight (Y.obj B) ;;ₒ
          (splitIso S Y A' B).symm.hom.corr)

class Pass : Prop where
  witnesses {M : MarkAlg} (hM : M.Rich) (hm : Ripe M)
      (A : Env) (hs : Sep.Admissible A.C)
      (Y : TensorWall ℚ A.C) (hy : Y.Triangle)
      {n : ℕ} (hn : 2 ≤ n)
      (ts : Finset (RawActs.Test M (InLeft (Fin n)))) {ε : ℝ} (he : 0 < ε) :
    ∃ (S : A.C.Obj)
      (D : WallAct WallPos.weight (pieces (Fin n ⊕ Fin n) S Y))
      (r : RawActs M (InLeft (Fin n)) (pieces _ S Y)),
      0 < S.vol ∧
      (∀ p B E, (D p).run B E = S.id ⊗ₕ (Y.D p).run B E) ∧
      SplitGraphs r ∧
      ∀ t ∈ ts, r.err D (fun _ c => A.scalars.map _ c) t < ε * S.vol

end OAI.NumberTheory.BSD.C06.Diagonal
