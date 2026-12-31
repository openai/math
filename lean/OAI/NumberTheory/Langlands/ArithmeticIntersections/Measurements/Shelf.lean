module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame
public import OAI.NumberTheory.Langlands.RibbonBasic
public import OAI.NumberTheory.Langlands.BiproData
public import OAI.NumberTheory.Langlands.BiproData.AbelBiproMat
public import OAI.NumberTheory.Langlands.BiproData.BiproBuild
public import OAI.NumberTheory.Langlands.AbelBipro

/-! # Wire coordinates in arrays -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac

variable {I : Type} {c : Clock I} {C : Ac} [Tensor C] (J : Ribbon C)

/-- Standard coordinates at one index. -/
@[instance_reducible] def shelf (X : PureWire c) (i : I) :
    BiproData (fun _ : X.idx i => J.obj (X.energy i)) :=
  biproData _

def shelfMap [QLinear C] (X Y : PureWire c) (i : I)
    (m : Matrix (Y.idx i) (X.idx i) ℚ) :
    Mor (shelf J X i).obj (shelf J Y i).obj :=
  (shelf J X i).mat (shelf J Y i) m (J.change _ _)

def shelfUnit (c : Clock I) (i : I) :
    IsoA (tUnit C) (shelf J c.unit i).obj :=
  J.unit.trans ((BiproData.single Unit (J.obj 0)).iso)

def shelfMul (X Y : PureWire c) (i : I) :
    IsoA ((shelf J X i).obj ⊗ₒ (shelf J Y i).obj) (shelf J (X.tensor Y) i).obj :=
  (((shelf J X i).tensor (shelf J Y i)).replace
    (fun _ => (J.mul _ _).symm)).iso

theorem shelfUnit_hom (c : Clock I) (i : I) :
    (shelfUnit J c i).hom = J.unit.hom ≫ₐ (shelf J c.unit i).incl () := by
  have e := (BiproData.single Unit (J.obj 0)).incl_iso_hom ()
  change aid _ ≫ₐ _ = _ at e
  rw [Mor.aid_seq] at e
  exact congrArg (J.unit.hom ≫ₐ ·) e

theorem shelfMul_incl (X Y : PureWire c) (i : I) (j k) :
    (shelf J X i).incl j ⊗ₐ (shelf J Y i).incl k ≫ₐ (shelfMul J X Y i).hom =
      (J.mul _ _).hom ≫ₐ (shelf J (X.tensor Y) i).incl (j,k) := by
  have e := (((shelf J X i).tensor (shelf J Y i)).replace
    (fun _ => (J.mul _ _).symm)).incl_iso_hom (j,k)
  change ((J.mul _ _).inv ≫ₐ (shelf J X i).incl j ⊗ₐ (shelf J Y i).incl k) ≫ₐ
    (shelfMul J X Y i).hom = (shelf J (X.tensor Y) i).incl (j,k) at e
  rw [← e, Mor.seq_assoc, IsoA.hom_inv_seq]

theorem shelfMul_proj (X Y : PureWire c) (i : I) (j k) :
    (shelfMul J X Y i).hom ≫ₐ (shelf J (X.tensor Y) i).proj (j,k) =
      (shelf J X i).proj j ⊗ₐ (shelf J Y i).proj k ≫ₐ (J.mul _ _).hom :=
  (((shelf J X i).tensor (shelf J Y i)).replace
    (fun _ => (J.mul _ _).symm)).iso_hom_proj (j,k)

variable [QLinear C]

theorem shelfMap_spec (X Y : PureWire c) (i : I) (m) (j k) :
    (shelf J X i).incl j ≫ₐ shelfMap J X Y i m ≫ₐ (shelf J Y i).proj k =
      m k j • J.change _ _ :=
  BiproData.mat_spec ..

theorem shelfMap_move (X Y : PureWire c) (i : I) (f) (j) :
    (shelf J X i).incl j ≫ₐ shelfMap J X Y i (moveMatrix f) =
      J.change _ _ ≫ₐ (shelf J Y i).incl (f j) := by
  refine (shelf J Y i).ext_in fun k => ?_
  rw [Mor.seq_assoc, Mor.seq_assoc, shelfMap_spec]
  rcases eq_or_ne k (f j) with rfl|h
  · simp [moveMatrix, BiproData.diag]
  · simp [moveMatrix, h, BiproData.off _ h.symm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
