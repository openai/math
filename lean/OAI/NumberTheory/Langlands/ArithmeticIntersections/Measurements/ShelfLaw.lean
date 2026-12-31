module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Shelf
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FrameMove
import OAI.NumberTheory.Langlands.BiproData.TensorBiproMat

/-! # Frame equations for arrays -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac

variable {I : Type} {c : Clock I} {C : Ac} [Tensor C] [QLinear C] (J : Ribbon C)
  (i : I)

theorem shelfMap_off {X Y : PureWire c} (h : X.energy i ≠ Y.energy i) (m) :
    shelfMap J X Y i m = 0 := by
  refine (shelf J Y i).ext_in fun k => (shelf J X i).ext_out fun j => ?_
  rw [shelfMap_spec, J.change_ne h, smul_zero, Mor.zero_seq, Mor.seq_zero]

theorem shelfMap_id (X : PureWire c) :
    shelfMap J X X i (X.idMat i) = aid _ := by
  classical
  rw [shelfMap, PureWire.idMat, moveMatrix_id, J.change_self, BiproData.mat_id]

theorem shelfMap_add (X Y : PureWire c) (m n) :
    shelfMap J X Y i (m+n) = shelfMap J X Y i m + shelfMap J X Y i n :=
  BiproData.mat_add ..

theorem shelfMap_seq {X Y Z : PureWire c} (h : X.energy i = Y.energy i)
    (m : X.Mat Y) (n : Y.Mat Z) :
    shelfMap J X Z i (m.seq n i) =
      shelfMap J X Y i (m i) ≫ₐ shelfMap J Y Z i (n i) := by
  let := Fintype.ofFinite (Y.idx i)
  unfold shelfMap
  rw [← BiproData.mat_mul, J.change_seq_left h]
  rfl

omit [QLinear C] in
private theorem change {a a' b b' : ℝ} (ha : a = a') (hb : b = b') :
    J.change a a' ⊗ₐ J.change b b' ≫ₐ (J.mul _ _).hom =
      (J.mul _ _).hom ≫ₐ J.change _ _ := by
  subst a' b'
  simp

set_option backward.isDefEq.respectTransparency.types false in
theorem shelfMul_nat {X X' Y Y' : PureWire c} (hx : X.energy i = X'.energy i)
    (hy : Y.energy i = Y'.energy i) (m : X.Mat X') (n : Y.Mat Y') :
    shelfMap J X X' i (m i) ⊗ₐ shelfMap J Y Y' i (n i) ≫ₐ (shelfMul J X' Y' i).hom =
      (shelfMul J X Y i).hom ≫ₐ shelfMap J _ _ i (m.tensor n i) := by
  let p := (shelf J X i).tensor (shelf J Y i)
  let q := (shelf J X' i).tensor (shelf J Y' i)
  refine (shelf J (X'.tensor Y') i).ext_in ?_
  rintro ⟨j',k'⟩
  rw [Mor.seq_assoc, Mor.seq_assoc, shelfMul_proj]
  refine p.ext_out ?_
  rintro ⟨j,k⟩
  have l : p.incl (j,k) ≫ₐ (shelfMul J X Y i).hom =
      (J.mul _ _).hom ≫ₐ (shelf J (X.tensor Y) i).incl (j,k) :=
    shelfMul_incl J X Y i j k
  erw [raₐ% l, shelfMap_spec, Mor.seq_qsmul]
  unfold shelfMap
  rw [← BiproData.mat_kronecker]
  erw [raₐ% BiproData.mat_spec p q _ _ (j',k') (j,k), Mor.qsmul_seq, change J hx hy]
  rfl

variable (X Y Z : PureWire c)

set_option backward.isDefEq.respectTransparency.types false in
theorem shelfMul_braid :
    (shelfMul J X Y i).hom ≫ₐ shelfMap J _ (Y.tensor X) i (moveMatrix Prod.swap) =
      (tBraid _ _).hom ≫ₐ (shelfMul J Y X i).hom := by
  refine ((shelf J X i).tensor (shelf J Y i)).ext_out ?_
  rintro ⟨j,k⟩
  change (shelf J X i).incl j ⊗ₐ (shelf J Y i).incl k ≫ₐ _ =
    (shelf J X i).incl j ⊗ₐ (shelf J Y i).incl k ≫ₐ _
  erw [raₐ% tBraid_nat, raₐ% shelfMul_incl, shelfMap_move, shelfMul_incl, raₐ% J.braid]
  rfl

section
omit [QLinear C]
variable {A B A' B' A'' B'' : C}

private theorem distribute_left (f : Mor A A') (g : Mor A' A'') (h : Mor B B') :
    (f ≫ₐ g) ⊗ₐ h = (f ▷ₐ B) ≫ₐ g ⊗ₐ h := by rw [tMap_seq_tMap, Mor.aid_seq]

private theorem distribute_right (f : Mor A A') (g : Mor B B') (h : Mor B' B'') :
    f ⊗ₐ (g ≫ₐ h) = (A ◁ₐ g) ≫ₐ f ⊗ₐ h := by rw [tMap_seq_tMap, Mor.aid_seq]

end

set_option backward.isDefEq.respectTransparency.types false in
theorem shelfMul_assoc :
    (shelfMul J X Y i).hom ▷ₐ (shelf J Z i).obj ≫ₐ (shelfMul J _ _ i).hom ≫ₐ
      shelfMap J _ (X.tensor (Y.tensor Z)) i (moveMatrix fun u => (u.1.1,u.1.2,u.2)) =
    (tAssoc _ _ _).hom ≫ₐ (shelf J X i).obj ◁ₐ (shelfMul J _ _ i).hom ≫ₐ
      (shelfMul J _ _ i).hom := by
  let p := shelf J X i
  let q := shelf J Y i
  let r := shelf J Z i
  refine ((p.tensor q).tensor r).ext_out ?_
  rintro ⟨⟨j,k⟩,l⟩
  change (p.incl j ⊗ₐ q.incl k) ⊗ₐ r.incl l ≫ₐ _ =
    (p.incl j ⊗ₐ q.incl k) ⊗ₐ r.incl l ≫ₐ _
  dsimp only [p,q,r]
  erw [raₐ% tAssoc_nat, raₐ% tMap_seq_tMap, raₐ% tMap_seq_tMap,
    Mor.seq_aid, Mor.seq_aid, shelfMul_incl, shelfMul_incl]
  erw [raₐ% distribute_left, raₐ% distribute_right,
    raₐ% shelfMul_incl, shelfMul_incl, shelfMap_move, raₐ% J.assoc]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem shelfMul_lunit :
    (shelfUnit J c i).hom ▷ₐ (shelf J X i).obj ≫ₐ (shelfMul J _ _ i).hom ≫ₐ
      shelfMap J _ X i (moveMatrix Prod.snd) =
    (tLUnit _).hom := by
  refine ((tLeft (tUnit C)).mapBipro (shelf J X i)).ext_out fun j => ?_
  change tUnit C ◁ₐ (shelf J X i).incl j ≫ₐ _ = tUnit C ◁ₐ (shelf J X i).incl j ≫ₐ _
  erw [tLUnit_nat, raₐ% wl_seq_wr, shelfUnit_hom, raₐ% distribute_left,
    raₐ% shelfMul_incl, shelfMap_move, raₐ% J.lunit]

set_option backward.isDefEq.respectTransparency.types false in
theorem shelfMul_runit :
    (shelf J X i).obj ◁ₐ (shelfUnit J c i).hom ≫ₐ (shelfMul J _ _ i).hom ≫ₐ
      shelfMap J _ X i (moveMatrix Prod.fst) =
    (tRUnit _).hom := by
  refine ((tRight (tUnit C)).mapBipro (shelf J X i)).ext_out fun j => ?_
  change (shelf J X i).incl j ▷ₐ tUnit C ≫ₐ _ = (shelf J X i).incl j ▷ₐ tUnit C ≫ₐ _
  erw [tRUnit_nat, raₐ% wr_seq_wl, shelfUnit_hom, raₐ% distribute_right,
    raₐ% shelfMul_incl, shelfMap_move, raₐ% J.runit]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
