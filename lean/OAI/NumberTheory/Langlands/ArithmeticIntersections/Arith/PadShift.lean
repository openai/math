module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Pairing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TwistMover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift

/-! Pairing shifts whose times add up -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith}

theorem Bundle.map_tSwapRight_hom (A B C : R.Bundle) :
    ((A.tensor B).tensor C).map ((A.tensor C).tensor B)
      (tSwapRight A.obj B.obj C.obj).hom = (tSwapRight A.gen B.gen C.gen).hom := by
  rw [tSwapRight_hom, tSwapRight_hom, Bundle.map_seq _ ((B.tensor A).tensor C),
    Bundle.map_seq _ (B.tensor (A.tensor C)), Bundle.map_tensor, Bundle.map_aid,
    Bundle.map_tBraid_hom, Bundle.map_tAssoc_hom]
  erw [B.map_tBraid_hom (A.tensor C)]
  rfl

namespace Place

variable (v : Place R) (a : ℝ)

-- Although `addShift_bundle` is a bundle equality, we need to
-- rewrite the field iso without dependent type problems.
theorem addShift_tensor (A : R.Bundle) :
    (A.tensor (v.lineBundle a)).map ((v.addShift a).bundle A) (aid _) =
      (tRUnit A.gen).hom := by
  have hh {X Y : R.Bundle} (h : X = Y) : HEq X.iso Y.iso := by cases h; rfl
  have h' : ((v.addShift a).bundle A).iso = (A.shift v a).iso :=
    eq_of_heq (hh (v.addShift_bundle ..))
  have hr : (A.tensor (v.lineBundle a)).map (A.shift v a) (aid _) = (tRUnit A.gen).hom := by
    unfold Bundle.shift
    rw [Bundle.map_to_reframe, Bundle.map_aid, Mor.aid_seq]
  unfold Bundle.map
  rw [h']
  exact hr

theorem addShift_swap (A B : R.Bundle) :
    ((v.addShift a).bundle (A.tensor B)).map (((v.addShift a).bundle A).tensor B)
      (tSwapRight ..).hom = aid (A.gen ⊗ₒ B.gen) := by
  apply (tRUnit (A.gen ⊗ₒ B.gen)).hom_isIso.cancel_left.mp
  rw [Mor.seq_aid, ← tSwapRight_unit]
  conv => lhs; rw [tSwapRight_unit]
  erw [← v.addShift_tensor a (A.tensor B), ← A.map_tSwapRight_hom B (v.lineBundle a),
    ← v.addShift_tensor a A]
  -- Id on the constant spectator.
  conv => rhs; arg 2; arg 2; rw [← B.map_aid]
  erw [← Bundle.map_tensor, ← Bundle.map_seq, ← Bundle.map_seq, tMap_aid,
    Mor.aid_seq, Mor.seq_aid]
  rfl



theorem addShift_eq_shift {X : R.G} (L : Form X) :
    (v.addShift a).form L = L.shift v a := by
  unfold AddMap.form
  -- use iso field
  have hh {X Y : R.Bundle} (h : X = Y) : HEq X.form Y.form := by cases h; rfl
  trans (L.rep.shift v a).form
  · exact eq_of_heq (hh (v.addShift_bundle ..))
  rw [← Bundle.shift_form, L.form_rep]

variable {W : Ac} [Tensor W] (F : TFun W R.B)

def peel : (v.shiftMover a F).Peel where
  map _ _ := aid _
  nat f P := by rw [Mor.seq_aid, Mor.aid_seq]; rfl
  gen A P := (v.addShift_swap a A (F.bundle P)).symm

def pairing (a b c : ℝ) (he : a + b = c) :
    AddMap.Pairing (v.shiftMover a F) (v.addShift b) (v.shiftMover c F) where
  split _ _ := .refl _
  nat _ _ := by rw [IsoA.refl_hom, IsoA.refl_hom, Mor.seq_aid, Mor.aid_seq]; rfl
  form L M := by
    erw [Form.reframe_refl, addShift_eq_shift, addShift_eq_shift, addShift_eq_shift,
      Form.shift_tensor_shift, he]
  left := v.peel a F
  total := v.peel c F
  swap X Y P := by
    simp only [peel, IsoA.refl_hom, tMap_aid, Mor.seq_aid, Mor.aid_seq]
    rfl

end Place
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
