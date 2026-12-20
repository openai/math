module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TensorFlag
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.LinkedFlag
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor

/-!
# Stack grading in tensor products
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

variable [C.Tensor] (Y : C.Ob)

omit [C.Tensor] in
theorem len_chargeFlag_neg [C.Length] [C.Complete] (r : ι → ℝ) :
    len (s.chargeFlag (-r)) = -len (s.chargeFlag r) := by
  have h := congrArg len (s.chargeFlag_add r (-r))
  simp [len_cadd] at h
  linarith

omit [C.Tensor] in
theorem gradedFlag_cadd_of_pair [C.Length] [C.Complete] [LinearOrder ι] {x y : s.total.Flag}
    (h : OAI.NumberTheory.HeckeWeil.AR.pair (s.gradedFlag x) (s.gradedFlag y) = OAI.NumberTheory.HeckeWeil.AR.pair x y) :
    s.gradedFlag (cadd x y) = cadd (s.gradedFlag x) (s.gradedFlag y) := by
  apply s.via_gradedFlag.map_cadd
  simp only [dist_sq_eq, s.via_gradedFlag.size_map_sq, one_mul, h]

section Right

theorem linked_tensorRight :
    Map.LinkedStack s (s.tensorRight Y)
      (fun i => Y.tensorRight.link (s.part i)) (Y.tensorRight.link s.total) where
  part_src _ := Map.src_link _ trivial
  part_tgt _ := Map.tgt_link _ trivial
  src := Map.src_link _ trivial
  tgt := Map.tgt_link _ trivial
  arr_inc i := Y.tensorRight.link_arr (s.inc_on i) trivial trivial

variable [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]

theorem tensorRight_box_lFlag (z : ∀ i, (s.part i).Flag) :
    (s.tensorRight Y).boxFlag (fun i => (s.part i).lFlag Y (z i)) =
      s.total.lFlag Y (s.boxFlag z) := by
  let : C.FlatRects := ProductLength.flatRects
  have h := (s.linked_tensorRight Y).flag_box Y.scale_tensorRight z
  refine Eq.trans ?_ (h.symm.trans (s.total.link_tensorRight_flagTo Y _))
  exact congrArg _ (funext fun i => ((s.part i).link_tensorRight_flagTo Y (z i)).symm)

theorem tensorRight_box_rFlag (y : Y.Flag) :
    (s.tensorRight Y).boxFlag (fun i => (s.part i).rFlag Y y) = s.total.rFlag Y y :=
  atCut_ext fun r => by
    rw [atCut_boxFlag]
    refine Eq.trans ?_ (s.total.atCut_rFlag Y y r).symm
    have h := s.tensorRight_box Y (fun i => le_rfl) (y.atCut_le r)
    rw [box_full] at h
    exact (congrArg _ (funext fun i => (s.part i).atCut_rFlag Y y r)).trans h

theorem tensorRight_box_tensorFlag (z : ∀ i, (s.part i).Flag) (y : Y.Flag) :
    (s.tensorRight Y).boxFlag (fun i => (s.part i).tensorFlag Y (z i) y) =
      s.total.tensorFlag Y (s.boxFlag z) y :=
  ((s.tensorRight Y).boxFlag_cadd _ _).trans
    (congrArg₂ cadd (s.tensorRight_box_lFlag Y z) (s.tensorRight_box_rFlag Y y))

theorem tensorRight_chargeFlag (r : ι → ℝ) :
    (s.tensorRight Y).chargeFlag r = s.total.lFlag Y (s.chargeFlag r) := by
  let : C.FlatRects := ProductLength.flatRects
  exact ((s.linked_tensorRight Y).flag_charge Y.scale_tensorRight r).symm.trans
    (s.total.link_tensorRight_flagTo Y _)

variable (x : s.total.Flag) (y : Y.Flag)

theorem tensorRight_sign_lFlag (a : ι → ZMod 2) :
    (s.tensorRight Y).signFlag a (s.total.lFlag Y x) = s.total.lFlag Y (s.signFlag a x) := by
  let : C.FlatRects := ProductLength.flatRects
  rw [← Ob.link_tensorRight_flagTo, ← Ob.link_tensorRight_flagTo]
  exact ((s.linked_tensorRight Y).flag_sign Y.scale_tensorRight x a).symm

theorem tensorRight_sign_rFlag (a : ι → ZMod 2) :
    (s.tensorRight Y).signFlag a (s.total.rFlag Y y) = s.total.rFlag Y y := by
  rw [← tensorRight_box_rFlag, signFlag_box]

theorem tensorRight_sign (a : ι → ZMod 2) :
    (s.tensorRight Y).signFlag a (s.total.tensorFlag Y x y) =
      s.total.tensorFlag Y (s.signFlag a x) y :=
  (((s.tensorRight Y).via_signFlag a).map_cadd ..).trans
    (congrArg₂ cadd (s.tensorRight_sign_lFlag Y x a) (s.tensorRight_sign_rFlag Y y a))

theorem tensorRight_disp [C.PureRects] (a : ι → ZMod 2) :
    (s.tensorRight Y).dispSign (s.total.tensorFlag Y x y) a ^ 2 =
      Y.rk * s.dispSign x a ^ 2 := by
  rw [dispSign_eq, tensorRight_sign, dispSign_eq]
  refine (s.total.dist_tensorFlag_sq Y _ _ _ _).trans ?_
  simp

theorem tensorRight_width [C.PureRects] (r : ι → ℝ) :
    (s.tensorRight Y).width (s.total.tensorFlag Y x y) r = Y.rk * s.width x r := by
  rw [width, tensorRight_chargeFlag, tensorRight_chargeFlag, width,
    ← Ob.tensorFlag_zero, ← Ob.tensorFlag_zero]
  refine (congrArg₂ (fun p q => -p - q)
    (s.total.pair_tensorFlag Y _ _ _ _) (s.total.pair_tensorFlag Y _ _ _ _)).trans ?_
  rw [len_chargeFlag_neg]
  simp
  ring

variable [LinearOrder ι]

theorem tensorRight_grade_lFlag (i : ι) :
    (s.tensorRight Y).gradeFlag (s.total.lFlag Y x) i =
      (s.part i).lFlag Y (s.gradeFlag x i) := by
  let : C.FlatRects := ProductLength.flatRects
  rw [← Ob.link_tensorRight_flagTo, ← Ob.link_tensorRight_flagTo]
  exact ((s.linked_tensorRight Y).flag_grade Y.scale_tensorRight x i).symm

theorem tensorRight_graded_lFlag :
    (s.tensorRight Y).gradedFlag (s.total.lFlag Y x) = s.total.lFlag Y (s.gradedFlag x) := by
  let : C.FlatRects := ProductLength.flatRects
  rw [← Ob.link_tensorRight_flagTo, ← Ob.link_tensorRight_flagTo]
  exact ((s.linked_tensorRight Y).flag_graded Y.scale_tensorRight x).symm

theorem tensorRight_graded_rFlag :
    (s.tensorRight Y).gradedFlag (s.total.rFlag Y y) = s.total.rFlag Y y := by
  rw [← tensorRight_box_rFlag, gradedFlag_boxFlag]

variable [C.PureRects]

theorem tensorRight_graded :
    (s.tensorRight Y).gradedFlag (s.total.tensorFlag Y x y) =
      s.total.tensorFlag Y (s.gradedFlag x) y := by
  refine ((s.tensorRight Y).gradedFlag_cadd_of_pair ?_).trans
    (congrArg₂ cadd (s.tensorRight_graded_lFlag Y x) (s.tensorRight_graded_rFlag Y y))
  rw [tensorRight_graded_lFlag, tensorRight_graded_rFlag]
  refine (s.total.pair_cylinders Y _ _).trans (Eq.trans ?_ (s.total.pair_cylinders Y _ _).symm)
  rw [s.via_gradedFlag.len_map, one_mul]

theorem tensorRight_grade (i : ι) :
    (s.tensorRight Y).gradeFlag (s.total.tensorFlag Y x y) i =
      (s.part i).tensorFlag Y (s.gradeFlag x i) y :=
  ((s.tensorRight Y).boxFlag_inj _ _).mp
    ((s.tensorRight_graded Y x y).trans (s.tensorRight_box_tensorFlag Y _ y).symm) i

end Right

section Left

theorem linked_tensorLeft :
    Map.LinkedStack s (s.tensorLeft Y)
      (fun i => Y.tensorLeft.link (s.part i)) (Y.tensorLeft.link s.total) where
  part_src _ := Map.src_link _ trivial
  part_tgt _ := Map.tgt_link _ trivial
  src := Map.src_link _ trivial
  tgt := Map.tgt_link _ trivial
  arr_inc i := Y.tensorLeft.link_arr (s.inc_on i) trivial trivial

variable [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]

theorem tensorLeft_box_rFlag (z : ∀ i, (s.part i).Flag) :
    (s.tensorLeft Y).boxFlag (fun i => Y.rFlag (s.part i) (z i)) =
      Y.rFlag s.total (s.boxFlag z) := by
  let : C.FlatRects := ProductLength.flatRects
  have h := (s.linked_tensorLeft Y).flag_box Y.scale_tensorLeft z
  refine Eq.trans ?_ (h.symm.trans (Y.link_tensorLeft_flagTo s.total _))
  exact congrArg _ (funext fun i => (Y.link_tensorLeft_flagTo (s.part i) (z i)).symm)

theorem tensorLeft_box_lFlag (y : Y.Flag) :
    (s.tensorLeft Y).boxFlag (fun i => Y.lFlag (s.part i) y) = Y.lFlag s.total y :=
  atCut_ext fun r => by
    rw [atCut_boxFlag]
    refine Eq.trans ?_ (Y.atCut_lFlag s.total y r).symm
    have h := s.tensorLeft_box Y (fun i => le_rfl) (y.atCut_le r)
    rw [box_full] at h
    exact (congrArg _ (funext fun i => Y.atCut_lFlag (s.part i) y r)).trans h

theorem tensorLeft_box_tensorFlag (z : ∀ i, (s.part i).Flag) (y : Y.Flag) :
    (s.tensorLeft Y).boxFlag (fun i => Y.tensorFlag (s.part i) y (z i)) =
      Y.tensorFlag s.total y (s.boxFlag z) :=
  ((s.tensorLeft Y).boxFlag_cadd _ _).trans
    (congrArg₂ cadd (s.tensorLeft_box_lFlag Y y) (s.tensorLeft_box_rFlag Y z))

theorem tensorLeft_chargeFlag (r : ι → ℝ) :
    (s.tensorLeft Y).chargeFlag r = Y.rFlag s.total (s.chargeFlag r) := by
  let : C.FlatRects := ProductLength.flatRects
  exact ((s.linked_tensorLeft Y).flag_charge Y.scale_tensorLeft r).symm.trans
    (Y.link_tensorLeft_flagTo s.total _)

variable (x : s.total.Flag) (y : Y.Flag)

theorem tensorLeft_sign_rFlag (a : ι → ZMod 2) :
    (s.tensorLeft Y).signFlag a (Y.rFlag s.total x) = Y.rFlag s.total (s.signFlag a x) := by
  let : C.FlatRects := ProductLength.flatRects
  rw [← Ob.link_tensorLeft_flagTo, ← Ob.link_tensorLeft_flagTo]
  exact ((s.linked_tensorLeft Y).flag_sign Y.scale_tensorLeft x a).symm

theorem tensorLeft_sign_lFlag (a : ι → ZMod 2) :
    (s.tensorLeft Y).signFlag a (Y.lFlag s.total y) = Y.lFlag s.total y := by
  rw [← tensorLeft_box_lFlag, signFlag_box]

theorem tensorLeft_sign (a : ι → ZMod 2) :
    (s.tensorLeft Y).signFlag a (Y.tensorFlag s.total y x) =
      Y.tensorFlag s.total y (s.signFlag a x) :=
  (((s.tensorLeft Y).via_signFlag a).map_cadd ..).trans
    (congrArg₂ cadd (s.tensorLeft_sign_lFlag Y y a) (s.tensorLeft_sign_rFlag Y x a))

theorem tensorLeft_disp [C.PureRects] (a : ι → ZMod 2) :
    (s.tensorLeft Y).dispSign (Y.tensorFlag s.total y x) a ^ 2 =
      Y.rk * s.dispSign x a ^ 2 := by
  rw [dispSign_eq, tensorLeft_sign, dispSign_eq]
  refine (Y.dist_tensorFlag_sq s.total _ _ _ _).trans ?_
  simp

theorem tensorLeft_width [C.PureRects] (r : ι → ℝ) :
    (s.tensorLeft Y).width (Y.tensorFlag s.total y x) r = Y.rk * s.width x r := by
  rw [width, tensorLeft_chargeFlag, tensorLeft_chargeFlag, width,
    ← Ob.zero_tensorFlag, ← Ob.zero_tensorFlag]
  refine (congrArg₂ (fun p q => -p - q)
    (Y.pair_tensorFlag s.total _ _ _ _) (Y.pair_tensorFlag s.total _ _ _ _)).trans ?_
  rw [len_chargeFlag_neg]
  simp
  ring

variable [LinearOrder ι]

theorem tensorLeft_grade_rFlag (i : ι) :
    (s.tensorLeft Y).gradeFlag (Y.rFlag s.total x) i =
      Y.rFlag (s.part i) (s.gradeFlag x i) := by
  let : C.FlatRects := ProductLength.flatRects
  rw [← Ob.link_tensorLeft_flagTo, ← Ob.link_tensorLeft_flagTo]
  exact ((s.linked_tensorLeft Y).flag_grade Y.scale_tensorLeft x i).symm

theorem tensorLeft_graded_rFlag :
    (s.tensorLeft Y).gradedFlag (Y.rFlag s.total x) = Y.rFlag s.total (s.gradedFlag x) := by
  let : C.FlatRects := ProductLength.flatRects
  rw [← Ob.link_tensorLeft_flagTo, ← Ob.link_tensorLeft_flagTo]
  exact ((s.linked_tensorLeft Y).flag_graded Y.scale_tensorLeft x).symm

theorem tensorLeft_graded_lFlag :
    (s.tensorLeft Y).gradedFlag (Y.lFlag s.total y) = Y.lFlag s.total y := by
  rw [← tensorLeft_box_lFlag, gradedFlag_boxFlag]

variable [C.PureRects]

theorem tensorLeft_graded :
    (s.tensorLeft Y).gradedFlag (Y.tensorFlag s.total y x) =
      Y.tensorFlag s.total y (s.gradedFlag x) := by
  refine ((s.tensorLeft Y).gradedFlag_cadd_of_pair ?_).trans
    (congrArg₂ cadd (s.tensorLeft_graded_lFlag Y y) (s.tensorLeft_graded_rFlag Y x))
  rw [tensorLeft_graded_rFlag, tensorLeft_graded_lFlag]
  refine (Y.pair_cylinders s.total _ _).trans (Eq.trans ?_ (Y.pair_cylinders s.total _ _).symm)
  rw [s.via_gradedFlag.len_map, one_mul]

theorem tensorLeft_grade (i : ι) :
    (s.tensorLeft Y).gradeFlag (Y.tensorFlag s.total y x) i =
      Y.tensorFlag (s.part i) y (s.gradeFlag x i) :=
  ((s.tensorLeft Y).boxFlag_inj _ _).mp
    ((s.tensorLeft_graded Y x y).trans (s.tensorLeft_box_tensorFlag Y _ y).symm) i

end Left


end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
