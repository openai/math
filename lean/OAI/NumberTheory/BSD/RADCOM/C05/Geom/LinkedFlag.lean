module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.GradeFlag
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.LinkFlag
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SignAction
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Link

/-!
# Transport of stack flag operations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.LinkedStack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness


open scoped Classical

variable {C D : Sheet} {M : C.Map D}
variable {ι : Type*} [Finite ι] {s : C.Stack ι} {t : D.Stack ι}
variable {p : ι → M.Link} {w : M.Link}
variable (h : LinkedStack s t p w)
include h


theorem arr_diagSign (a : ι → ZMod 2) :
    w.arr w (s.diagSign a) = t.diagSign a := by
  rw [Stack.diagSign, h.arr_diag h, Stack.diagSign]
  · refine congrArg _ (funext fun i => ?_)
    rw [← h.part_src, ← h.part_tgt]
    split
    · exact (p i).arr_id
    · rw [Link.arr_neg, Link.arr_id]; wt
  · intro i; split <;> wt

theorem arr_diagInd (A : Set ι) :
    w.arr w (s.diagInd A) = t.diagInd A := by
  rw [Stack.diagInd, h.arr_diag h, Stack.diagInd]
  · refine congrArg _ (funext fun i => ?_)
    rw [← h.part_src, ← h.part_tgt]
    split
    · exact (p i).arr_id
    · exact (p i).arr_zero _
  · intro i; split <;> wt

variable [M.PP]

theorem cut_mask (A : Set ι) : w.cut (s.mask A) = t.mask A := by
  rw [Stack.mask, h.cut_box, Stack.mask]
  refine congrArg _ (funext fun i => ?_)
  rw [← h.part_src, ← h.part_tgt]
  split
  · exact (p i).cut_full
  · exact (p i).cut_bot

theorem cut_gradeCut [LinearOrder ι] (U : C.Cut) (i : ι) :
    (p i).cut (s.gradeCut U i) = t.gradeCut (w.cut U) i := by
  rw [Stack.gradeCut, w.cut_map _ _ (h.pr_on i), h.arr_pr, w.cut_inf, h.cut_mask]
  rfl

theorem cut_gradedCut [LinearOrder ι] (U : C.Cut) :
    w.cut (s.gradedCut U) = t.gradedCut (w.cut U) := by
  simp only [Stack.gradedCut, h.cut_box, h.cut_gradeCut]


variable [C.Length] [D.Length] {c : ℝ} (g : M.ScaleLen c)
include g

theorem rk_part (i : ι) : (t.part i).rk = c * (s.part i).rk := by
  rw [← h.part_src, ← h.part_tgt, g.rk_tgt]

theorem rk_total : t.total.rk = c * s.total.rk := by
  rw [← h.src, ← h.tgt, g.rk_tgt]

variable [C.Complete] [D.Complete]

theorem via : ViaEmbed c w.cut (w.flagTo t.total : s.total.Flag → t.total.Flag) :=
  g.via_flagTo h.src h.tgt

theorem via_part (i : ι) :
    ViaEmbed c (p i).cut ((p i).flagTo (t.part i) : (s.part i).Flag → (t.part i).Flag) :=
  g.via_flagTo (h.part_src i) (h.part_tgt i)

theorem flag_box (x : ∀ i, (s.part i).Flag) :
    w.flagTo t.total (s.boxFlag x) = t.boxFlag (fun i => (p i).flagTo (t.part i) (x i)) :=
  atCut_ext fun r => by
    rw [(h.via g).cut, Stack.atCut_boxFlag, Stack.atCut_boxFlag, h.cut_box]
    exact congrArg _ (funext fun i => ((h.via_part g i).cut (x i) r).symm)

theorem flag_charge (r : ι → ℝ) :
    w.flagTo t.total (s.chargeFlag r) = t.chargeFlag r :=
  atCut_ext fun a => by
    rw [(h.via g).cut, Stack.atCut_chargeFlag, h.cut_mask, Stack.atCut_chargeFlag]


variable (x : s.total.Flag)

theorem flag_grade [LinearOrder ι] (i : ι) :
    (p i).flagTo (t.part i) (s.gradeFlag x i) = t.gradeFlag (w.flagTo t.total x) i :=
  atCut_ext fun r => by
    rw [(h.via_part g i).cut, Stack.atCut_gradeFlag, Stack.atCut_gradeFlag,
      (h.via g).cut, h.cut_gradeCut]

theorem flag_graded [LinearOrder ι] :
    w.flagTo t.total (s.gradedFlag x) = t.gradedFlag (w.flagTo t.total x) :=
  atCut_ext fun r => by
    rw [(h.via g).cut, Stack.atCut_gradedFlag, Stack.atCut_gradedFlag,
      (h.via g).cut, h.cut_gradedCut]

theorem pair_charge (r : ι → ℝ) :
    pair (w.flagTo t.total x) (t.chargeFlag r) = c * pair x (s.chargeFlag r) := by
  rw [← h.flag_charge g, (h.via g).pair_map]

theorem width (r : ι → ℝ) :
    t.width (w.flagTo t.total x) r = c * s.width x r := by
  rw [Stack.width, Stack.width, h.pair_charge g, h.pair_charge g]
  ring


theorem flag_sign (a : ι → ZMod 2) :
    w.flagTo t.total (s.signFlag a x) = t.signFlag a (w.flagTo t.total x) :=
  atCut_ext fun r => by
    rw [(h.via g).cut, (s.via_signFlag a).cut, (t.via_signFlag a).cut, (h.via g).cut,
      w.cut_map, h.arr_diagSign]
    rw [h.src]; wt

theorem dispSign_sq (a : ι → ZMod 2) :
    t.dispSign (w.flagTo t.total x) a ^ 2 = c * s.dispSign x a ^ 2 := by
  change dist _ (t.signFlag a _) ^ 2 = _
  rw [← h.flag_sign g]
  exact (h.via g).dist_map_sq ..


end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.LinkedStack
