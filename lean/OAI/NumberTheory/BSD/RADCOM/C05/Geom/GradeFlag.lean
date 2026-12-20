module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackWidth
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.GradeCut
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Via

/-!
# Flag grading along a stack
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

variable [LinearOrder ι] [C.Length] [C.Complete]

theorem via_gradeFlag (i : ι) :
    Via 1 (fun U => s.gradeCut U i) (fun x => s.gradeFlag x i) where
  nonneg := zero_le_one
  bot := s.gradeCut_bot i
  top := s.gradeCut_full i
  gap_f _ _ := (s.gap_gradeCut_le ..).trans (one_mul _).ge
  eq _ := rfl

theorem atCut_gradeFlag (x : s.total.Flag) (i : ι) (t : ℝ) :
    (s.gradeFlag x i).atCut t = s.gradeCut (x.atCut t) i :=
  (s.via_gradeFlag i).cut x t

theorem atCut_gradedFlag (x : s.total.Flag) (t : ℝ) :
    (s.gradedFlag x).atCut t = s.gradedCut (x.atCut t) := by
  rw [gradedFlag, atCut_boxFlag, gradedCut]
  exact congrArg s.box (funext fun i => s.atCut_gradeFlag x i t)

theorem via_gradedFlag :
    ViaGrade 1 s.gradedCut s.gradedFlag where
  nonneg := zero_le_one
  bot := by rw [← s.box_bot, gradedCut_box]
  top := by rw [← s.box_full, gradedCut_box]
  gap_f h _ := (s.gap_gradedCut h _).trans (one_mul _).ge
  eq x := (Cut.ofCuts_eq fun t => (s.atCut_gradedFlag x t).symm).symm
  len_f h := (s.len_gradedCut h).trans (one_mul _).symm

theorem gradeFlag_boxFlag (x : ∀ i, (s.part i).Flag) :
    s.gradeFlag (s.boxFlag x) = x :=
  funext fun i => atCut_ext fun t => by
    rw [atCut_gradeFlag, atCut_boxFlag]
    exact s.gradeCut_box (fun i => (cut (x i) t).2) i


theorem gradedFlag_boxFlag (x : ∀ i, (s.part i).Flag) :
    s.gradedFlag (s.boxFlag x) = s.boxFlag x := by
  rw [gradedFlag, gradeFlag_boxFlag]

theorem gradedFlag_chargeFlag (c : ι → ℝ) :
    s.gradedFlag (s.chargeFlag c) = s.chargeFlag c :=
  s.gradedFlag_boxFlag _

theorem pair_charge_le (x : s.total.Flag) (c : ι → ℝ) :
    pair x (s.chargeFlag c) ≤ pair (s.gradedFlag x) (s.chargeFlag c) := by
  simpa only [gradedFlag_chargeFlag, one_mul] using
    s.via_gradedFlag.le_pair_map x (s.chargeFlag c)


theorem displ_gradedFlag_charge (x : s.total.Flag) {c : ι → ℝ} (hc : Antitone c) :
    displ (s.gradedFlag x) (s.chargeFlag c) = displ x (s.chargeFlag c) := by
  refine strike_ext (displ_int ..) (displ_int ..) fun a => ?_
  rw [displ_call, displ_call, call, call, ← integral_gap_cut, ← integral_gap_cut]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [cut_shift, cut_shift]
  change gap ((s.chargeFlag c).atCut t) ((s.gradedFlag x).atCut (t - a)) =
    gap ((s.chargeFlag c).atCut t) (x.atCut (t - a))
  have lo : IsLowerSet {i | t ≤ c i} := fun _ _ h hi => le_trans hi (hc h)
  rw [atCut_chargeFlag, atCut_gradedFlag, gap_eq, gap_eq, inf_comm,
    s.len_gradedCut_inf_mask _ lo, inf_comm]


theorem dist_gradedFlag_charge (x : s.total.Flag) {c : ι → ℝ} (hc : Antitone c) :
    dist (s.gradedFlag x) (s.chargeFlag c) = dist x (s.chargeFlag c) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← area_bt, ← displ_area,
    s.displ_gradedFlag_charge x hc, displ_area, area_bt]

theorem pair_gradedFlag_charge (x : s.total.Flag) {c : ι → ℝ} (hc : Antitone c) :
    pair (s.gradedFlag x) (s.chargeFlag c) = pair x (s.chargeFlag c) := by
  have h := congrArg (· ^ 2) (s.dist_gradedFlag_charge x hc)
  rw [dist_sq_eq, dist_sq_eq, s.via_gradedFlag.size_map_sq] at h
  linarith

theorem gradedFlag_cadd (x : s.total.Flag) {c : ι → ℝ} (hc : Antitone c) :
    s.gradedFlag (cadd x (s.chargeFlag c)) = cadd (s.gradedFlag x) (s.chargeFlag c) := by
  rw [s.via_gradedFlag.map_cadd, gradedFlag_chargeFlag]
  rw [gradedFlag_chargeFlag, s.dist_gradedFlag_charge x hc, one_mul]

theorem gradeFlag_reindex {κ : Type*} [Finite κ] [LinearOrder κ]
    (e : κ ≃o ι) (x : s.total.Flag) (i : κ) :
    (s.reindex e.toEquiv).gradeFlag x i = s.gradeFlag x (e i) :=
  atCut_ext fun t => ((s.reindex e.toEquiv).atCut_gradeFlag x i t).trans
    ((s.gradeCut_reindex e (x.atCut t) i).trans (s.atCut_gradeFlag x (e i) t).symm)


theorem gradeFlag_cadd (x : s.total.Flag) {c : ι → ℝ} (hc : Antitone c) (i : ι) :
    s.gradeFlag (cadd x (s.chargeFlag c)) i = shift (s.gradeFlag x i) (c i) := by
  rw [← cadd_anchor]
  have h := s.gradedFlag_cadd x hc
  unfold gradedFlag chargeFlag at h
  rw [← boxFlag_cadd, boxFlag_inj] at h
  exact h i


end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
