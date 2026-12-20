module
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.SoftHard
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Weight cells on tapes

Input for mesh scaling: at any nonnegative weight w, find a kernel on
a given width-one tape that works as the cell at w, simultaneously at
all translates. Uses degree scaling from SectionTheory.

Here the profile can depend on the tape; in particular we do not use
the price comparison across tapes.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Kernel.Normal
open Sheet OAI.NumberTheory.HeckeWeil.AR C09.SoftHard

variable {W : Coh} [W.Core] {G : QGroup} {R : Rotor W G} {T : Kernel W G}
  [R.KernelRules] [R.FocusRules] [R.GainRules]
  [R.action.Basic] [R.action.Scaling]

omit [R.GainRules] in
/-- A profile realizing a weight to a quadratic precision in rank and cost. -/
public lemma realizes_weight (h : T.Normal R) (t : T.width = 1) {w : ℝ} (hw : 0 ≤ w) :
    ∃ P : Profile G, P.Lsc ∧ P.comass = w ∧ P.mass ≤ w ^ 2 ∧
      W.Reg T.obj (T.ker P) ∧ -W.deg T.obj (T.ker P) ≤ w + w ^ 2 := by
  rcases hw.eq_or_lt with rfl | pos
  · refine ⟨0,Profile.lsc_zero,Profile.comass_zero,by simp,?_⟩
    rw [h.ker_zero,W.deg_full,h.neutral.eq]
    exact ⟨h.neutral.bundle.reg_full,by simp⟩
  let ε := min (w ^ 2) (min (w/2) (1/2))
  obtain ⟨F,f⟩ := h.exists_focus (by rw [t]; exact one_pos) 1 ε (by dsimp [ε]; positivity)
  have m := f.mass_pos
  have c := f.comass_pos
  have half : (1/2) * F.mass ≤ F.comass := by
    have lo := (abs_le.mp f.comass_close).1
    rw [Z.R_one] at lo
    have small : ε ≤ 1/2 := min_le_of_right_le (min_le_right ..)
    linear_combination lo + F.mass * small
  have d : -W.deg T.obj (T.ker F) ≤ F.comass * (1 + w) := by
    have small : ε ≤ w/2 := min_le_of_right_le (min_le_left ..)
    have len1 : len (T.ker F) ≤ 1 := by rw [← t,← h.rank_eq]; exact len_mono f.reg.le
    have o := f.objective
    rw [Z.R_one, inf_eq_right.mpr f.reg.le] at o
    linear_combination o + F.mass * small + w * half + F.comass * len1
  let z : Z G := Z.tau (Real.log (w / F.comass))
  have ze : z.R * F.comass = w := by
    rw [Z.R_tau,Real.exp_log (by positivity),div_mul_cancel₀ _ c.ne']
  have a : R.action.Code T.obj (T.ker F) := ⟨h.core _,f.reg⟩
  refine ⟨F.rt z,f.lsc.rt z,(F.comass_rt z).trans ze,
    (F.mass_rt z).le.trans (f.mass_le.trans (min_le_left ..)),?_⟩
  rw [← h.tr_ker,a.deg_tr]
  refine ⟨(a.tr _).reg, ?_⟩
  have zp := z.R_pos
  linear_combination z.R * d + (1+w) * ze

omit [R.FocusRules] in
public lemma cell_rt (h : T.Normal R) (t : T.width = 1) {w : ℝ} {P : Profile G}
    (lsc : P.Lsc) (e : P.comass = w) (m : P.mass ≤ w ^ 2)
    (r : W.Reg T.obj (T.ker P)) (d : -W.deg T.obj (T.ker P) ≤ w + w ^ 2) (z : Z G) :
    Cell z.R w T.obj (T.ker (P.rt z)) := by
  have a : R.action.Code T.obj (T.ker P) := ⟨h.core _,r⟩
  refine {
    neutral := h.neutral
    rank := h.rank_eq.trans t
    reg := by rw [← h.tr_ker]; exact (a.tr z).reg
    loss := ?_
    cap := ?_
    deg := ?_ }
  · rw [h.len_eq, Profile.mass_rt, t, sub_le_comm]
    exact le_max_of_le_left (by linarith)
  · rw [← e, ← Profile.comass_rt]
    have b := h.neutral.bundle
    exact le_antisymm (b.cap_le_iff.mpr fun _ hy => h.nonpos (lsc.rt z) hy)
      (b.cap_nonneg _ _)
  · rw [← h.tr_ker,a.deg_tr, ← mul_neg]
    exact mul_le_mul_of_nonneg_left d z.R_pos.le

public lemma exists_cell (h : T.Normal R) (t : T.width = 1) {w : ℝ} (hw : 0 ≤ w) :
    ∃ P : Profile G, P.Lsc ∧ ∀ z : Z G, Cell z.R w T.obj (T.ker (P.rt z)) := by
  obtain ⟨P,l,e,m,r,d⟩ := h.realizes_weight t hw
  exact ⟨P,l,h.cell_rt t l e m r d⟩

end OAI.NumberTheory.BSD.RADCOM.Kernel.Normal
