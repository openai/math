module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.Prism.PrismStep
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.BinStep
import OAI.NumberTheory.Langlands.LMS.Sequence

/-!
# Evaluated solar specialization

Use evaluated ranks on strips. Specialization is a good section:
on finite step scores this is because the strip formula is a finite
join there. Then use contraction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {v : R.Place} [LMS.RevalueAPI.{0}]

abbrev Place.Eval.Total (e : v.Eval) (A : Row R.B) :=
  Weight A.dimPos (e.system A)

variable [LengthComplete R.G] [EvalRank]

namespace Specialization

open Place

variable (s : Specialization v) [s.Good] (e : v.Eval) (A : Row R.B)

theorem sheetEval :
    Prism.Sheet (0 : e.Total A) (fun a b u => ⟨e.pt (s.strip a b A.bdl u)⟩) where
  lower {a b} h u := by
    change shift (0 : e.system A) a ≤ _
    rw [← e.pt_zero, ← e.pt_shift]
    exact e.pt_mono ((s.strip_sheet A.bdl).lower h u)
  upper {a b} h u := by
    change _ ≤ shift (0 : e.system A) b
    rw [← e.pt_zero, ← e.pt_shift]
    exact e.pt_mono ((s.strip_sheet A.bdl).upper h u)
  mono h _ _ k := e.pt_mono ((s.strip_sheet A.bdl).mono h k)
  clip_sup {a b c} h k u := by
    apply Weight.ext
    change e.pt _ ⊔ shift (0 : e.system A) b = e.pt _
    rw [← e.pt_zero, ← e.pt_shift, ← e.pt_sup,
      (s.strip_sheet A.bdl).clip_sup h k u]
  clip_inf {a b c} h k u := by
    apply Weight.ext
    change e.pt _ ⊓ shift (0 : e.system A) b = e.pt _
    rw [← e.pt_zero, ← e.pt_shift, ← e.pt_inf,
      (s.strip_sheet A.bdl).clip_inf h k u]
  rank {a b} h u := by
    change A.dim * rk (e.pt (A := A) _) =
      A.dim * rk (shift (0 : e.system A) a) + _
    rw [rk_shift, LMS.rk_zero, LMS.mass, one_mul, zero_add,
      e.rank_pt, mul_div_cancel₀ _ A.dim_ne_zero,
      strip, e.value_grow, e.len_sp, width,
      max_eq_left (sub_nonneg.mpr h), min_eq_left h]
    rfl
  mass := by rw [Weight.mass_eq, LMS.mass, Sb.rk_top, mul_one]; rfl

def prismEval : Prism A.bdl.Cut (0 : e.Total A) := (s.sheetEval e A).prism

theorem rect_prismEval (w : PosReal) (u : A.bdl.Cut) :
    ((s.prismEval e A).rect w u).val.val.val = e.pt (s.strip 0 w A.bdl u) := rfl

theorem strip_prismEval {a b : ℝ} (h : a ≤ b) (u : A.bdl.Cut) :
    ((s.prismEval e A).strip a b u).val = e.pt (s.strip a b A.bdl u) := by
  rw [prismEval, Prism.Sheet.strip_prism _ h]

variable {A}

def evalApp (x : R.generic A) : e.system A :=
  ((s.prismEval e A).send (A.toScore x).toScore).val

theorem sends_evalApp (x : R.generic A) :
    (s.prismEval e A).Sends (A.toScore x).toScore ⟨s.evalApp e x⟩ :=
  (s.prismEval e A).sends (A.toScore x).l2

omit [LengthComplete R.G] [EvalRank] in
private lemma dist_total (x y : e.system A) :
    dist (⟨x⟩ : e.Total A) ⟨y⟩ = √A.dim * dist x y := Weight.dist_eq ..

theorem dist_evalApp (x y : R.generic A) :
    dist (s.evalApp e x) (s.evalApp e y) ≤ dist x y := by
  have := BTMetric.rankCC (e.Total A)
  rw [← mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr A.dim_pos),
    ← Row.dist_toScore, ← dist_total, dist_eq_d₂]
  exact (s.sends_evalApp e x).d₂_le (s.sends_evalApp e y)

theorem dist_evalApp_zero (x : R.generic A) :
    dist (s.evalApp e x) 0 = dist x 0 := by
  have := BTMetric.rankCC (e.Total A)
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr A.dim_pos).ne'
  rw [← Row.dist_toScore, ← dist_total, dist_eq_d₂]
  exact (s.sends_evalApp e x).d₂_base

theorem evalApp_dilate_ind (A : Row R.B) {w : ℝ} (hw : 0 < w) (u : A.bdl.Cut) :
    s.evalApp e (dilate w (A.ofScore (.ind u))) = e.pt (s.strip 0 w A.bdl u) := by
  have h := s.sends_evalApp e (dilate w (A.ofScore (.ind u)))
  rw [Row.toScore_dilate, Row.toScore_ofScore, Score2.dilate_eq] at h
  rw [← strip_prismEval _ _ _ hw.le]
  exact congrArg Weight.val (h.unique ((s.prismEval e A).sends_scale_ind u hw))

theorem evalApp_step (x : R.generic A) (hx : (A.toScore x).toScore.FiniteStep) :
    s.evalApp e x = e.pt ((s.prism A.bdl).send (A.toScore x).toScore) := by
  symm
  refine congrArg Weight.val ((s.prism A.bdl).map_send_finiteStep (s.prismEval e A)
    hx (fun z => ⟨e.pt z⟩) (fun _ _ => Weight.ext (e.pt_sup ..)) ?_)
  intro a b h u
  rw [s.strip_prism _ h]
  exact Weight.ext (s.strip_prismEval e A h u).symm

variable [LMS.CompletionTheory.{0}]

omit [LMS.RevalueAPI.{0}] [EvalRank] in
theorem app_step (x : R.generic A) (hx : (A.toScore x).toScore.FiniteStep) :
    s.app x = ((s.prism A.bdl).send (A.toScore x).toScore).pt := by
  symm
  refine congrArg Weight.val ((s.prism A.bdl).map_send_finiteStep (s.prismSystem A)
    hx (fun z => ⟨z.pt⟩) (fun _ _ => Weight.ext (Lat.pt_sup ..)) ?_)
  intro a b h u
  rw [s.strip_prism _ h]
  exact Weight.ext (s.strip_prismSystem A h u).symm

variable [LMS.HaveSections.{0,0}]

open _root_.Filter _root_.Topology MeasureTheory

private theorem section_app (x : R.generic A) :
    v.sections.Good (s.app x) ∧
      ∀ e, v.sections.rep (s.app x) e = s.evalApp e x := by
  let y (n : ℕ) := A.ofScore ((A.toScore x).binApprox n)
  have hy (n) : (A.toScore (y n)).toScore.FiniteStep :=
    (A.toScore x).finiteStep_binStep n
  have gy (n) : v.sections.Good (s.app (y n)) := by
    rw [s.app_step _ (hy n)]
    exact Lat.good_pt _
  have ry (n) (e) : v.sections.rep (s.app (y n)) e = s.evalApp e (y n) := by
    rw [s.app_step _ (hy n), s.evalApp_step _ _ (hy n), Lat.rep_pt]
  have h : Tendsto y atTop (𝓝 x) :=
    (A.continuous_ofScore.tendsto _).comp (A.toScore x).tendsto_binApprox
  have h₀ : Tendsto (fun n => dist x (y n)) atTop (𝓝 0) :=
    by simpa using (tendsto_const_nhds (x := x)).dist h
  have lim (e) : Tendsto (fun n => v.sections.rep (s.app (y n)) e) atTop
      (𝓝 (s.evalApp e x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [ry, dist_comm _ (s.evalApp e x)]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => s.dist_evalApp ..) h₀
  have bd (n) : ∀ᵐ e ∂v.law, dist (v.sections.rep (s.app x) e)
      (v.sections.rep (s.app (y n)) e) ≤ dist x (y n) := by
    obtain ⟨m,hm,k⟩ := v.sections.subseq_tendsto (((s.continuous_app A).tendsto _).comp h)
    filter_upwards [k] with e he
    rw [tendsto_nhds_unique he ((lim e).comp hm.tendsto_atTop), ry]
    exact s.dist_evalApp ..
  have gx : v.sections.Good (s.app x) := by
    refine v.sections.complete _ fun ε hε => ?_
    obtain ⟨n, hn⟩ := (h₀.eventually (ge_mem_nhds hε)).exists
    exact ⟨_, gy n, (bd n).mono fun _ h' => h'.trans hn⟩
  refine ⟨gx, fun e => tendsto_nhds_unique ?_ (lim e)⟩
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg) ?_ h₀)
  intro n
  rw [dist_comm]
  exact (isClosed_le (v.sections.continuous_dist gx (gy n)) continuous_const).closure_subset
    (Measure.dense_of_ae (bd n) e)

theorem good_app (x : R.generic A) : v.sections.Good (s.app x) :=
  (s.section_app x).1

theorem rep_app (x : R.generic A) : v.sections.rep (s.app x) e = s.evalApp e x :=
  (s.section_app x).2 e

/-- Evaluated specialization. -/
def evalSolar : R.generic.Solar e.system where
  toFun := s.evalApp e
  dist_le := s.dist_evalApp e
  dist_zero := s.dist_evalApp_zero e
  map_shift x t := by rw [← rep_app, ← rep_app, app_shift, (s.good_app x).rep_shift]
  map_act i x := by rw [← rep_app, ← rep_app, app_act, (s.good_app x).rep_act]
  map_sum h x y := by
    rw [← rep_app, ← rep_app, ← rep_app, app_sum, (s.good_app x).rep_sum (s.good_app y)]
  map_mul x y := by
    rw [← rep_app, ← rep_app, ← rep_app, app_mul, (s.good_app x).rep_mul (s.good_app y)]

theorem evalSolar_apply (x : R.generic A) : s.evalSolar e x = s.evalApp e x := rfl

end Specialization

namespace Place.Eval

variable (e : v.Eval) [v.canSpec.Good]

abbrev canApp {A} (x : R.generic A) := v.canSpec.evalApp e x

abbrev canSun [LMS.CompletionTheory.{0}] [LMS.HaveSections.{0,0}] :=
  v.canSpec.evalSolar e

end Place.Eval
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
