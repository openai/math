module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Catalog.Spans
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections
public import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Quiz.QuizTransport

/-! # Playing on revalued solids -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Arith Arith.Place

variable [LMS.CompletionTheory.{0}] {R : Arith} {v : R.Place}

theorem Parcel.Won.exists_lat [Complete R] {p : Parcel} {A : Row R.B} {h : ℝ}
    (w : p.Won v.system A h) :
    ∃ x : p.T → v.Lat (A.reps p.I).bdl, p.quiz.Wins h (fun i => (x i).pt) := by
  obtain ⟨y,w⟩ := w
  choose x hx using fun i => (exists_pt_iff _).mpr ⟨_, w.lower i, w.upper i⟩
  exact ⟨x, by rwa [show (fun i => (x i).pt) = y from funext hx]⟩

variable [LMS.RevalueAPI.{0}] (e : v.Eval)

theorem replay_eval [Complete R]
    (d : ∀ {A : Row R.B} (x : v.Lat A.bdl), Quiz.Detect x.pt → rk x.pt = rk (e.pt x))
    (det : ∀ {A} (z : e.system A), Quiz.Detect z)
    {c : Catalog} (s : c.Spans v) : c.Won e.system := by
  intro p h hh
  obtain ⟨A, _, unit, won⟩ := s p h hh
  obtain ⟨x,w⟩ := won.exists_lat
  refine ⟨A, unit, fun i => e.pt (x i), w.replay ?_ ?_ det (fun i => d _ (w.detect i)) ?_⟩
  · intro i
    rw [← e.pt_scalarLat]
    apply e.pt_mono
    rw [← Lat.pt_le, Lat.pt_scalarLat]
    exact w.lower i
  · intro i
    rw [← e.pt_scalarLat]
    apply e.pt_mono
    rw [← Lat.pt_le, Lat.pt_scalarLat]
    exact w.upper i
  · intro i g j t
    rw [LMS.gate, Lat.act_pt, ← Lat.pt_shift, ← Lat.pt_sup,
      LMS.gate, e.act_pt, ← e.pt_shift, ← e.pt_sup]
    apply d
    rw [Lat.pt_sup, Lat.pt_shift, ← Lat.act_pt]
    rw [← mul_div_cancel₀ t hh.ne']
    exact w.detect_sup i g j _

open MeasureTheory Filter

omit [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}] in
private theorem variance {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {r : X → ℝ} {a : ℝ} (cr : Continuous r)
    (m : LMS.Average μ a r) (s : LMS.Average μ (a^2) (fun x => r x ^ 2)) (x : X) : a = r x := by
  have zero : LMS.Average μ 0 (fun x => (a - r x)^2) := by
    convert ((LMS.Average.const (a^2)).sub (m.const_mul (2*a))).add s using 1
    · ring
    · ext
      ring
  have ae : (fun _ => a) =ᵐ[μ] r :=
    ((zero.zero_iff (.of_forall fun _ => sq_nonneg _)).mp rfl).mono fun _ h =>
      sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  exact congrFun (Measure.eq_of_ae_eq ae continuous_const cr) x

theorem Catalog.Spans.replay [Complete R] [LMS.HaveSections.{0,0}]
    [∀ w : v.Eval, w.system.Pure] {c : Catalog} (s : c.Spans v) : c.Won e.system := by
  refine replay_eval e ?_ ?_ s
  · intro A x d
    rw [← x.rep_pt e]
    have h := v.sections.rel_rep x.pt
    refine variance (v.sections.continuous_rk x.good_pt) h.avg_rk ?_ e
    convert h.avg_rk_sq using 1
    unfold Quiz.Detect at d
    rw [d]
    ring
  · intro A z
    unfold Quiz.Detect
    linear_combination 2 * LMS.Disintegration.two_copy z

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
