module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.PrismModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-!
# Aggregation at a capturing width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open MeasureTheory

variable {R : Arith} {v : R.Place} {ι : Type*} [Fintype ι]

section

variable (s : Specialization v) (w : PosReal) (A : R.Bundle) (x : ι → A.Cut)

lemma deficit_continuous : Continuous (fun e : v.Eval => s.deficitAt e.len w A x) :=
  continuous_const.sub (Place.Eval.continuous_len ..)

lemma deficit_integrable : Integrable (fun e : v.Eval => s.deficitAt e.len w A x) v.law :=
  (integrable_const _).sub (v.integrable_len _)

lemma deficit_integral :
    ∫ e : v.Eval, s.deficitAt e.len w A x ∂v.law = s.deficitAt v.len w A x := by
  have h := (v.isLocal_reduce ..).of_monic (s.added w A x).incl_monic
  simp only [deficitAt]
  rw [integral_sub (integrable_const _) (v.integrable_len _), v.integral_len h]
  simp

end

variable {s : Specialization v} {w : PosReal} {A : R.Bundle} {x : ι → A.Cut}

/-- Capture descends to the aggregate. -/
lemma captured_of_eval (h : ∀ e : v.Eval, s.Captured e.len w A x) :
    s.Captured v.len w A x := by
  intro d
  rw [← deficit_integral, ← deficit_integral]
  exact integral_mono (s.deficit_integrable d A x) (s.deficit_integrable w A x) fun e => h e d

lemma loss_integral (h : ∀ e : v.Eval, s.Captured e.len w A x) :
    ∫ e : v.Eval, s.lossAt e.len A x ∂v.law = s.lossAt v.len A x := by
  simp_rw [fun e => (h e).loss]
  rw [(captured_of_eval h).loss, deficit_integral]

lemma loss_integrable (h : ∀ e : v.Eval, s.Captured e.len w A x) :
    Integrable (fun e : v.Eval => s.lossAt e.len A x) v.law := by
  simp_rw [fun e => (h e).loss]
  exact s.deficit_integrable ..

lemma loss_continuous (h : ∀ e : v.Eval, s.Captured e.len w A x) :
    Continuous (fun e : v.Eval => s.lossAt e.len A x) := by
  simp_rw [fun e => (h e).loss]
  exact s.deficit_continuous ..

lemma Captured.eval [R.Coherent] (h : s.Captured v.len w A x)
    (hs : ∀ e : v.Eval, s.Prismatic e.len) (e : v.Eval) :
    s.Captured e.len w A x := by
  intro d
  rcases le_total d w with hd | hd
  · exact (hs e).deficit_mono x hd
  let f (e : v.Eval) := s.deficitAt (v := v) (Place.Eval.len e) d A x - s.deficitAt e.len w A x
  have hf : 0 ≤ f := fun e => sub_nonneg.mpr ((hs e).deficit_mono x hd)
  have hz : ∫ t, f t ∂v.law = 0 := by
    refine le_antisymm ?_ (integral_nonneg hf)
    unfold f
    rw [integral_sub (deficit_integrable ..) (deficit_integrable ..),
      deficit_integral, deficit_integral]
    exact sub_nonpos.mpr (h d)
  have he := (integral_eq_zero_iff_of_nonneg hf
    ((s.deficit_integrable d A x).sub (s.deficit_integrable w A x))).mp hz
  have hc : Continuous f :=
    (s.deficit_continuous d A x).sub (s.deficit_continuous w A x)
  exact sub_nonpos.mp (congrFun (Measure.eq_of_ae_eq he hc continuous_const) e).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
