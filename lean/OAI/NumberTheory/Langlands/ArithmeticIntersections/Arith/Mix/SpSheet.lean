module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix.SpSlope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix.SpModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Sheets representing specialization at bounded durations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix

open scoped Ac

variable {R : Arith} {v : R.Place}

/-- A monotone choice of integral subobject, representing the specialization by
reduced image at every width up to D (and with a companion factor). -/
structure Sheet (s : Specialization v) (C : R.Bundle) (D : ℝ) where
  lift : C.Cut → Sb C.obj
  mono : Monotone lift
  rep {a b} (h : width a b ≤ D) (Y) :
    model (lift Y) (v.window a b) = s.sp a b C Y
  tensor {a b} (h : width a b ≤ D) (S : R.Bundle) (Y) :
    (v.reduce a b).sub ((lift Y).tensor (⊤ : Sb S.obj)) =
      s.sp a b (C.tensor S) (Y.tensor ⊤)

def Sheets (s : Specialization v) : Prop := ∀ C D, Nonempty (Sheet s C D)

variable {s : Specialization v} {C : R.Bundle} {D : ℝ}
variable [s.Good] [SlopeTensor R] [EvalRank]

namespace Sheet
variable (p : Sheet s C D) (e : v.Eval)

omit [SlopeTensor R] in
theorem trace_lift (Y) (t) (ht : 0 < t) (hle : t ≤ D) :
    e.trace (p.lift Y).quot t = (C.rank - rk Y) * t := by
  have hw : width (-t) 0 = t := by simp [width, max_eq_left ht.le]
  have hl := v.isLocal_window (-t) 0
  have h := tensor_q e hl (p.lift Y)
  rw [e.len_tensor C hl, e.len_window, p.rep (hw.le.trans hle), e.len_sp, hw] at h
  change C.rank * t = t * rk Y + e.trace (p.lift Y).quot t at h
  rw [sub_mul, h, mul_comm t]
  abel

theorem pure (Y) {t} (h : t < D) : Pure v t (p.lift Y) (rk Y) := by
  intro e W hw
  have q := tensor_q e hw.isLocal (p.lift Y)
  rw [e.len_tensor C hw.isLocal, len_tensor_exact e (p.trace_lift e Y) hw h] at q
  linarith only [q]

/-- Window gap as a difference of traces. -/
theorem formula {a b} (hw : width a b ≤ D) (Y Z) :
    e.gap (s.sp a b C Y) (s.sp a b C Z) = (C.rank - rk Z) * width a b -
      e.trace (p.lift Y ⊔ p.lift Z).quot (b - a) := by
  have hl := v.isLocal_window a b
  rw [← p.rep hw, ← p.rep hw, gap_model e hl, p.rep hw, e.len_tensor C hl, e.len_window,
    e.len_sp, sub_mul, ← TraceKit.len_reduce, mul_comm (rk Z)]
  rfl

theorem win {t} (ht : 0 < t) (hle : t ≤ D) (Y Z) :
    e.winGap s C t Y Z = C.rank - rk Z - e.trace (p.lift Y ⊔ p.lift Z).quot t / t := by
  have hw : width (-t) 0 = t := by simp [width, max_eq_left ht.le]
  rw [Place.Eval.winGap, p.formula e (hw.le.trans hle), hw, sub_div]
  simp [ht.ne']

theorem of_ge {t W} (hw : v.Killed t W) (ht : t < D)
    {Y Z : C.Cut} (hle : Z ≤ Y) :
    e.gap (model (p.lift Y) W) (model (p.lift Z) W) =
      (rk Y - rk Z) * e.len W := by
  have hm : model (p.lift Z) W ≤ model (p.lift Y) W :=
    (tRight W).sub_mono (p.mono hle)
  rw [Place.Eval.gap, inf_eq_right.mpr hm, p.pure Y ht e hw, p.pure Z ht e hw, sub_mul]

theorem upper {t W} (hw : v.Killed t W) (ht : t < D) (Y Z) :
    e.gap (model (p.lift Y) W) (model (p.lift Z) W) ≤ gap Y Z * e.len W := by
  rw [gap, ← p.of_ge e hw ht inf_le_left]
  apply e.gap_mono (hw.isLocal.tensor_left _) le_rfl
  exact (tRight W).sub_mono (p.mono inf_le_right)

theorem lower {t W} (hw : v.Killed t W) (ht : t < D) {d} (hd : 0 < d) (hle : d ≤ D)
    (Y Z) :
    e.winGap s C d Y Z * e.len W - C.rank * e.trace W d ≤
      e.gap (model (p.lift Y) W) (model (p.lift Z) W) := by
  rw [p.win e hd hle, gap_model e hw.isLocal, e.len_tensor C hw.isLocal, p.pure Z ht e hw]
  have hs := e.slope_le_of_epic (p.lift Y ⊔ p.lift Z).proj_epic 0
  rw [e.slope_bundle C] at hs

  linarith only [mul_le_mul_of_nonneg_right hs (e.trace_nonneg W d),
    len_tensor_bound e (p.lift Y ⊔ p.lift Z).quot (hw.mono ht.le) hd hle]

end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix
