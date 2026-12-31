module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ActualAlignment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-!
# Specialization debt at one evaluation

It is monotone in duration and invariant by interval translation.
Translation uses specific functorial cut lattice isomorphisms on windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- Cut action needed for translation invariance of evaluated debt. -/
class WindowTranslation : Prop where
  supplied {R : Arith} {v : R.Place} (s : Arith.Specialization v) [s.Good]
      {a b c d : ℝ} (ab : a ≤ b) (hh : d-c = b-a) :
    ∃ φ : (X : R.C) → Sb (v.reduce a b X) ≃o Sb (v.reduce c d X),
      (∀ {X Y : R.C} (f : Mor X Y) (T : Sb _),
        φ X (((v.reduce a b).map f).pull T) = ((v.reduce c d).map f).pull (φ Y T)) ∧
      (∀ (A : R.Bundle) (x : A.Cut), φ A.obj (s.sp a b A x) = s.sp c d A x) ∧
      (∀ (e : v.Eval) (X : R.C) (T : Sb _), e.len (φ X T).obj = e.len T.obj)

namespace Tape.Label
open _root_.MeasureTheory
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G}


def evalDebt (l : t.Label G) (p) (w a b : ℝ) (f : Profile G) (e : P.Eval p) : ℝ :=
  e.gap (l.actual p w a b f) (l.spKernel p w a b f)

lemma evalDebt_continuous (l : t.Label G) (p w a b f) :
    Continuous (l.evalDebt p w a b f) :=
  Place.Eval.continuous_gap ..

lemma evalDebt_nonneg (l : t.Label G) (p w a b f e) :
    0 ≤ l.evalDebt p w a b f e :=
  Place.Eval.gap_nonneg _ (P.isLocal ..) _ _

namespace ValidAt

variable (v : l.ValidAt p h)
include v
variable [LengthComplete R.G] {w a b c d : ℝ}

lemma evalDebt_eq (hw : 0 ≤ w) (a b f) (e : P.Eval p) :
    l.evalDebt p w a b f e =
      e.len (l.actual p w a b f).obj - e.len (l.spKernel p w a b f).obj := by
  rw [evalDebt,Place.Eval.gap,inf_eq_right.mpr (v.sp_le_actual hw ..)]

lemma integral_evalDebt (hw : 0 ≤ w) (a b f) :
    (∫ e, l.evalDebt p w a b f e ∂P.law p) = l.debt p w a b f := by
  have x := P.isLocal p a b (t.T w).obj
  simp only [v.evalDebt_eq hw,debt]
  rw [integral_sub (Place.integrable_len ..) (Place.integrable_len ..),
    Place.integral_len _ (x.of_monic (Sb.incl_monic _)),
    Place.integral_len _ (x.of_monic (Sb.incl_monic _)),
    Place.len,Place.len,v.tape.places.weight v.mem, div_one,div_one]
  rfl

lemma evalDebt_lip [EvalRank] (hw : 0 ≤ w) (a b f g) (e : P.Eval p) :
    l.evalDebt p w a b f e ≤
      l.evalDebt p w a b g e + width a b * (t.mult * dist f g) := by
  have := v.tape.places.spec v.mem
  have len (f) : e.len (l.spKernel p w a b f).obj =
      width a b * rk (l.kernel w f) := e.len_sp (P.spec p) ..
  rw [v.evalDebt_eq hw,v.evalDebt_eq hw,len,len,dist_eq_mass_sub_add,mul_add,mul_add]
  have sp := mul_le_mul_of_nonneg_left
    ((sub_le_sub_left (rk_mono inf_le_right) _).trans ((v.label.kernel_laws v.tape hw).gap_le g f))
    (show 0 ≤ width a b from le_max_right ..)
  have loc := P.isLocal p a b (t.T w).obj
  have act := v.actual_eval_gap_le e hw a b f g
  have lo := e.gap_nonneg loc (l.actual p w a b g) (l.actual p w a b f)
  rw [Place.Eval.gap] at act
  rw [Place.Eval.gap, inf_comm] at lo
  linarith only [act,lo,sp]

lemma pull_actual_prefix (hw : 0 ≤ w) (ab : a ≤ b) (bc : b ≤ c) (f) :
    ((P.place p).slide a b a c (t.T w).obj).pull (l.actual p w a c f) =
      l.actual p w a b f := by
  have := v.tape.places.spec v.mem
  refine eq_of_forall_le_iff fun X => ?_
  rw [← Mor.gc,v.le_actual_iff hw,v.le_actual_iff hw]
  refine forall_congr' fun B => ?_
  unfold evR spSlotK PrimePlaces.reduce PrimePlaces.sp
  rw [Mor.gc, ← Mor.seq_pull, ← Place.slide_nat,Mor.seq_pull,
    Specialization.slide_prefix_pull_sp _ ab bc]

variable [WindowTranslation]

lemma evalDebt_translate (hw : 0 ≤ w) (ab : a ≤ b) (hh : d-c = b-a) (f) (e : P.Eval p) :
    l.evalDebt p w a b f e = l.evalDebt p w c d f e := by
  have := v.tape.places.spec v.mem
  obtain ⟨φ,pull,sp,len⟩ := WindowTranslation.supplied (P.spec p) ab hh
  have map : φ (t.T w).obj (l.actual p w a b f) = l.actual p w c d f := by
    refine eq_of_forall_le_iff fun X => ?_
    rw [← OrderIso.symm_apply_le,v.le_actual_iff hw,v.le_actual_iff hw]
    refine forall_congr' fun B => ?_
    unfold evR spSlotK PrimePlaces.reduce PrimePlaces.sp
    rw [OrderIso.symm_apply_le,pull,sp]
  rw [v.evalDebt_eq hw,v.evalDebt_eq hw,← map]
  unfold spKernel PrimePlaces.sp
  rw [← sp,len,len]

lemma evalDebt_mono (hw : 0 ≤ w) (hh : b-a ≤ d-c) (f) (e : P.Eval p) :
    l.evalDebt p w a b f e ≤ l.evalDebt p w c d f e := by
  rcases le_total b a with h|h
  · have z := (P.place p).reduce_isZero h (t.T w).obj
    have z' (S : Sb (P.reduce p a b (t.T w).obj)) : S = ⊥ := by
      unfold IsZeroA at z
      simpa using congrArg (fun f => Mor.push f S) z
    rw [evalDebt,z' (l.actual ..),e.gap_of_le bot_le]
    exact evalDebt_nonneg ..
  have := v.tape.places.spec v.mem
  have cc : c ≤ c+(b-a) := by linarith
  have cd : c+(b-a) ≤ d := by linarith
  rw [v.evalDebt_translate hw h (show c+(b-a)-c = b-a by ring)]
  unfold evalDebt spKernel PrimePlaces.sp
  rw [← v.pull_actual_prefix hw cc cd, ← Specialization.slide_prefix_pull_sp _ cc cd]
  exact e.gap_pull (P.isLocal ..) (P.isLocal ..) ..

end ValidAt
end Tape.Label
end OAI.NumberTheory.Langlands.ArithmeticIntersections
