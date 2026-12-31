module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Daylight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Casting.CastEval
public import OAI.NumberTheory.Langlands.RailBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
public import OAI.NumberTheory.Langlands.CAT0RadialCalculus
public import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-!
# Daylight on any radial trace
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run

open Arith Meters
open scoped NNReal

variable {K : LabelKit} {σ : Script K} {B : Base} [HaveSun] [Full B.R]
variable {F : Regs K.groupoid B.R}
variable {E : Set Nat.Primes} {r : Lab K → ℝ} {k : PosReal} {p : Nat.Primes}

variable {T : LMS B.R.B}

structure Sun (P : Run B σ F) (Q : Casting σ p T F.toSGFun)
    (S : B.R.generic.Solar T) : Prop where
  line : Q.anchor = fun A z => S (P.line A z)
  shot : Q.shot = fun i (h : ℝ≥0) => S (dilate (h : ℝ) (P.shot i))

variable {P : Run B σ F} {Q : Casting σ p T F.toSGFun} {S : B.R.generic.Solar T}

lemma Sun.strike (w : Sun P Q S) (f : P.Fired E r k)
    (h : Q.GoodAt r k .always) (i) : dist (P.shot i) 0 ^ 2 = k.val * σ.shots.mass i := by
  have := h (.shot i 1 0)
  change dist (Q.shot i _) (Q.anchor _ _) ^2 = _ at this
  simp only [w.line, w.shot, f.lines.rail.zero, S.map_zero, S.dist_zero, NNReal.coe_one, one_dilate] at this
  simpa using this

lemma Sun.daylight (w : Sun P Q S) (f : P.Fired E r k)
    (h : Q.GoodAt r k .always)
    (line : ∀ A, IsGeoLine (Q.anchor A)) :
    Daylight Q r k := by

  refine ⟨h, ?_, fun A => ?_, fun i a b => ?_⟩
  · rw [w.line] at *
    exact f.lines.rail.map S line
  · rw [w.line, S.dist_zero, f.lines.speed]
  · suffices dist (Q.shot i a) (Q.shot i b) = |(a : ℝ) - b| * dist (P.shot i) 0 by
      rw [this, mul_pow, sq_abs, w.strike f h, mul_comm]
    rw [w.shot]
    apply le_antisymm ((S.dist_le _ _).trans_eq (dist_dilate_dilate _ a.2 b.2))
    have z := abs_dist_sub_le (S (dilate a.val (P.shot i))) (S (dilate b.val (P.shot i))) 0
    rwa [S.dist_zero,S.dist_zero,dist_dilate_zero _ a.2,dist_dilate_zero _ b.2, ← sub_mul,
      abs_mul, abs_of_nonneg dist_nonneg] at z

lemma casting_sun (P : Run B σ F) : Sun P (P.casting p) (B.prime p).canSun :=
  ⟨rfl,rfl⟩

variable [EvalRank]

lemma castEval_sun (P : Run B σ F) (e : (B.prime p).Eval) :
    Sun P (P.castEval e) e.canSun := by
  constructor <;> funext _ _
  all_goals apply Specialization.rep_app

lemma Fired.smooth_casting (h : P.Fired E r k) (hp : p ∈ E) :
    (P.casting p).Smooth (B.prime p).sections := by
  refine ⟨fun _ _ => ?_, h.smooth hp, fun _ _ => ?_⟩
  all_goals apply Specialization.good_app

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run

