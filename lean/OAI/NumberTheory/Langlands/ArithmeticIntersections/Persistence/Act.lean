module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.System.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting.ActingEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting.CastPrint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Reading the script on integrated states and each evaluation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Arith Meters Selection EN

namespace Horizon
variable {K : LabelKit} {R : Arith} [HaveSys]
    {v : R.Place} {F : Regs K.groupoid R} (D : Horizon v F)

def read {A} (x : v.system (F.row A)) : State D.loc A :=
  Classical.epsilon fun y => D.reg y ∧ D.rep y = x

lemma read_spec {A} {x : v.system (F.row A)} (hx : D.Regular x) :
    D.reg (D.read x) ∧ D.rep (D.read x) = x :=
  Classical.epsilon_spec hx

end Horizon

namespace System
variable {B : Base} [HaveSun] [Full B.R] {T : Script finiteKit}
    (D : System B T)

def act (w p) : Acting T p (State (D.states w p).loc) :=
  ((D.run w).casting p).toActing.map fun _ => (D.states w p).read

def atEval (w) {p} (ω : (B.prime p).Eval) :
    Acting T p (State ((D.states w p).fiber ω)) :=
  (D.act w p).map fun _ => (D.states w p).eval ω

namespace Valid
variable {D} {r} (h : D.Valid r) (w : PosReal)
include h

lemma reg_sample (p) (i : T.samples.Name p) :
    (D.states w p).reg ((D.act w p).sample i) :=
  ((D.states w p).read_spec (h.sample w p i)).1

lemma rep_sample (p) (i : T.samples.Name p) :
    (D.states w p).rep ((D.act w p).sample i) = (D.run w).sample i :=
  ((D.states w p).read_spec (h.sample w p i)).2

lemma reg_shot (p i t) :
    (D.states w p).reg ((D.act w p).shot i t) :=
  ((D.states w p).read_spec (h.shot w p i t)).1

lemma rep_shot (p i t) :
    (D.states w p).rep ((D.act w p).shot i t) = ((D.run w).casting p).shot i t :=
  ((D.states w p).read_spec (h.shot w p i t)).2

variable {p : Nat.Primes} (ω : (B.prime p).Eval)

lemma eval_sample (i : T.samples.Name p) :
    (B.prime p).sections.rep ((D.run w).sample i) ω =
      (D.states w p).image ω ((D.atEval w ω).sample i) := by
  rw [← h.rep_sample w p i]
  exact (h.states w p).eval _ _ (h.reg_sample w p i)

lemma eval_shot (i t) :
    (B.prime p).sections.rep (((D.run w).casting p).shot i t) ω =
      (D.states w p).image ω ((D.atEval w ω).shot i t) := by
  rw [← h.rep_shot w p i t]
  exact (h.states w p).eval _ _ (h.reg_shot w p i t)

lemma eval_line (A t) :
    (B.prime p).sections.rep (((D.run w).casting p).anchor A t) ω =
      ((D.states w p).image ω).line A t := by
  rw [h.line, Print.line, Print.line]
  have a := h.states w p
  unfold anchor
  rw [a.eval _ _ (a.good.reg_warm _ (a.good.reg_zero _)),
    a.good.eval_warm _ _ (a.good.reg_zero _), a.good.eval_zero]

lemma atEval_goodAt {c : Condition} (hc : c.holds (B.sectors ω)) :
    (D.atEval w ω).GoodAt r w c := by
  have e : (D.run w).castEval ω = (D.atEval w ω).cast ((D.states w p).image ω) := by
    exact Casting.ext _ _ (h.eval_line w ω)
      (h.eval_sample w ω) (h.eval_shot w ω)
  refine ((D.atEval w ω).stage.correct_iff ..).mp ?_ c hc
  rw [← Acting.correct_cast _ ((D.states w p).image ω), ← e]
  change ((D.run w).castEval ω).Correct _ _ (1 * _)
  rw [one_mul]
  exact h.correct w trivial ω

lemma atEval_good : (D.atEval w ω).GoodAt r w .always :=
  h.atEval_goodAt w ω trivial

lemma act_good (p) : (D.act w p).GoodAt r w .always :=
  Acting.goodAt_of_eval (h.states w p).good
    (Acting.rel_eval (h.states w p).good
      (fun i => ⟨h.reg_sample w p i, fun _ => rfl⟩)
      (fun i t => ⟨h.reg_shot w p i t, fun _ => rfl⟩)) (h.atEval_good w)

lemma loc_rate (p A) : (D.states w p).loc.rate A = w * r A := by
  have e := h.line w p A 1
  have a := ((B.prime p).canSun.dist_zero ((D.run w).line A 1))
  change dist (((D.run w).casting p).anchor A 1) _ = _ at a
  rw [e] at a
  have b := (D.states w p).rep.line_sq A
  rw [a, (h.fired w).lines.speed] at b
  simpa using b.symm

lemma shot_sq (i) :
    dist ((D.run w).shot i) 0 ^ 2 = w * T.shots.mass i := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have e := (D.states w p).rep.norm_sq ((D.act w p).shot i 1)
  rw [h.rep_shot, ((h.act_good w p).shot i 1).1] at e
  simpa [Run.casting, LMS.Solar.dist_zero] using e

variable [EvalRank]

lemma specialize_shot (i) (t : NNReal) :
    ω.canSun (dilate t.val ((D.run w).shot i)) =
      (D.states w p).image ω ((D.atEval w ω).shot i t) := by
  rw [← h.eval_shot]
  exact (Specialization.rep_app ..).symm

lemma specialize_line (A t) :
    ω.canSun ((D.run w).line A t) = ((D.states w p).image ω).line A t := by
  rw [← h.eval_line]
  exact (Specialization.rep_app ..).symm

lemma fiber_rate (A) : ((D.states w p).fiber ω).rate A = w * r A := by
  have e := ((D.states w p).image ω).line_sq A
  rw [← h.specialize_line, LMS.Solar.dist_zero, (h.fired w).lines.speed] at e
  simpa using e.symm

end Valid
end System
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
