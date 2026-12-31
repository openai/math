module

public import OAI.NumberTheory.Langlands.LMS.Solar.Ticks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.RebasedCredit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarModel
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Indicators as credible charges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open _root_.Filter _root_.Topology

variable {R : Arith}

section

variable [LengthComplete R.G] {T : LMS R.B} (A : Row R.B)

variable (P : Prism A.bdl.Cut (0 : Weight A.dimPos (T A)))
    (f : R.generic.Solar T)

lemma dim_J_of_prism (hf : ∀ x, (P.send (A.toScore x).toScore).val = f x)
    (x : R.generic A) (z : T A) :
    A.dim * f.J x z = P.J (A.toScore x).toScore ⟨z⟩ := by
  rw [P.J_eq_neg_busemann (A.toScore x).l2, mul_comm, ← eq_div_iff A.dim_ne_zero]
  apply Tendsto.limUnder_eq
  refine (((P.rayEnd _).tendsto_Q 0 ⟨z⟩).neg.div_const _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Tits.Q, P.ray_rayEnd (A.toScore x).l2 ht, P.rayEnd_speed (A.toScore x).l2,
    dist_comm (Weight.mk z), Weight.dist_eq]
  have hd := hf (dilate t x)
  rw [Row.toScore_dilate, Score2.dilate_eq] at hd
  change (P.send ((A.toScore x).toScore.scale t)).val = _ at hd
  rw [hd, show (A.dimPos : ℝ) = A.dim from rfl]
  have he := Row.dist_toScore x 0
  rw [Row.toScore_zero, Score2.dist_eq] at he
  change (A.toScore x).toScore.d2 0 = _ at he
  rw [he]
  simp only [mul_pow, Real.sq_sqrt A.dim_pos.le]
  rw [div_eq_iff A.dim_ne_zero]
  ring

lemma ticks_of_prism (hf : ∀ x, (P.send (A.toScore x).toScore).val = f x)
    (z : T A) :
    f.ticks A z = P.toll ⟨z⟩ := by
  funext u
  rw [LMS.Solar.ticks, dim_J_of_prism A P f hf, Row.toScore_ofScore]
  rfl

end

variable [R.Coherent] [LMS.CompletionTheory.{0}] {v : R.Place}
    (s : Specialization v) [s.Good]

lemma ticks (A : Row R.B) (z : v.system A) :
    s.solar.ticks A z = (s.prismSystem A).toll ⟨z⟩ :=
  ticks_of_prism _ _ _ (fun _ => rfl) _

lemma credible_ticks (A : Row R.B) (z : v.system A) :
    s.Credible v.len A.bdl (s.solar.ticks A z) := by
  rw [ticks]
  have := BTMetric.rankCC (v.Total A)
  exact (s.prismSystem_model A).credible _

variable [LMS.RevalueAPI.{0}] [EvalRank] [LMS.HaveSections.{0,0}]

lemma ticks_eval (e : v.Eval) (A) (z : e.system A) :
    (s.evalSolar e).ticks A z = (s.prismEval e A).toll ⟨z⟩ :=
  ticks_of_prism _ _ _ (fun _ => rfl) _

lemma credible_ticks_eval (e : v.Eval) (A : Row R.B) (z : e.system A) :
    s.Credible e.len A.bdl ((s.evalSolar e).ticks A z) := by
  rw [ticks_eval]
  have := BTMetric.rankCC (e.Total A)
  exact (s.prismEval_model e A).credible _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
