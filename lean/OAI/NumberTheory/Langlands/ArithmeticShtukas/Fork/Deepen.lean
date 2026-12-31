module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.BoundedCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Approximation from below by cuts bounded below in slope
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

open FundamentalCurve.Jet

theorem deepen {R : Arith} [Coherent R] {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G] {m : Sample P G} (h : m.OptimizerLaws)
    {C Y} (hy : m.Code C Y) {ε : ℝ} (he : 0 < ε) :
    ∃ Z ≤ Y, dist Y Z < ε ∧ Deep m C Z := by
  obtain ⟨u,hu⟩ := exists_gt (max 0 (-(C.d Y).toReal / ε))
  rw [max_lt_iff, div_lt_iff₀ he] at hu
  let Z := C.degree.topOpt ⊥ Y u
  have hz := C.degree.topOpt_mem (b := Y) bot_le u
  have le : Z ≤ Y := hz.1.2
  have pay (T) (ht : T ≤ Y) :
      C.d T + ↑(u * (rk T - rk Z)) ≤ C.d Z :=
    shift0 ((C.degree.reward_le_optVal (a := ⊥) ⟨bot_le,ht⟩ u).trans hz.2.ge) (by rw [mul_sub])
  refine ⟨Z, le, ?_, ?_, -u, ?_⟩
  · have p := (pay Y le_rfl).trans (hy.core.neutral.nonpos Z)
    rw [← EReal.coe_toReal (C.d_ne_top Y) (Bundle.d_ne_bot.mpr hy.rational),
      ← EReal.coe_add, EReal.coe_nonpos] at p
    rw [dist_comm, dist_eq_rdist, rdist_of_le le]
    apply lt_of_mul_lt_mul_left _ hu.1.le
    linarith only [p, hu.2]
  · have prob : m.Problem C ⊥ Y [] :=
      ⟨h.core_bot hy.core.neutral, hy.core, bot_le, by rw [C.degree.bot]; simp, CutTilt.uses_nil _⟩
    simpa only [CutTilt.charges_nil, add_zero] using h.core_topOpt prob u
  · intro T ht
    rw [neg_mul, ← mul_neg, neg_sub]
    exact pay T (ht.trans le)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
