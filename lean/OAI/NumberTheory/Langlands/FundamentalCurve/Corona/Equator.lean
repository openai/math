module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Transition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Valid.MotionValid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SameGerms.SampleCongruent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSparse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeSampleBasic
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Corona

open ArithmeticIntersections Arith Filter

variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} {P : PrimePlaces R}
variable {m n : PrimeMotion P G}

/-- Two phase systems at the same level have the *same* wire action,
even if their prime motions only agree off a sparse set. -/
public theorem same [R.NeutralTensor] [MeasurableSpace G]
    (hm : m.Valid) (hn : n.Valid) (h : m.Transition n (.id _)) :
    m.D = n.D := by
  have g : m.sample.SameGerms n.sample := by
    constructor
    · intro γ
      exact iff_of_true (m.selected_of_sparse hm.sparse γ) (n.selected_of_sparse hn.sparse γ)
    intro γ
    have tend : Tendsto (fun i => i.2.1) γ.filter cosparse := by
      intro s hs
      have e := γ.avoid_sparse (mem_cosparse.mp hs)
      simp only [Set.mem_compl_iff, not_not] at e
      exact e
    unfold ReturnGerm.theta ReturnGerm.lim
    refine Prod.ext rfl (congrArg lim (Filter.map_congr ?_))
    filter_upwards [tend.eventually h.event] with i hi
    exact congrArg Prod.snd (hi i.2.2)
  unfold PrimeMotion.D Sample.D
  have core := funext g.core
  have act := funext g.act
  rw [core, act]

end OAI.NumberTheory.Langlands.FundamentalCurve.Corona
