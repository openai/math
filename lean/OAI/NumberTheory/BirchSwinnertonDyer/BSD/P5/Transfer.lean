module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Endgame.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Base.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.EulerAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# From central germs to continuation over number fields

Given central data for the potentials, combine with the Euler
comparison. Transfer by restriction of scalars.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open _root_.CategoryTheory CategoryTheory Set Filter Real MeasureTheory InnerProductSpace
open Common P3.Potential P4 Relative P6.Interpolation
open scoped TensorProduct Topology
open Behavior


lemma entry_exists (A : AV ℚ) :
    ∃ S : Finset Nat.Primes, Guarded S ∧ Entry S A.toGS.primary :=
  (eventually_guarded.and (eventually_entry _)).exists

variable {B : Basin} {S : Finset Nat.Primes}
  {K : Type} [Field K] [NumberField K] [Places K]

/-- Combine with Euler. -/
theorem CentralGerm.base {A : AV ℚ} {v : ℝ}
    (h : CentralGerm (R B A S) A.rank (log v)) (hv : 0 < v)
    (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    Base (R B A S) A.euler.L (1/2) A.rank v :=
  let e := (euler_av B A hs ha).restored
  ⟨e.atomic,e.analytic,e.nonzero,e.matches_log,h.order,h.value,hv⟩


theorem base_of_res (A : AV K) {v}
    (h : Base (R B (A.res ℚ) S) (A.res ℚ).euler.L (1/2) (A.res ℚ).rank v) :
    Base (R B (A.res ℚ) S) A.euler.L (1/2) A.rank v := by
  rw [A.rank_res ℚ] at h
  refine Endgame.base_congr h (fun z (hz : 1/2 < z.re) => ?_)
  rw [A.res_euler ℚ]
  exact A.eulerCompatible.good.L_induce ℚ (by linarith)

theorem global_of_base (X : AV ℚ) {L r v}
    (h : Base (R B X S) L (1/2) r v) (hs : Guarded S) (ha : Entry S X.toGS.primary) :
    Global (R B X S) L (1/2) r v :=
  h.global (euler_av B X hs ha).growth

open scoped ComplexOrder in
theorem av_pos (A : AV K) (x : ℝ) (hx : 1/2 < x) : 0 < A.euler.L x :=
  A.eulerCompatible.good.L_pos A.eulerCompatible.isReal (by linarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
