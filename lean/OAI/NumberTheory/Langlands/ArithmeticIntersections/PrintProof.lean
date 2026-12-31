module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Readings
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Power
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.DivideRun
import OAI.NumberTheory.Langlands.Digit.MovesBound
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-! # Printed readings and refinements -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Digit Arith BLine

variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower} {m : Marking B}

namespace Persistence.Portable.Correct
variable {P : Portable B T} (h : P.Correct)
include h

lemma printed_sample w p D U :
    P.printed w p D U = (P.run w).sample (p := p) ⟨D,U⟩ :=
  h.rep_sample w p _

lemma power_printed p (D : ALab finiteKit) U :
    Powers (B.prime p).system P.regs (A := D.lab)
      (fun w => P.printed w p D U) := by
  simp_rw [h.printed_sample]
  exact h.power_sample p ⟨D,U⟩

lemma printedMoves [API] [EvalRank] (hm : P.marking ≤ m) :
    P.PrintedMoves m := by
  intro w p S V hv D _ U hU
  refine ⟨(h.register w hv hU).mono (hm p),fun z hz => ?_⟩
  filter_upwards [hU.presented.locallyConstant hv.sub hv.isOpen hz,
    continuous_pt.continuousAt.eventually (hv.isOpen.eventually_mem hz)] with y he hy
  have a := hU.presented.isShell hy
  have f := ((h.digits w p).model.laws D).dSq a (hU.presented.isShell hz)
  rw [physical_dSq_zero_of_eqOn a he,mul_zero] at f
  simp at f
  exact congrArg (P.states w p).rep.app f

end Persistence.Portable.Correct

namespace BX.Ordinary.Correct
open Selection
variable {C : GField → ℝ} {o : OrdFrame} {X : Ordinary B T C o} (h : X.Correct)
include h

lemma eval_printed t p (e : (B.prime p).Eval) D U :
    (B.prime p).sections.rep (X.printed t p D U) e =
      X.lift.fiber t e ((X.screen.ordModelAt p e).read D U) := by
  have := h.lift
  have := X.lift.blue
  exact X.lift.eval t e _
    (h.screen.reg_ordModel (Set.mem_univ p) (Place.sector_self _) D U)

lemma printed_sample t p D U :
    X.printed t p D U = (X.screen.run X.lift t).sample (p := p) ⟨D,U⟩ := by
  have := h.lift
  have := X.lift.blue
  change X.lift.loc t _ (X.sky.res _ _) = _
  rw [Sky.Grouped.res_self]
  rfl

lemma divides_printed {a} (ha : Divisions (X.screen.run X.lift) a Set.univ)
    p (D : o.replica) U :
    Divides a (B.prime p).system (L := D.obj.lab) (fun t => X.printed t p D U) := by
  simp_rw [h.printed_sample]
  exact ha.sample (Set.mem_univ p) _

open Filter
open scoped _root_.Topology

lemma printedMoves_aux [API] (hm : X.marking ≤ m)
    (lamp : ∀ {p : Nat.Primes} {S : Study (Tilt p (Cp p))} {V}, S.Domain V →
      ∀ {D : o.replica} [∀ i, PPower p (D.seq i)]
        {U : Tilt p (Cp p) → OShell p (fun i => D.seq i)},
        WideMovesOn o.digitScale S V U →
        Quiet o.digitScale V U ∧
        (BranchMovesOn o.digitScale S V U →
          ∀ z, pt z ∈ V → ∀ᶠ y in 𝓝 z, (o.digit p D).dSq (U y) (U z) ≤ 0)) :
    X.PrintedMoves m := by
  intro t p S V hv D _ U hU
  obtain ⟨quiet,still⟩ := lamp hv hU
  have := h.lift
  have := X.lift.blue
  refine ⟨(h.screen.ordinary_register (by norm_num) X.lift t
    (Set.mem_univ p) hv hU quiet).mono (hm p), fun hb z hz => ?_⟩
  filter_upwards [still hb z hz,
    continuous_pt.continuousAt.eventually (hv.isOpen.eventually_mem hz)] with y he hy
  have a := h.screen.ordModel (Set.mem_univ p) (Place.sector_self _)
  have f := (a.laws D).dSq (hU.valid hy) (hU.valid hz)
  rw [one_mul] at f
  have g := le_antisymm (f.trans_le he) (sq_nonneg _)
  simp at g
  exact congrArg (X.lift.loc t _).app g

end BX.Ordinary.Correct
end OAI.NumberTheory.Langlands.ArithmeticIntersections
