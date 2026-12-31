module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Roll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BX.BX
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.StageTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch.Valid.Schedulable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape.TapeValid

/-! # Width change on finite primes -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith Selection

variable {B : Base} {T : PlaceTower} {C : GField → ℝ} {E : Set Nat.Primes}
    [HaveSun] [B.Valid] [B.R.Grouping] [B.R.GroupingEval] [Theory] [First.BX]

omit [HaveSun] [Theory] [First.BX] in
theorem initial_nonempty (hi : Initial E) : E.Nonempty := ⟨_, hi.two⟩

private theorem narrow_one (hi : Initial E) {o : OrdFrame}
    {P : Swatch B o.loom (First.wide o T C E)} (w : P.Valid E) :
    ∃ Q : Swatch B o.loom (First.narrow o T C), Q.Valid E ∧
      ∀ d p, p ∈ E → Q.mark d p = P.mark d p := by
  obtain ⟨D, hd, M, hm, e⟩ := w.realize (initial_nonempty hi)
  have := hd.lift
  have := D.lift.blue
  obtain ⟨N, hn, en⟩ := First.BX.narrow hi.fin hi.two hi.three M hm
  refine ⟨⟨P.stage, D.record N⟩, ⟨w.stage, (hd.play _ hn).1⟩, ?_⟩
  intro d p hp
  change (D.record N).mark d p = P.tape.mark d p
  simp only [Tape.mark, iSup_apply]
  apply iSup_congr
  intro t
  funext ω S V
  have hh (i) : (D.record N).eval t ω i = P.tape.eval t ω i := by
    rw [← e.eval t hp]
    unfold Tape.eval
    change (B.prime p).sections.rep (D.loc _ _ (N.sample i)) _ = _
    rw [en]
    rfl
  change d.gens p S V _ _ ((D.record N).eval t ω) = _
  rw [funext hh]
  rfl

theorem narrow {u : Basis} {b : Marking B}
    (hi : Initial E) {P : Roll B T C u (.wide E)} (w : P.Valid b E) :
    ∃ Q : Roll B T C u .narrow, Q.Valid b E := by
  choose q hq eq using fun o => narrow_one hi (w.ordinary o)
  let Q : Roll B T C u .narrow := ⟨q, P.proto⟩
  refine ⟨Q, hq, w.proto, fun p hp => (w.joint p hp).mono ?_⟩
  have e : Q.ordMarking p = P.ordMarking p := by
    simp only [Roll.ordMarking, iSup_apply]
    exact iSup_congr fun o => eq o _ _ hp
  rw [Pi.sup_apply, Pi.sup_apply (b ⊔ P.proto.marking) _ _, e]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
