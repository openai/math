module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Fare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Ramp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Actual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Refined
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Bonus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.GridPlus

/-!
# Refined seam comparison laws
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Current
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable (B : AxBlock (Axis z) I)

private lemma pair_absorbs (ne : x ≠ y) (h : 1 ≤ n) :
    (M.pairLayer n B ne).Absorbs (M.pairLayer 1 B ne) := by
  refine Layer.absorbs _ _ ((M.fplus n).isPMat _) (M.redTxn h B) (M.phase_red h B)
    (R.applyTrans _ (fun _ => M.red_mem h)) ?_
  intro Z hz
  have red := R.isReduction_applyTrans_of_rep _ (fun _ => M.red_mem h) hz
  conv at red => arg 1; rw [pow_one]
  exact red

private lemma pair_twin (xy : Twins x y) :
    (M.pairLayer n B xy.ne).Buoyant := by
  apply Layer.buoyant _ xy
  refine Layer.lift_falls _ (Sounder.cleanContact _ p xy) _ (M.pair_absorbs n B xy.ne) ?_
  apply Layer.falls_mod _ xy
  exact
    { clean := Sounder.cleanContact _ p xy
      matched := Layer.matched _ (M.frameBonus 1 B)
      adj := R.adjugate z p B xy }

private lemma pair_trace {J : Type} [Finite J] [LinearOrder J]
    (C : AxBlock (Axis z) J) (xy : Twins x y) (e : I ↪ J) :
    (M.pairLayer n C (e.injective.ne xy.ne)).Buoyant := by
  let f := Grid.other e
  have h := C.part_sub e
  have k := C.part_sub f
  have d := C.part_disjoint (Grid.disjoint_other e)
  refine Layer.Connection.tow (e := e)
    (S := (M.fplus n).stack e f h k d) ?_ xy (M.pair_twin n (C.part e) xy)
  exact
    { eq := rfl
      traces := M.traces_held n e f h k d (Grid.cover_other e) _
      relay := fun hc => M.phase_stack_right n e f h k d hc }

public lemma pair_buoyant (ne : x ≠ y) :
    (M.pairLayer n B ne).Buoyant := by
  have xy : Twins (0 : Fin 2) 1 := ⟨by decide,by decide⟩
  exact M.pair_trace n B xy (PhaseEvents.pairIndices ne)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
