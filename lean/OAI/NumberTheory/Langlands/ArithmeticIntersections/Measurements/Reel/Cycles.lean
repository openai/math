module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Special
import OAI.NumberTheory.Langlands.Digit.PeriodProof.Frobenius

/-!
# Rotate row constraints
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel

open Digit Reading PeriodProof Clip
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D]
local notation "R" => AinfC p

omit [Finite D] in
private lemma turn_frob (r : Row p D) (j : ℤ) (x : DA p D) :
    turn r j (DA.frob p D j x) = DA.frob p _ j (r.f x) := by
  induction x using DA.induction_on with
  | smul => rw [frob_gen,map_smul,turn_apply,map_smul,frob_smul]
  | add _ _ ih ih' => rw [map_add,map_add,map_add,map_add,ih,ih']

lemma cycles [PPower p D] : Cycles p D where
  rotate L u j x := by
    obtain ⟨x,rfl⟩ := onto j x
    rw [locFrob_mem,← frobRaw_std j,locFrob_mem,mem_rows_iff]
    refine and_congr_right ?_
    rintro ⟨x,rfl⟩
    refine forall_congr' fun r => forall_congr' fun _ => ?_
    rw [track,twist,Submodule.mem_comap,locFrob_inc]
    dsimp only
    rw [locMap_inc,locMap_inc,turn_frob,← locFrob_inc]
    simpa only [frobRaw_shift,frobRaw_std] using
      (locFrob_mem (j:=j) (x:=inc p _ (r.f x)) (U:=shift _ (std p _))).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel
