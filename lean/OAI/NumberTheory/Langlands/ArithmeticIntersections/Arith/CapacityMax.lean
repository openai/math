module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SlopeBreak
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi

/-!
# Capacity as maximum; payoff formula (fc:axes:capacity)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open MeasureTheory

variable (R : Arith) [Coherent R]

theorem capacity_max (X : R.C) (w : ℝ) :
    IsGreatest (Set.range fun s : Sb X => R.chi w s.obj) (R.capacity w X) := by
  constructor
  · let s := R.tors X
    let A := Bundle.of s.quot
    obtain ⟨b⟩ := A.exists_break (-w)
    refine ⟨s.proj.pull b.incl.range, ?_⟩
    dsimp only
    rw [R.chi_pull_of_epic w s.short.epic, Sb.ker_proj, R.chi_of_torsion w s.obj,
      R.capacity_torsion_short w s.short]
    change _ + R.chi w b.incl.range.obj = _ + R.capacity w A.obj
    rw [R.chi_range_of_monic w b.short.monic, A.capacity_eq_dPlus, ← b.peak,
      Bundle.rank_eq_rk, chi, Bundle.deg, neg_mul, sub_neg_eq_add]
  · rintro _ ⟨s,rfl⟩
    exact R.sb_le_capacity w s

theorem capacity_payoff (X : R.C) (w : ℝ) :
    let s := R.tors X
    let σ := (Bundle.of s.quot).slope
    R.capacity w X = R.deg s.obj + ∫ t, max (w+t) 0 ∂σ ∧
      R.capacity w X - R.chi w X = ∫ t, max (-w-t) 0 ∂σ := by
  intro s
  let A := Bundle.of s.quot
  have := DeviationAPI.proof
  rw [R.capacity_torsion_short w s.short, R.chi_exact w s.short, R.chi_of_torsion w s.obj]
  constructor
  · congr 1
    simpa [add_comm] using! (A.capacity_eq_dPlus w).trans (A.dPlus_integral _)
  · rw [add_sub_add_left_eq_sub]
    exact (A.capacity_sub_chi w).trans (A.dNeg_integral _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
