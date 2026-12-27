module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Proof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cap

/-!
# Signed central value

Using CM theory, modularity and analytic facts, prior to our Selmer calculations.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open scoped Real

theorem center : (E 1).entireL 1 = (E 1).period / 8 := by
  obtain ⟨c,hc,e⟩ := Spindle.xi_pos (E 1) X.f_ne
  have h : ‖(E 1).entireL 1‖ = (E 1).period / 2 / 4 := by
    rw [Prim.half_period]
    exact Prim.norm_entireL
  have eq : (E 1).entireL 1 = ((2*π*c : ℝ) : ℂ) := by
    rw [(E 1).entireL_one, e]
    push_cast
    rfl
  rw [eq, Complex.norm_of_nonneg (by positivity)] at h
  rw [eq, h]
  push_cast
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L
