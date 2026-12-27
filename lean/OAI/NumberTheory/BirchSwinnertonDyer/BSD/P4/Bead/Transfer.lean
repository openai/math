module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.YStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Forecast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Tuning
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Drive


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open Common

variable {C : Context} (B : Bead C)

theorem rowY_zero (V : Primary)
    {F : Submodule ℂ (V.obj.ι → ℂ)} (h : V.obj.Customs F)
    {r : V.obj.ι → ℂ} (hr : ∀ x ∈ F, r ⬝ᵥ x = 0) :
    B.rowY V r = 0 := by
  exact XY.transfer B V r (fun _ => Hol.tune_customs h hr _)

theorem period_vanishes {G : GS ℚ} [G.IsSplitSemiAV] {a} (M : OneMotive G a)
    (l : Module.Dual ℂ (G.LieOver ℂ)) :
    ∀ x ∈ LinearMap.ker M.per, (fun i => l (M.perCol i)) ⬝ᵥ x = 0 := by
  intro x hx
  have h : l (M.per x) = 0 := by rw [LinearMap.mem_ker.mp hx,map_zero]
  rw [M.per_apply, map_sum] at h
  exact (Finset.sum_congr rfl (fun _ _ => by rw [map_smul, smul_eq_mul, mul_comm])).trans h

theorem rowY_low {G : GS ℚ} [G.IsSplitSemiAV] {a} (M : OneMotive G a)
    (l : Module.Dual ℂ (G.LieOver ℂ)) :
    B.rowY M.primary (fun i => l (M.perCol i)) = 0 :=
  B.rowY_zero _ (Primary.motive_candidate M).customs (period_vanishes M l)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
