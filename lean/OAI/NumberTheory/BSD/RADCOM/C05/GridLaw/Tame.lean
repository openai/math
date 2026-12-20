module

public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Pleasant

/-!
# Polynomial growth of capacity
-/

noncomputable section
open Filter MeasureTheory OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM.HMat

public theorem IsCost.pleasant_capacity [RegionTheory]
    {ι : Type} {I C : HMat ι} (h : I.IsCost C) : Pleasant (I.capacity C) := by
  obtain ⟨K,_,hK⟩ := h.capacity_growth
  refine Pleasant.mono_continuous (by fun_prop) h.continuous_capacity (fun W =>
    le_trans (by rw [dist_zero_right, Real.norm_of_nonneg (h.capacity_nonneg W)]) (hK W))

end OAI.NumberTheory.BSD.RADCOM.HMat
