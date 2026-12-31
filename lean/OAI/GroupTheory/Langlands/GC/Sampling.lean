module

public import OAI.NumberTheory.Langlands.PNT.PNTDensity
public import OAI.GroupTheory.Langlands.GC.Mark

/-!
# Detection by all places
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

theorem sampling [PNT.FrobeniusDensity] : Sampling := by
  refine ⟨?_⟩
  intro K _ _ N h g
  have d := PNT.FrobeniusDensity.dense_arithmetic (F := K) Filter.univ_mem
  exact closure_minimal (by
    rintro _ ⟨v,_,x,rfl⟩
    exact N.isNormal'.conj_mem _ (h _ _) x)
    (N.toOpenSubgroup.isClosed) (d g)

end OAI.GroupTheory.Langlands.GC
