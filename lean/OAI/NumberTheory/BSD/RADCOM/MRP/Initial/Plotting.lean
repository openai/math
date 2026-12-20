module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Plot
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Approx
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Border
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Tape
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-! Plotting: construction of data for the initial lifts. -/

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

public theorem plotting [HMat.RegionTheory] : Plotting where
  create {T} _ {C} _ _ _ _ _ _ _ _ _ {W} _ _ htri _ hwork hinf _ hη := by
    obtain ⟨t, ht, hle, n, hn, he⟩ := thin_exists hη
    refine ⟨2*n, fun R hR => ?_⟩
    obtain ⟨L, hw, h⟩ := Layout.exists_ready W hR hwork hinf
    exact ⟨L.plot W, hw, ⟨h.space, h.testing, h.design, h.taped⟩,
      h.approx htri ht hle hn he⟩

end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
