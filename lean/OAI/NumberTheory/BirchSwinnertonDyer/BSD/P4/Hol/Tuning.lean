module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Begins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Press
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Air


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol

theorem tune_customs {V : Primary} {F} (h : V.obj.Customs F)
    {r} (hr : ∀ x ∈ F, r ⬝ᵥ x = 0) (v) :
    Tune V r v := by
  obtain ⟨P,hv,t⟩ := h v
  rw [← hv]
  exact Proxy.Prints.tune (P.prints Set.univ (fun _ => trivial) _ (fun _ hx => hr _ (t hx)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol
