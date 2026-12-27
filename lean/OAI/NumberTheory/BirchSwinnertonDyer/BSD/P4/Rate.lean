module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Anvil.Prices
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Freight


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Anvil

theorem Context.exists_adequate (C : Context) : ∃ c, Adequate C c := by
  exact Anvil.prices C

noncomputable def Context.rate (C : Context) := C.exists_adequate.choose

lemma Context.rate_adequate (C : Context) : Adequate C C.rate :=
  C.exists_adequate.choose_spec

lemma Context.one_le_rate (C : Context) : 1 ≤ C.rate := C.rate_adequate.1

theorem Ribbon.Ctrl.prices {C : Context} {I : Type} {u : I → ℝ} {X : I → Ribbon}
    (hx : Ribbon.Ctrl C u X) (h : ∀ i, (X i).leaves = ∅) (A : Primary) :
    Prices C.rate u hx.valid A :=
  C.rate_adequate.2 hx h A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
