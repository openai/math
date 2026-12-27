module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System.CyclicRS

/-!
Cyclic generator criterion.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
open BSD.Common.TruncPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {U : Set ℂ} {a : U}

/-- If a rank-one filtration step spans globally, every nonzero rational
vector in step zero anywhere is a monodromy generator. -/
theorem System.cyclic (V : System ι a) (hU : Uᶜ.Finite) (p : ℤ)
    (hline : ∀ u, Module.finrank ℂ (V.F u p) ≤ 1)
    (hspan : (⨆ u, V.F u p) = ⊤)
    (x : ι → ℚ) (hx : x ≠ 0)
    (u : Univ a) (hxu : (fun i => (x i : ℂ)) ∈ V.F u 0) :
    Submodule.span ℚ (Set.range fun γ => extendMat ℚ (V.M γ) *ᵥ x) = ⊤ := by
  exact V.cyclic_result hU p hline hspan x hx u hxu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
