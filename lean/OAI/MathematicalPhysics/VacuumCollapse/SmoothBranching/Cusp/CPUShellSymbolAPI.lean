module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Indicial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULowWordComp

/-!
# Computing the indicial coefficients

Contract for building the low motor's coefficients and their slope.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp

set_option autoImplicit false
public section

open Ultra Feas
open scoped Matrix.Norms.Elementwise

class SymbolPaid : Prop where
  code {P : Plan} {W : Work} {n : Hy ℕ} {r : Var Frame.Rates} {e : Var ℝ}
      {u : Vars (Copy n)} :
    Std P.k n → Comp P W r → Comp P W e → Comp P W u →
    ∀ j : Fin 3, CPU.Low.CompW P W (Indicial.code r e u j)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp
