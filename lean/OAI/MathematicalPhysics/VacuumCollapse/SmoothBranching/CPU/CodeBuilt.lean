module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CodeTune
public import Mathlib.Basic.Complex.Basic

/-!
# Layout and wire program

Fixed hardware before any chamber settings. Each wire has a requested
scalar coefficient; the shift and dilation may depend on year. The year argument is
that of the *receiving* island (matters at transfer). Temporal argument substitution
`u ↦ (1+d)u + ξ` with `d=dil`, `ξ=shift`. Co, Vb, Ve, Vi.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section
noncomputable section

open Code Ultra

class Built where
  layout : Hy Layout
  shift : Hy (ℕ → Wire → ℝ)
  dil : Hy (ℕ → Wire → ℝ)
  coeff : Hy (Wire → ℂ)

export Built (layout shift dil coeff)

def circuit [Built] : Hy Circuit := layout.toCircuit

class BuiltOK [Built] : Prop where
  std_layout : Std Param.YY layout
  std_shift : Std Param.YY shift
  std_dil : Std Param.YY dil
  std_coeff : Std Param.YY coeff
  valid : Ev layout.Valid
  wires : Ev layout.wires.Nonempty
  ampLen : Ev (layout.ampLen = Param.ampLen)
  nLogic : Ev (layout.nLogic = Param.nLogic)
  nF : Ev (layout.nF = Param.nF)
  nE : Ev (layout.nE = Param.nE)
  no_both : Ev (∀ y w, shift y w = 0 ∨ dil y w = 0)
  no_bridge : Ev (∀ w ∈ layout.wires, w.src.kind = .transfer → w.dst.gate.kind ≠ .write)
  write : Ev (∀ w ∈ layout.wires, w.dst.gate.kind = .write →
    coeff w = 1 ∧ ∀ y, shift y w = 0 ∧ dil y w = 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
