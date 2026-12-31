module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchDefs

/-!
# Complexifying matrices

Some lemmas on `Packet.cx` and the CLM `cxL`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix.Norms.Elementwise

variable {ι κ j : Type} (x y : Matrix ι κ ℝ)

def cxLin : Matrix ι κ ℝ →ₗ[ℝ] Matrix ι κ ℂ :=
  Complex.ofRealCLM.toLinearMap.mapMatrix.copy cx rfl

def cxL [Fintype ι] [Fintype κ] : Matrix ι κ ℝ →L[ℝ] Matrix ι κ ℂ :=
  cxLin.toContinuousLinearMap

theorem cxL_apply [Fintype ι] [Fintype κ] : cxL x = cx x := rfl

theorem cx_add : cx (x + y) = cx x + cx y := cxLin.map_add ..

theorem cx_sub : cx (x - y) = cx x - cx y := cxLin.map_sub ..

theorem cx_neg : cx (-x) = -cx x := cxLin.map_neg ..

theorem cx_smul (t : ℝ) : cx (t • x) = (t : ℂ) • cx x := by
  ext; simp [cx]

theorem cx_sum (s : Finset j) (f : j → Matrix ι κ ℝ) :
    cx (∑ i ∈ s, f i) = ∑ i ∈ s, cx (f i) := map_sum cxLin f s

theorem cx_one [DecidableEq ι] : cx (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one

theorem cx_mul [Fintype κ] (b : Matrix κ j ℝ) : cx (x * b) = cx x * cx b :=
  Matrix.map_mul (f := Complex.ofRealHom) (L := x) (M := b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
