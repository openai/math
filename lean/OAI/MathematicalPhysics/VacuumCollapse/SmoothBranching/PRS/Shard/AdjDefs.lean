module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet

/-!
# Formal adjoint of the coordinate wave system

This file only fixes notation. `Shard.Adj` verifies smoothness and integration by parts
with the coordinate volume. Pairings are *bilinear* also over the complex numbers.
Used for the retarded transfer kernel in PRS III.D.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open WJ
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I K : Type} [Fintype I] [RCLike K]

/-- The negative of box-plus-lower-order-terms; same sign convention as `WJ`. -/
def act (p : V 4 → LC I K) (u : V 4 → I → K) (x : V 4) : I → K :=
  (p x).resid (j2 u x)

open Classical in
/-- Coefficients for the formal adjoint. -/
def adjCoeffs (w : Jet2 (LC I K)) : LC I K :=
  let p := w.1.1
  let d := w.1.2
  let h := w.2
  (p.a,
    fun i => (∑ j, ((d j).a i j + (d j).a j i) • (1 : Matrix I I K)) - (p.b i)ᵀ,
    ((∑ i, ∑ j, ((h j i).a i j) • (1 : Matrix I I K)) -
      (∑ i, ((d i).b i)ᵀ)) + p.cᵀ)

/-- Formal adjoint with the same principal coefficients. -/
def adj (p : V 4 → LC I K) (x : V 4) : LC I K :=
  adjCoeffs (j2 p x)

theorem adj_a (p : V 4 → LC I K) (x : V 4) :
    (adj p x).a = (p x).a := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard
