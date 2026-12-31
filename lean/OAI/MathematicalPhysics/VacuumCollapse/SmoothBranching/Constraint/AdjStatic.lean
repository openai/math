module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ConstraintAdj

/-!
# Adjoint equations for time-symmetric conformally flat data

If the conformal factor `w` is harmonic, the scalar adjoint (rescaled to
`p`) satisfies the static equation below and the vector adjoint turns
into a conformal Killing field of flat space preserving the data.

Also: an exclusion criterion for adjoint kernels on pullbacks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Static

open Adj

def data (w : V 3 → ℝ) : Pair := fun x => ((w x)^4 • 1, 0)
def p (w : V 3 → ℝ) (y : Source) (x : V 3) := w x ^ 7 * sc y x
def shift (w : V 3 → ℝ) (y : Source) (x : V 3) := (w x ^ 10)⁻¹ • (y x).2
def factor (X : V 3 → V 3) (x : V 3) := (∑ i, pd i X x i) / 3

class API : Prop where
  equations {U : Set (V 3)} {x : V 3} {w : V 3 → ℝ} {y : Source}
    (ho : IsOpen U) (hx : x ∈ U) (hw : 0 < w x) (hd : ContDiffAt ℝ 2 w x)
    (hl : (∑ i, pd i (pd i w) x) = 0) (h : AdjKernel 0 (data w) y U) :
    let P := p w y
    let X := shift w y
    let c := factor X x
    ContDiffAt ℝ 2 P x ∧ ContDiffAt ℝ 2 X x ∧
    (∑ i, pd i (pd i P) x) = 0 ∧
    (∀ i j, w x * pd i (pd j P) x + P x * pd i (pd j w) x -
      3 * (pd i w x * pd j P x + pd j w x * pd i P x) +
      (if i = j then 2 * ∑ k, pd k w x * pd k P x else 0) = 0) ∧
    (∀ i j, pd i X x j + pd j X x i = if i = j then 2 * c else 0) ∧
    fderiv ℝ w x (X x) + c * w x / 2 = 0

end Static
end

namespace Adj

open Set
open scoped Matrix.Norms.Elementwise

class PullAPI : Prop where
  witness_pullback {Λ : ℝ} {U V' : Set (V 3)} {φ ψ : V 3 → V 3} {w : Pair}
    (hu : IsOpen U) (hv : IsOpen V')
    (hf : MapsTo φ U V') (hg : MapsTo ψ V' U)
    (hi : LeftInvOn ψ φ U) (hj : LeftInvOn φ ψ V')
    (hf₄ : ContDiffOn ℝ 4 φ U) (hg₄ : ContDiffOn ℝ 4 ψ V')
    (hw : ∀ x ∈ V', (w x).1.PosDef ∧ (w x).2.IsSymm)
    (hw₃ : ContDiffOn ℝ 3 w V')
    (h : ∀ y, AdjKernel Λ w y V' → EqOn y 0 V') :
    ∀ y, AdjKernel Λ
      (fun x => (Coord.pullback φ (fst w) x, Coord.pullback φ (snd w) x)) y U → EqOn y 0 U

end Adj

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
