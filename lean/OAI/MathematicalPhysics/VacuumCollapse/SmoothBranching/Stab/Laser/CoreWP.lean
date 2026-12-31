module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Giant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroLinearUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearWaveDefs

/-!
# Level-one propagation through shocks and giant potentials: interface

We state the conclusions as forward uniform well-posedness for
the true wave equation in the Fourier representation of the torus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

open scoped Extensions.Matrix

open Set WJ Micro Ultra
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {I : Type}

namespace Core

def slab (T : ℝ) : Set (V 4) := slab4 (Icc 0 T)

/-- The corresponding torus medium, after complexifying. -/
def medium (P : V 4 → LC I ℝ) (t : ℝ) : WC 3 I :=
  fun x => (P (tx t x)).toComplex

variable [Fintype I]

def Priced (b : Budget) (T : ℝ) (P : Hy (V 4 → LC I ℝ)) : Prop :=
  UWPOn b (fun _ => wg (waveWt 1)) (Icc 0 T) (instant fun t => (medium P t).trueGen)

structure Regular (n : ℕ) (T : ℝ) (P : V 4 → LC I ℝ) : Prop where
  cd : ∀ x ∈ slab T, ContDiffAt ℝ n P x
  per : ∀ t ∈ Icc 0 T, TPer (fun y => P (tx t y))
  good : ∀ x ∈ slab T, GoodA (P x).a

def Poly (s : Scale) (T : ℝ) (P : Hy (V 4 → LC I ℝ)) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ slab T) → ‖j1 P x‖ ≲[s.poly] 1

def Covered (s : Scale) (T : ℝ) (P₀ : V 4 → LC I ℝ) (P : Hy (V 4 → LC I ℝ)) : Prop :=
  ∀ p ∈ slab T, ‖sp p‖ ≤ 1/2 →
    Giant.Criterion s p (slab T) (P₀ p).a P

end Core

open Core in
class ShockAPI : Prop where
  mild : ∀ {I : Type} [Fintype I] {s : Scale} {T : ℝ} {P₀ : V 4 → LC I ℝ}
    {P : Hy (V 4 → LC I ℝ)},
    0 < T → Regular 1 T P₀ → Ev (Regular 100000 T P) →
    ShockBC s (slab T) P₀ P →
    Priced .base T P

  giant : ∀ {I : Type} [Fintype I] {s : Scale} {T : ℝ} {P₀ : V 4 → LC I ℝ}
    {P : Hy (V 4 → LC I ℝ)},
    0 < T → Regular 1 T P₀ → Ev (Regular 100000 T P) →
    Poly s T P →
    ShockB s (slab T) P₀ P →
    Covered s T P₀ P →
    Priced s.poly T P

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser
