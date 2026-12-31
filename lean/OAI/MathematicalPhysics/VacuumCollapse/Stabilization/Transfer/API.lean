module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastStation
public import OAI.MathematicalPhysics.VacuumCollapse.IVSquareAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SplitArmed
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Transfer

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Transfer of matrix disk

Prescribe the action matrix changing from one reduction to another,
on the same family, and retaining width at the center.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching
open Set Filter SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.East
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {d : ℕ}

local notation "End" d:arg => V d →L[ℝ] V d
local notation "U" => Ground (Ten ℝ)

def Lip (s : (End d) → Setup) (u : (End d) → U) : Prop :=
  ∃ S ∈ 𝓝 1, ∃ C > 0, ∀ M ∈ S, ∀ N ∈ S,
    (s M).Keys (s N) ∧
    Setup.iso 600000 ((s M).wires - (s N).wires) (C * dist M N) ∧
    Iso 600000 univ (u M - u N) (C * dist M N)

def Target (θ : Turf) (γ : ℕ) (P : ℝ)
    (s : (End d) → Setup) (u : (End d) → U) (β : ℝ) (R : Reader d)
    (x M : End d) : Prop :=
  East.Frame θ γ P 600000 (s x) (u x) β R ∧
  (ret γ P β (s x) (u x)).action R = M

class API : Prop where
  change {d : ℕ} {θ : Turf} {γ : ℕ} {P β : ℝ} {R : Reader d}
      {s t : (End d) → Setup} {u : (End d) → U} {k : ℕ}
      (hs : Lip s u) (ht : Lip t u) (neg : β < 0)
      (disk : ∀ᶠ M in 𝓝 1,
        Target θ γ P s u β R M M ∧
        East.Stable θ γ P 600000 (t M) (u M) ∧
        ((s M).expand 0).C (u M) = 0 ∧
        ((t M).expand 0).C (u M) = 0 ∧
        ∀ z, sp z ∈ East.core → weft .e (u M) z = 0)
      (h : Armed k ((East.cell (s 1) (u 1)).square γ P β R)) :
    ∃ β' < 0, ∃ R', ∃ m : (End d) → (End d),
      m 1 = 1 ∧
      (∃ K, ∃ S ∈ 𝓝 1, LipschitzOnWith K m S) ∧
      Armed k ((East.cell (t 1) (u 1)).square γ P β' R') ∧
      ∀ᶠ M in 𝓝 1, Target θ γ P t u β' R' (m M) M

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Transfer
