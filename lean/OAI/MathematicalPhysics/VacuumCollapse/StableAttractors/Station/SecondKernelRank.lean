module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelTrace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Detector.SecondDetector
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobby

/-!
# Darkness and the PBH conditions

The two finite-dimensional rank tests for the kernel ([V] I, J).
Take all ordinary ray directions in the lobby, with all angular
detector tests (mixed Hessian entries on orthonormal tangent pairs,
so testing the angular trace-free Hessian). The dark spaces are:

* the joint kernel of those measurements on the unstable space,
  using the response C;
* the annihilator of unstable excitation by those tests, using B.

`PBH` asks that both dark spaces be trivial. For stability of these
tests under period shift see `System`; for stability under replacing
the period by a multiple see `Tile`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

@[expose] public section
noncomputable section

open Kernel
variable {c : Source.Config} (s : Station c)

/-- Forward dark space: no incoming reading detectable by angular Hessians. -/
def inDark (R : ℝ) : Submodule ℝ s.U :=
  ⨅ (x : X 4) (d : Detector) (_ : d.Good) (_ : s.Ordinary R (x, d.d)),
    (d.test (fun u => s.C (x, u))).ker

/-- Adjoint dark space: no echo coefficient detectable by angular Hessians. -/
def outDark (R : ℝ) : Submodule ℝ (s.U →L[ℝ] ℝ) :=
  ⨅ (x : X 4) (d : Detector) (_ : d.Good) (_ : s.Ordinary R (x, d.d)),
    LinearMap.ker ({
      toFun := fun f => f (d.test (fun u => s.B (x, u)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } : (s.U →L[ℝ] ℝ) →ₗ[ℝ] ℝ)

def PBH (R : ℝ) : Prop := s.inDark R = ⊥ ∧ s.outDark R = ⊥

variable {s} {R : ℝ}

theorem mem_inDark {b : s.U} : b ∈ s.inDark R ↔
    ∀ (x : X 4) (d : Detector), d.Good → s.Ordinary R (x, d.d) →
      d.test (fun u => s.C (x, u)) b = 0 := by
  simp only [inDark, Submodule.mem_iInf]
  rfl

theorem mem_outDark {v : s.U →L[ℝ] ℝ} : v ∈ s.outDark R ↔
    ∀ (x : X 4) (d : Detector), d.Good → s.Ordinary R (x, d.d) →
      v (d.test (fun u => s.B (x, u))) = 0 := by
  simp only [outDark, Submodule.mem_iInf]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
