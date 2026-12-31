module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
public import Mathlib.Analysis.Complex.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour.CalcComplexChord
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Complex tensor pullback

Pull the real and imaginary fields separately.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open Packet.Pour

variable (A : Mat 4)

private def pullReal : Ten ℝ →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousLinearMap (pullSym A)

/-- Action at a point. -/
def pullSymℂ : Ten ℂ →L[ℝ] Ten ℂ :=
  (chord (pullReal A)).restrictScalars ℝ

theorem pullSymℂ_re (v : Ten ℂ) (i : IdS) :
    (pullSymℂ A v i).re = pullSym A (fun j => (v j).re) i :=
  congrFun (re_chord (L := pullReal A) (v := v)) i

theorem pullSymℂ_im (v : Ten ℂ) (i : IdS) :
    (pullSymℂ A v i).im = pullSym A (fun j => (v j).im) i :=
  congrFun (im_chord (L := pullReal A) (v := v)) i

theorem pullSymℂ_smul (v : Ten ℂ) (c : ℂ) :
    pullSymℂ A (c • v) = c • pullSymℂ A v :=
  map_smul (chord (pullReal A)) c v

@[expose] def pullTenℂ (φ : VecF) (g : X 4 → Ten ℂ) (x : X 4) : Ten ℂ :=
  fun i => ⟨pullTen φ (fun y j => (g y j).re) x i, pullTen φ (fun y j => (g y j).im) x i⟩

theorem pullTenℂ_eq (φ : VecF) (g : X 4 → Ten ℂ) (x : X 4) :
    pullTenℂ φ g x = pullSymℂ (jac φ x) (g (φ x)) := by
  unfold pullTenℂ
  rw [pullTen_eq, pullTen_eq]
  funext i
  exact Complex.ext (pullSymℂ_re ..).symm (pullSymℂ_im ..).symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
