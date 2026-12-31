module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerPof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Gauge wave conversion

After divergence of the gauge stress (no actuator), a local output
multiplier `matrixQ` converts the equation exactly to the chamber
constraint wave in acceleration normalization. Input conversion is
`lensCov`. This interface includes costs at a station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Ultra Boiler WJ
open Render (VField divert)
open scoped Matrix Matrix.Norms.Elementwise ContDiff

sb_fix_matrix

def matrixQ (b : Bool) (g : Fabric) (y : V 4) : Mat 4 4 :=
  let X := lensX (putAt b) y
  (EAlg.Reduced.normC (outU b g y))⁻¹ * (|X.det| • X⁻¹)

class Valve : Prop where
  Q_det {b : Bool} {g : Fabric} {y : V 4} :
    Sliced (gout b g y) → (matrixQ b g y).det ≠ 0
  Q_cd {k : ℕ∞ω} {b : Bool} {g : Fabric} {y : V 4} :
    k ≤ ∞ → Sliced (gout b g y) → ContDiffAt ℝ k g (putAt b y) →
      ContDiffAt ℝ k (matrixQ b g) y
  Q_shift (b : Bool) {p : ℕ} {g : Fabric} :
    Echo p g → ∀ y, matrixQ b g (y + tx (shift p) 0) = matrixQ b g y
  Q_all {D : Desk} {B : Budget} {G : Hy Fabric} :
    D.RawOK → Budget.level 1 ≤ B →
    (∀ x : Hy (V 4), ‖G x - D.raw x‖ ≺[Budget.level 1] 1) →
    (∀ j : ℕ, G ≲g[B, cdGauge j] 1) →
    ∀ (b : Bool) {y : Hy (V 4)}, Ev (rad (sp y) ≤ 0.139) →
      AllJetAt B 1 (matrixQ b G) y ∧ AllJetAt B 1 (fun z => (matrixQ b G z)⁻¹) y
  map {g : Fabric} {d c : VField} :
    Good g → outSlice g → IsCd 2 g → IsCd 1 d → IsCd 2 c →
    ∀ (b : Bool) {y : V 4}, rad (sp y) ≤ 0.138 →
      matrixQ b g y *ᵥ divert g (cut d g c) (putAt b y) =
        (Cof b g d y).resid (j2 (lensCov (putAt b) c) y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick
