module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDefs

/-!
# Solder and metric completions

For the background and principal symbols built on it we use two smooth
completions. They agree through second order at the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Ultra Matrix
open scoped Matrix.Norms.Elementwise

section
variable [StagePt]

/-- Two smooth completions of `bothSolder pump`. True = physical side. -/
def splitSolder (b : Bool) : ESU → Mat 4 4 :=
  if b then fun p => (pump p).solder else otherSolder pump

def splitMetric (b : Bool) (p : ESU) : Mat 4 4 :=
  (splitSolder b p)ᵀ * ESU.eta * splitSolder b p

def bothMetric (p : ESU) : Mat 4 4 :=
  (bothSolder pump p)ᵀ * ESU.eta * bothSolder pump p

theorem splitSolder_eq {b : Bool} {p : ESU} (h : onSide b p) :
    splitSolder b p = bothSolder pump p := by
  unfold bothSolder
  cases b
  · exact (ite_eq_right (not_le_of_gt h)).symm
  · exact (ite_eq_left h).symm

theorem splitMetric_eq {b : Bool} {p : ESU} (h : onSide b p) :
    splitMetric b p = bothMetric p := by
  rw [splitMetric, bothMetric, splitSolder_eq h]

end

/-- How reflections act on the two sides. -/
def viaSide : Reflection → Bool → Bool
  | .wall => Bool.not
  | .inversion => id

class StageCost [Request] [Design] [Scene] [Stage] : Prop where
  solder (b : Bool) : Coeff .base kitSize (fun p => splitSolder b p - 1)
  metric (b : Bool) : Coeff .base kitSize (fun p => splitMetric b p - ESU.eta)
  solder_match : Ev (∀ w : List (Fin 4), w.length ≤ 2 → ∀ p : ESU, ESU.z p = 0 →
    Ederivs w (splitSolder true) p = Ederivs w (splitSolder false) p)
  metric_match : Ev (∀ w : List (Fin 4), w.length ≤ 2 → ∀ p : ESU, ESU.z p = 0 →
    Ederivs w (splitMetric true) p = Ederivs w (splitMetric false) p)
  solder_map : Ev (∀ (r : Reflection) (b : Bool) (p : ESU),
    let R := Reflection.rot4 p.2
    splitSolder (viaSide r b) (r.map p) = R * splitSolder b p * Rᵀ)
  metric_map : Ev (∀ (r : Reflection) (b : Bool) (p : ESU),
    let R := Reflection.rot4 p.2
    splitMetric (viaSide r b) (r.map p) = R * splitMetric b p * Rᵀ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
