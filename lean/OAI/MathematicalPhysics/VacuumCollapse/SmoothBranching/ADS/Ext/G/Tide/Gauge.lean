module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Traffic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Mechanics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSS

/-!
# Gauge estimate for stationary inputs

The domain of the gauge operator consists of (O(r^2)) stationary
profiles. The estimate applies when the leading term is a pure flat-space
gauge (realized by the particular cubic below). We control a profile,
after applying a Lie correction, by interior and boundary residuals.

Some additional care at the torque obstructions is needed to avoid
losing the reciprocal spin. Here we give a local pairing condition on
the interior residual. It suffices to impose the conditions in every
axial frame; our gauge operator will be axial equivariant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Screen AxK
open Screen.SS hiding D
open scoped Matrix

section
variable [Zoom]

abbrev domain (w : ℝ) : Ten → Prop :=
  Tip.Pipe w w 1 2

def polarize (q : Ten) (i j : Fin 3) : T4 :=
  let u : X4 := Pi.single i.succ 1
  let v : X4 := Pi.single j.succ 1
  (2:K)⁻¹ • (q (u + v) - q u - q v)

def stencil (v : Ten) (i j : Fin 3) : T4 :=
  polarize (Ear.top 1 2 v) i j

def cubicCoeff (B : Fin 3 → Fin 3 → T4) (a b d : Fin 3) : X4 :=
  ktx 0 (fun j =>
    (B a d b.succ j.succ + B b d a.succ j.succ - B j d a.succ b.succ) / 6)

def cubic (v : Ten) : Vec :=
  fun x => ∑ a, ∑ b, ∑ d,
    (ksp x a * ksp x b * ksp x d) • cubicCoeff (stencil v) a b d

/-- Interior residual has a gain in the torque pairing. Require the
same even for arbitrary modifications of the residual beyond the
transition, with radial weight. -/
def TorqueGain (P : Pilot) (p s : ℝ) (f : Ten) : Prop :=
  ∀ x, 7 ≤ srad x → ∀ F : Ten,
    (srad x ≤ 8 → F x = f x) → Price p (srad x ^ 3 • F x) →
    ∀ z : X4, z 0 = 0 → Price 0 z →
      Price (p+s) (srad x ^ 3 * charge P F (L P (Y z)) x)

/-- Hypotheses for the gauge estimate: pure-gauge leading term
and residual bounds. -/
structure Calm (P : Pilot) (p s : ℝ) (v : Ten) : Prop where
  top : Set.EqOn (Ear.top 1 2 v) (LFlat (cubic v)) punctured
  bulk : ∀ x ∈ extAF P.width, Price p (A P v x)
  torque : TorqueGain P p s (A P v)
  screen : ∃ b : Knob, KnobOK P.width b ∧ b.2 = 0 ∧
    BoundS 2 p (Kin.clin P v b 0) ∧ BoundK 1 p (Kin.reply P v b 0)

/-- The stationary gauge operator with its regularity and estimates. -/
structure Wind (P : Pilot) (U : Ten → Vec) : Prop where
  space : Space P.width (domain P.width)
  rotate {v} : domain P.width v → ∀ z, domain P.width (turnTen z v)
  friendly : Friendly P.width (domain P.width) U
  cont : ∀ x ∈ extAF P.width, ∀ p, ∃ q, ∀ v, domain P.width v →
      BoundAF P.width 0 (-2) q v → Price p (U v x)
  equiv {v} : domain P.width v → ∀ z,
      Set.EqOn (U (turnTen z v)) (turnVec z (U v)) (extAF P.width)
  ok {v} : domain P.width v → VecOK P.width (U v)
  face {v} : domain P.width v → ∀ x, srad x = 3 → U v x = 0
  growth {v q l} : domain P.width v → BoundAF P.width 0 (-2) q v →
      (∀ z i j, Price l (stencil (turnTen z v) i j)) →
      ∀ x ∈ extAF P.width, ∀ a, ExactPrice (-a) (srad x) →
        Price (min l (q - 100*P.width + a) - 3*a) (U v x)
  estimate {v p s} : domain P.width v → ExactPrice s P.spin →
      (∀ z, Calm P p s (turnTen z v)) →
      BoundAF P.width 2 (-2) p (v + L P (U v))

end

class WindTheory : Prop where
  exists_wind [Zoom] {P : Pilot} : P.Good → ∃ U, Wind P U

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide
