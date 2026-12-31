module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Picture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.Worthy

/-!
# Sweeping a Jacobi field by an angular tilt

ADS qscreen. We change the axis by the small parameter `W` in two
transverse directions. In inner units the perturbation costs `W/R²`.
What it does to the equation can instead be calculated on the scale
of its angular velocity `w`, which can be much smaller than `W`.
Here both `W` and `w` are taken in the inner time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ext Wave Wave.Lab

variable [Request] [Design] [Block] [Loom]

def sweep (d : Fin 2 → LabTen) (W : K → KV 2) : LabTen := fun θ x =>
  (ftn / rhoDisk x)^2 • ∑ i, W (x 0 / ftn) i • d i θ x

def Baton.rate (b : Baton) (W : K → KV 2) (t : K) : KV 2 :=
  difZ W t 1 + (ftn * b.omega) • ![-W t 1, W t 0]

structure Throttle (b : Baton) (v G : ℝ) (W w : K → KV 2) : Prop where
  lifts : Lifts W
  wide (t) : Hol W (disc 0 t)
  cost (t) : Price (v - life - 2 * lumen) (W t)
  drive (t) : Price v (w t)
  drift (t u) (h : Price 0 (u - t)) : Price (v + G) (b.rate W u - w t)

structure Vane (q : Pilot) (R : Range) (j : ℝ) (b : Baton) (a : Act)
    (d : Fin 2 → LabTen) : Prop where
  full (i) : R.Full j 0 (d i)
  near (i θ x) (hx : x ∈ shell gate 1) (h : rhoDisk x ≤ 7 * ftn) : d i θ x = 0
  symm (i θ x) (hx : x ∈ shell gate 1) : (d i θ x).IsSymm
  invt (i) : InvtT (d i) (shell gate 1)
  load {v G W w D} :
    0 ≤ G → G ≤ lumen / 4 → Throttle b v G W w → Budget R.k D →
    ∀ x ∈ innerBand D,
      let g := Kin.inner ftn b.Q a.sound.1
      let h := Kin.inner ftn b.Q (sweep d W)
      Price (v + G - margin D)
        (EE.Spot.linDensity (-3 * ftn^2) (EE.Spot.vol g) g h x - Tip.tilt q (w (x 0)) x)

class SweepTheory : Prop where
  vane {q : Pilot} {R j g₀ b a} :
    q.Worthy → Picture q R j g₀ b a → Price (lumen / 4) (lapse g₀ - 1) → Price 0 b.omega →
      ∃ d, Vane q R j b a d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
