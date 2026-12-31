module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKTriple
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal

/-!
# Linear boundary response normalization in the zoom calculus

We give the tester formula against positive-frequency modes for an
oscillator datum `z` whose real wall trace corresponds to the increment
over a period, for a periodically driven solution. Only the angular
trace-free corner of the increment is used to compare to the wall trace.
We do not assume periodicity of the solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open Pack

variable [Zoom]

/-- A regular linearized solution on the disk with wall value `Λ`. -/
structure KDriven (u : FG.Disk K K) (Λ : KCyl → Collar.M3 K) : Prop where
  smooth : SmoothZ u kTube
  symm (x) (hx : x ∈ kTube) : (u x).IsSymm
  radial : ∃ ε : K, 0 < ε ∧ ∀ x ∈ kTube, kZ x ≤ ε → FG.RadialVar u x
  vacuum (x) (hx : x ∈ kTube) : WAction.dN kZ kBg u x = 0
  wall (x : KCyl) : FG.wall u x.1 x.2.1 = Λ x

class KDriveTheory [SecNorm] : Prop where
  formula [Zoom] {Λ} {z} (u) :
    SmoothZ Λ Set.univ →
    (∀ x, IsATF x.2.1 (Λ x)) →
    (∀ t v j, IntK j → Λ (t + 2*K.pi*j,v) = Λ (t,v)) →
    KDriven u Λ → Pos z →
    (∀ t v, cornerK u (t + 2*K.pi,v) - cornerK u (t,v) = Grav.kWallReal z (t,v)) →
    ∀ y, Pos y → kip2 y z =
      2 * KC.I * (K.real qDrive : KC) * wwip (Grav.kWall y) (fun a => (Λ a).map KC.ofK)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
