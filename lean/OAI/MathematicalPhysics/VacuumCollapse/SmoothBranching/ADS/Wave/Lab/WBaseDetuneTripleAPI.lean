module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFreeArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKTriple

/-!
# Secular data of a detuning arc

Interface for extracting cubic data (ADS qres) from `FreeArc`. The metric
coefficients are Taylor coefficients, thus include the factorial. First
and second may be taken directly from lab fields (after background
subtraction, which corrects for the coordinate tilt at second order).
Both are normalizable, with the first-order angular corner given by the
specified oscillator.

Third order must account for the frame and phase drift of the first-order
perturbation, and need not be periodic. Its wall drive is the cubic drive
of the lab family. The full-cycle increment of the angular corner at this
order is given by a speed derivative on the prescribed first-order corner.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ward

variable [Request] [Design] [Block] [Loom]

def turnWall (σ : Speed) (Λ : WallTen) : WallTen :=
  (-σ.d0) • wTime Λ + wAxle σ.Ω Λ + dPhase σ.ν Λ

structure LeadingField (p : ℝ) (h : LabTen) : Prop extends PerT h kTube where
  regular : RegularZ p (Function.uncurry h) (Set.univ ×ˢ kTube)
  deck : DeckT h kTube
  price (θ y) (hy : y ∈ kTube) : Price (-(3*p)) (h θ y)
  normal (θ) : KNormal (h θ)
  inv (θ) : InvK (h θ)
  radial (θ y) (hy : y ∈ kTube) (hz : kZ y ≤ mon (2*p)) :
    FG.RadialVar (h θ) y

structure FreeTriple [OptNorm] (p : ℝ) (σ : Speed) (x : Phase → Pack.WallOsc)
    (h j u : LabTen) (Λ : WallTen) : Prop where
  first : LeadingField p h
  second : LeadingField p j
  odd (θ) : OddK (h θ)
  even (θ) : EvenK (j θ)
  corner (θ) : cornerK (h θ) = Grav.kWallReal (x θ)

  vacuum (θ) : Vac3 (h θ) (j θ) (u θ)
  smooth (θ) : SmoothZ (u θ) kTube
  symm (θ y) (hy : y ∈ kTube) : (u θ y).IsSymm
  radial (θ y) (hy : y ∈ kTube) (hz : kZ y ≤ mon (2*p)) :
    FG.RadialVar (u θ) y

  signal : SignalW Λ
  wall (θ t) (v : KS2) : FG.wall (u θ) t v.1 = Λ θ (t, v)
  increment (θ t v) :
    cornerK (u θ) (t + 2 * K.pi, v) - cornerK (u θ) (t, v) =
      (4 * K.real qOpt) • turnWall σ (fun φ => Grav.kWallReal (x φ)) θ (t, v)

class FreeArcTheory [OptNorm] : Prop where
  drive_two {p σ x g} : FreeArc p σ x g → driveCoef 2 σ g = 0
  triple {p σ x g} : FreeArc p σ x g →
    ∃ u, FreeTriple p σ x (first g) (second σ g) u (driveCoef 3 σ g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab
