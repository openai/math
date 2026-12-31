module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Chart change and installation

* Classical phase space (`Zond`): position spinor and dual spinor;
  call its elements twistors. A ray corresponds to a horizontal twistor
  modulo common phase.
* `twWall`: canonical change from the central to the wall diamond.
* `twMove q`: into the wall diamond from a centered chart at time q.
* `twX`, `twY`: off-torus components of the pair rotation moment, in
  the two commuting factors. Their squared norms are X,Y of ADS qquartic.
* `inst`: installation from the chart (q,u) into the wall oscillator.
  The chart change uses `kJump` (metaplectic action by coherent states).

Spinor columns are represented by elements of `Sp`; `asSpin` combines
the columns as real and imaginary parts. A twistor is a pair of such
spinors, (z,ζ). The duality uses z·ζ, real pairing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc KSpin
open scoped ComplexConjugate

variable [Zoom]

/-- Ray condition: zero phase momentum. The zero twistor is included. -/
def twHorizontal (Z : Zond) : Prop :=
  (star (asSpin Z.1) ⬝ᵥ asSpin Z.2).im = 0

/-- Compact generator. -/
def twEnergy (Z : Zond) : K := erg Z.1 + erg Z.2

/-- Common phase. -/
def twPhase (θ : K) (Z : Zond) : Zond := (phase θ Z.1, phase θ Z.2)

/-- Reflection of one spinor column (wall reflection in the wall diamond). -/
def twFlip (Z : Zond) : Zond := (KSpin.flip Z.1, KSpin.flip Z.2)

/-- Time shift. -/
def twRot (q : K) (Z : Zond) : Zond :=
  (K.cos (q/2) • Z.1 - K.sin (q/2) • Z.2, K.sin (q/2) • Z.1 + K.cos (q/2) • Z.2)

/-- Spatial rotation in centered coordinates. -/
def twSpin (r : KS3) (Z : Zond) : Zond := (spin r Z.1, spin r Z.2)

/-- The third Pauli matrix of our frame (the purely imaginary one). -/
def spK : Sp → Sp := spSigma (Pi.single 2 1)

/-- Center to wall. -/
def twWall (Z : Zond) : Zond :=
  (K.sqrt 2)⁻¹ • (Z.1 + spK Z.2, Z.2 - spK Z.1)

/-- Wall to center. -/
def twCenter (Z : Zond) : Zond :=
  (K.sqrt 2)⁻¹ • (Z.1 - spK Z.2, Z.2 + spK Z.1)

/-- Center at q to wall. -/
def twMove (q : K) : Zond → Zond := twWall ∘ twRot q

/-- Energy-rescaled twistor, cell coordinates (z,ζ) mapped into the wall diamond. -/
def twLoc (q u : K) (Z : Zond) : Zond :=
  twMove q (Z.1, u • Z.2)

/-- The broad plane. -/
def twBroad (q : K) (z : Sp) : Zond := twMove q (z,0)

/-- Actual canonical installation. -/
def twChart (q u : K) (Z : Zond) : Zond :=
  (K.sqrt u)⁻¹ • twLoc q u Z

/-- Off-torus moment of a pair: the sesquilinear one. -/
def twX (Z W : Zond) : KC :=
  (star (asSpin Z.1) ⬝ᵥ asSpin W.2 - star (asSpin Z.2) ⬝ᵥ asSpin W.1) / 2

/-- Off-torus moment of a pair: the bilinear one. -/
def twY (Z W : Zond) : KC :=
  (asSpin Z.1 ⬝ᵥ asSpin W.2 - asSpin Z.2 ⬝ᵥ asSpin W.1) / 2

/-! ## Oscillator -/

/-- Unit Gaussian. -/
def ground : WallOsc :=
  fun z => ((K.pi⁻¹ * K.exp (-(z ⬝ᵥ z)/2) : K) : KC)

/-- Coherent state obtained by Weyl translation. -/
def coherent (Z : Zond) : WallOsc :=
  fun z => KC.phase (Z.2 ⬝ᵥ (z - (1/2 : K) • Z.1)) * ground (z - Z.1)

/-- Coherent-state quantization of an orthogonal symplectic map.
We use the phase fixing the Gaussian. -/
def kJump (M : Zond → Zond) (a : WallOsc) : WallOsc :=
  fun z => ((2*K.pi)^4)⁻¹ •
    ∫ᶻ Z, coherent (M Z) z * kip2 (coherent Z) a

/-- Sending (z,ζ) to (z/√u,√uζ). -/
def wsqueeze (u : K) (a : WallOsc) : WallOsc :=
  fun z => u • a (K.sqrt u • z)

/-- Time translation operator exp(i q H). -/
def wtime (q : K) (a : WallOsc) : WallOsc :=
  KC.phase q • kJump (twRot q) a

/-- Reflection of one column. -/
def wflip (a : WallOsc) : WallOsc := a ∘ KSpin.flip

/-- Active spatial rotation. -/
def wspin (r : KS3) : WallOsc → WallOsc :=
  kJump (twWall ∘ twSpin r ∘ twCenter)

/-- Spatial inversion on positive gravity states. -/
def winvert : WallOsc → WallOsc := kJump (twRot K.pi)

/-- Compact energy H. -/
def wEnergy (a : WallOsc) : WallOsc :=
  fun z =>
    erg z • a z - (1/4 : K) •
      ∑ i : Fin 4, difZ (fun w => difZ a w (Pi.single i 1)) z (Pi.single i 1)

/-- Angular momentum along w: i times the generator of active rotation.
Compute in the centered chart, as for `rang`. -/
def wAng (w : Fin 3 → K) (a : WallOsc) : WallOsc :=
  kJump twWall fun z => -KC.I * difZ (kJump twCenter a) z (spinGen w z)

/-- The unitary installation before reflection. -/
def winst (q u : K) (a : WallOsc) : WallOsc :=
  kJump twWall (wtime q (wsqueeze u a))

/-- Installation of the two helicity components.
ADS uses normalized reflected installation 1/√2 on a doubled space.
Here normalization is on a single chiral component. -/
def inst (q u : K) (x : Rad) : WallOsc :=
  winst q u (fun z => x z 0) + wflip (winst q u (fun z => x z 1))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
