module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFlash
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendPose
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEvent
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotMixed

/-!
# Mixed printing interaction

Solve the print cell alone (not the leg cells). We compute a collection
of mixed coefficients in four inputs: bias and fast flashes on each
beam of a spot. They will give the proper incident waves on the patch,
a bound field and an acceleration remainder.

The slot convention is `(beam, fast)`. Use a signed charge per slot:
the fast charge is positive on B, and of sign `sign` on A. The bias
charge is opposite.

Prices removed. Beam amplitudes are taken in K⁻¹ units, i.e., the
physical inputs to the mix are K⁻¹ times the flashes. Also the coefficient
itself is computed on a small disk which is then scaled back out.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

abbrev BrushSlot := Bool × Bool

def brushPos (sign : Bool) (i : BrushSlot) : Bool :=
  i.2 == (sign || i.1)

def signedPulse (pos : Bool) (u : Profile) : HTrace :=
  if pos then pulse 1 u else (pulse 1 u).flip

def brushCell (s : Spot) (n : ℤ) : Cell :=
  Cell.print s.loom.sender n

def brushBump : ContDiffBump (0 : X 4) := ⟨1/2, 1, by norm_num, by norm_num⟩

variable [Epoch] [Cur]

def brushMask (s : Spot) (n : ℤ) (x : X 4) : ℝ :=
  brushBump (K.val ^ (0.7 * l) • (x - event (.print s.loom.sender) n))

/-- Unscaled positive flash trace of one slot. -/
def brushFlash (v : Low) (s : Spot) (n : ℤ) (i : BrushSlot) : Profile :=
  flash v (s.loom.beam i.1) i.2 n (illuminate s i.1 i.2)

/-- Computing unit on each slot (includes displacement factor). -/
def brushUnit : ℝ := (K.val ^ (2100 : ℝ))⁻¹ * K.val⁻¹

def brushFeed (v : Low) (s : Spot) (n : ℤ) (sign : Bool) (i : BrushSlot) : Feed :=
  Pi.single (s.loom.beam i.1).gate
    (signedPulse (brushPos sign i) (brushUnit • brushFlash v s n i))

def brushInput (v : Low) (s : Spot) (n : ℤ) (sign : Bool) (t : BrushSlot → ℝ) : Feed :=
  ∑ i, t i • brushFeed v s n sign i

/-- Mixed page for slot set `r`. Computed with input traces in
`brushUnit` units; boosted so only the K⁻¹ factor per slot remains. -/
def brushPage (v : Low) (s : Spot) (n : ℤ) (sign : Bool)
    (r : Finset BrushSlot) : Page :=
  (K.val ^ (2100 : ℝ)) ^ r.card •
    K.mix (fun t => (brushCell s n).solve v.lf (brushInput v s n sign t) 0) r

def brushTag (isD : Bool) : FieldTag :=
  if isD then .bound else .rem

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
