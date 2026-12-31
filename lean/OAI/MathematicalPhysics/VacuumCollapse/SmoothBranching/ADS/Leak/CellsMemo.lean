module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsSlice

/-!
# The leakage iteration

* `slice u` is the cutter through the working seam, on a pair. See
  also `comb`, its wave part.
* `Memo` expresses approximability in the sliding leak bandwidths,
  for the field sliced below any work seam. Measured in the pair norm!
  This is our bookkeeping through the leakage iteration.
* `Dim`, `Loud` express temporal frequency ceilings/floors.
* `rock` is the multiplier variation used to extract a budget from
  the nonlinear gradient: see also the wave energy argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

@[expose] public section
noncomputable section

open Years RM Ultra Micro Front Action

variable [Request] [Design]

section

variable [Moment] [Tempo] [Horizon]

/-- Temporal cutter on the elliptic fields. -/
def eclipse (u : Slide) : COp EllIx EllIx :=
  ∑ i, film i ⊚ (MatOp.diag fun p => Real.smoothTransition
    (2 - ((seam u (mark i))⁻¹ * tau p.1.1)^2)) ⊚ film i

/-- Slice a pair at work seam u. -/
def slice (u : Slide) : COp RunIx RunIx :=
  sumDiag (comb u) (eclipse u)

/-- Temporal version of a signed leak detector. Accordingly, we build
a pair multiplier for work across the plateau. -/
def twist : COp EllIx EllIx :=
  ∑ i, film i ⊚ (MatOp.diag fun p =>
    (Real.smoothTransition ((bootP (mark i))⁻¹ * tau p.1.1 - 1) : ℂ) -
    (Real.smoothTransition ((bootP (mark i))⁻¹ * (-tau p.1.1) - 1) : ℂ)) ⊚ film i

def tremorEll : COp EllIx EllIx :=
  Complex.I • (clockMul W ⊚ twist ⊚ clockMul W)

/-- Plateau variation operator. We want the Hermitian pairing in energy,
but the bilinear pairing in gradient algebra; we insert a reality flip to
compensate. -/
def rock (Q : COp WaveIx WaveIx) : COp RunIx RunIx :=
  sumDiag (cbarMat (tremor Q)) (cbarMat tremorEll)

/-- Local bill cap. -/
def brim (t : ℝ) : ℝ := amp t * N ^ Years.eta

end

variable [Scene]

/-- Temporal frequency ceiling up to subpower.
Offsets polynomial losses; use on polynomially bounded fields. -/
def Dim {I : Type} (r : Hy ℝ) (x : Hy (CField I)) : Prop :=
  ∀ s : Hy ℝ, r ≺[faint] s → Moot (projOp {p | |s| ≤ |tau p.1.1|} x)

/-- Temporal frequency floor up to subpower. -/
def Loud {I : Type} (r : Hy ℝ) (x : Hy (CField I)) : Prop :=
  ∀ s : Hy ℝ, s ≺[faint] r → Moot (projOp {p | |tau p.1.1| ≤ |s|} x)

variable [Pace] [Span]

/-- Fields regular enough to test the momentum estimates. Includes
temporal ceilings through a work seam, up to subpower. -/
structure Prepared (i : HPane) (u : Slide) (t : Hy RunField) : Prop where
  motif : Motif 8 t
  full : Full (wavePart t)
  sob : OBall coarse (RM.full 8) (wavePart t) 1
  near : Near t i
  dim : Dim (seam u (mark i)) t

/-- Working-tail test: kills narrower bands. We will use this before
projecting the wave to the cone. -/
structure ProbeReady (i : HPane) (a u : Slide) (t : Hy RunField) : Prop
    extends Prepared i u t where
  wave : ∀ y : Hy WaveField, Around y i → Fine none a i y →
    ‖cbra (wavePart t) y‖ ≺[coarse] 1
  ell : ∀ y : Hy EllField, Around y i → LeanBw a i y →
    ‖cbra (ellPart t) y‖ ≺[coarse] 1

variable [Kit]

/-- Approximability for the leakage iteration on a field x. -/
def Memo (x : Hy RunField) (r : Hy ℝ) : Prop :=
  ∀ (i : HPane) (a u : Slide), ∃ y : Hy RunField,
    Ev (Aligned 0.2 y) ∧ Around y i ∧ LeanBw a i y ∧
    DNorm y ≲[faint] brim (mark i) ∧
    W (mark i) * DNorm (Wide i (slice u x) - y) ≲[faint] r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
