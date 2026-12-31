module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.IVPigmentPhase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment

open Stabilization

/-!
# Joint illumination by quartet stencils, shrinking chamber

The joint test associated with a stencil pairs
* phase variation accumulated up to the event, for forward modes
  in shrinking orientation;
* dual-tested stress down the exiting rays up to *any* allowed cutoff
  beyond the sheet.

`Lit` says there are enough tests to determine an arbitrary bilinear
functional on the two mode coordinate spaces. We ask this of a given pair
of mode lists, with no specific normalization required here. Orientation
throughout this file is shrinking.

We use **all** stencils in the available sight geometry. The conclusion
is purely linear algebra on exact station data; no quantitative control
as the station varies is needed. When applied in the four-wave test for the
expanding chamber, phase and stress will trade roles.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab
open Set Filter MeasureTheory
open SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port Bichar SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- An event and one quartet of momenta. -/
@[ext]
structure Chord where
  x : V 4
  p : Fin 4 → V 3
  deriving Inhabited

namespace Chord

def sky (h : Chord) (i : Fin 4) : Sky := (h.x, h.p i)

/-- Signed wave covectors. -/
def ξ (h : Chord) (g : Met) (i : Fin 4) : V 4 :=
  Stencil.sign i • wav (g h.x) (h.p i)

def Valid (h : Chord) (s : Stencil) (g : Met) : Prop :=
  s.IsValid (g h.x) (h.ξ g)

/-- Quartet difference of a sky reading. -/
def sum (h : Chord) (f : Sky → ℝ) : ℝ :=
  ∑ i, Stencil.sign i * f (h.sky i)

end Chord

variable {d : ℕ}

def Tests (pairs : Set (V d × V d)) : Prop :=
  ∀ B : V d →ₗ[ℝ] V d →ₗ[ℝ] ℝ, (∀ y z, (y,z) ∈ pairs → B y z = 0) → B = 0

/-- Ray geometry for one test; T is an absolute cutoff time. -/
structure Exits (φ : Cal.Farm) (b : Cal.Shell) (T : ℝ) (z : Sky) : Prop where
  small : rad (sp z.1) < φ.rho
  sight : Cal.Sight φ b z.1 z.2
  future : z.t < T
  thru (t) : t ≤ T →
    Through b.i {x | rad (sp x) < 0.12} z.t z.phase t
  exterior : 0 < b.sheet.gap (z.atTime b.i T).1

local notation "Field" => Ground (Ten ℝ)

variable (φ : Cal.Farm) (b : Cal.Shell) (u : Field)
    (v w : Fin d → Field)

def fromPast (h : Chord) : V d :=
  fun j => h.sum (phase b.i u.uncurry (v j).uncurry (Iic (h.x 0)))

def toExit (h : Chord) (T : ℝ) : V d :=
  fun j => h.sum (raytest 1 b.i u.uncurry (w j).uncurry (Icc (h.x 0) T))

structure Eligible (s : Stencil) (h : Chord) (T : ℝ) : Prop where
  valid : h.Valid s b.i
  exits (i) : Exits φ b T (h.sky i)
  phase (i j) : PhaseOK b.i u.uncurry (v j).uncurry (Iic (h.x 0)) (h.sky i)
  test (i j) : RaytestOK 1 b.i u.uncurry (w j).uncurry (Icc (h.x 0) T) (h.sky i)

def pairs (s : Stencil) : Set (V d × V d) :=
  {p | ∃ h T, Eligible φ b u v w s h T ∧ p = (fromPast b u v h, toExit b u w h T)}

def Lit : Prop :=
  ∀ s : Stencil, Tests (pairs φ b u v w s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment
