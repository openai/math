module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgePlay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroAdmit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunBook
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunTrace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondRoot

/-!
# Interior coupling and detachment (EDrop)

A Sound coupler is eligible for local dual wave tests in the interior.
Among other things it admits detachment of waves arriving at the gate of
the source wedge (see `Gate`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

@[expose] public section
noncomputable section

open Run Scan
open Ep (K root p)
variable [Epoch]
local notation "I" => Region.interior

def stationV [Cur] := (Ep.drum 0).v ∘ Ep.station.orbit.psi
def stationTheta [Cur] := (Ep.drum 0).θ ∘ Ep.station.orbit.psi

/-- Distinguished direction, from the negative spatial gradient. -/
def axisDir [Cur] (x : X 4) : X 3 :=
  let p : X 3 := fun i => -pd i.succ stationV x
  (len p)⁻¹ • p

/-- Detachment at direction separated from the central direction:
we are allowed to stop tracking this wave by macroscopic ray tests. -/
def Gate [Cur] (r : ℝ) (x : Node) : Prop :=
  stationV x.pt ∈ Set.Icc (-(r^90)) (-(r^90)/2) ∧
  ‖stationTheta x.pt‖ ≤ r^14 ∧ r^24 ≤ dist x.dir (axisDir x.pt)

variable {k : Shape}

/-- Output for one seam atom: a twin field `u` that pays the current J,
up to negligible error. Supported in a short time slab. -/
structure Detached (C : ℋ (Coupler k)) (r : ℋ ℝ) (B : ℋ (Book I k))
    (a : ℋ (Atom I k)) (m : ℝ) (u : ℋ k.Field) : Prop where
  smooth : Ev (COn ⊤ u Set.univ)
  short : Ev (∀ x, u x ≠ 0 → |x 0 - a.s| ≤ r ^ 5)
  band (j : ℕ) (hj : j ≤ root) :
    (View.of K (Ep.wedge 25)).Band j (m + 3*p) (j*m + (m+p)*Epoch.big 500000) u
  error : (View.of K (Ep.wedge 25)).Null ((C.op I).act u - B.J C a)

/-- Can detach any high-frequency atom arriving at the gate, with the
*same* internal function of book and atom, for this gate parameter r. -/
def Admits (C : ℋ (Coupler k)) (r : ℋ ℝ) (u : ℋ (Book I k → Atom I k → k.Field)) : Prop :=
  ∀ (c : Clock) (B : ℋ (Book I k)) (a : ℋ (Atom I k)) (m : ℝ),
    Region.interior.base/4 ≤ m → K.Mag m a.M → Ev (Gate r a.node) → Book.WorksAt c C B a m →
    Detached C r B a m (u B a)

/-- Eligibility for interior tests. -/
structure Sound (C : ℋ (Coupler k)) : Prop where
  good : Coupler.Good I C
  band : (View.of K (Ep.wedge 50)).Band root (10*p) 0 C.actual
  smooth : Ev (COn ⊤ C.actual (Ep.wedge 50))
  drop : ∃ g : ℋ ℝ, Margin g ∧ ∀ r : ℋ ℝ, Margin r → Ev (r ≤ g) → ∃ u, Admits C r u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
