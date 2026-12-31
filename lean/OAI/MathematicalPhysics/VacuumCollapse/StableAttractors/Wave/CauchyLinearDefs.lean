module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDefs

/-!
# Linear Cauchy problem: definitions

As in `Cauchy.Defs`, for linear equations; also Fourier transform
on pairs of fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open Filter Set
open scoped Topology

@[expose] public section
noncomputable section

variable {E F ι : Type}

def YData.map (T : E → F) (y : YData E) : YData F :=
  (T ∘ y.1, T ∘ y.2)

def YData.mapVal (T : E → F) : YData (ι → E) → YData (ι → F) :=
  YData.map (fun z => T ∘ z)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def WP.spatial (p : WP) (y : YData E) (x : X 3) : E :=
  (∑ i, ∑ j, p.c i j • pds [i, j] y.1 x) + ∑ i, (2 * p.d i) • pd i y.2 x

variable [Fintype ι]

def Coeff.spatial (a : Coeff ι) (y : YData (ι → E)) (x : X 3) : ι → E :=
  a.p.spatial y x + a.lower (y.jet x)

/-- Wave generator on a classical pair. -/
def LinearEq.spatial (a : LinearEq ι) (t : ℝ) (y : YData (ι → E)) : YData (ι → E) :=
  (y.2, fun x => (slice a t x).spatial y x)

def YData.value (y : YData E) (x : X 3) : E × E :=
  (y.1 x, y.2 x)

/-- Pair evolution with forcing in both components. -/
def LinearEq.pairEq (a : LinearEq ι) (f y : ℝ → YData (ι → E)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : X 3, HasDerivWithinAt (fun s => (y s).value x)
    ((a.spatial t (y t) + f t).value x) I t

/-- Classical solution (forcing on velocity only). -/
structure LSol (n : ℕ) (I : Set ℝ) (a : LinearEq ι) (f u : X 4 → ι → E) : Prop where
  smooth : COn 2 u (slab I)
  eqn : ∀ x ∈ slab I, pds [0, 0] u x = (a x).acc u x + f x
  path : YPath n I (ydata u)

/-- Fourier state of complex data. -/
def YData.state (y : YData (ι → ℂ)) : State ι := ofFields y.1 y.2

/-- Fourier state of real data. -/
def YData.realState (y : YData (ι → ℝ)) : State ι := ofRealFields y.1 y.2

/-- Synthesize fields from Fourier coefficients (intended at high levels). -/
def State.fields (u : State ι) : YData (ι → ℂ) :=
  (fun x => (u.value x).1, fun x => (u.value x).2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
