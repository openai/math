module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyOutflow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WaveQSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusField

/-!
# Quasilinear Cauchy problem: definitions

For high integer regularity, it is often convenient to work directly
with pairs of fields (not distributions). This file defines the raw
Sobolev data/path norms on such pairs and the notion of solution for
a local equation `QEq`. We require actual classical solutions, with
ambient differentiability even at the initial and final slice.

See [V] A6, especially A6.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open Filter Set
open scoped Topology

@[expose] public section
noncomputable section

variable {E F ι : Type}

/-- Pair of spatial fields: displacement and velocity. -/
abbrev YData (E : Type) := (X 3 → E) × (X 3 → E)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def ydata (u : X 4 → E) (t : ℝ) : YData E :=
  (slice u t, slice (pd 0 u) t)

/-- Data regularity: continuous periodic fields of Sobolev orders
`n`, `n-1` respectively (here truncated at 0). -/
def YHas (n : ℕ) (y : YData E) : Prop :=
  Torus.Has n y.1 ∧ Torus.Has ↑(n-1 : ℕ) y.2

def ynorm (n : ℕ) (y : YData E) : ℝ :=
  max (Torus.hnorm n y.1) (Torus.hnorm ↑(n-1 : ℕ) y.2)

/-- Strong continuous path in the data space. -/
structure YPath (n : ℕ) (I : Set ℝ) (y : ℝ → YData E) : Prop where
  has : ∀ t ∈ I, YHas n (y t)
  tends : ∀ t ∈ I, Tendsto (fun s => ynorm n (y s - y t)) (𝓝[I] t) (𝓝 0)

/-- Likewise for a single field. -/
structure HPath (n : ℕ) (I : Set ℝ) (u : ℝ → X 3 → E) : Prop where
  has : ∀ t ∈ I, Torus.Has n (u t)
  tends : ∀ t ∈ I, Tendsto (fun s => Torus.hnorm n (u s - u t)) (𝓝[I] t) (𝓝 0)

/-- First jet read off from a pair. -/
def YData.jet (y : YData E) (x : X 3) : Option (Fin 4) → E
  | none => y.1 x
  | some i => Fin.cases (y.2 x) (fun j => pd j y.1 x) i

variable [Fintype ι]

/-- Extended with the second derivatives (spatial after any). -/
def YData.slots (y : YData (ι → ℝ)) (x : X 3) : Slot ι → ℝ :=
  Slot.make (y.jet x) (fun i j =>
    Fin.cases (pd i y.2 x) (fun k => pds [i, k] y.1 x) j)

/-- Equation RHS (excluding forcing), computed from a pair on one slice. -/
def QSym.spatial (Q : QEq ι) (t : ℝ) (y : YData (ι → ℝ)) (x : X 3) : ι → ℝ :=
  Q.rhs (X.cons t x) (y.slots x)

/-- Classical solution at high regularity. Forcing sign convention:
∂tt u = Q.acc u + f. -/
structure QSol (n : ℕ) (I : Set ℝ) (Q : QEq ι) (f u : X 4 → ι → ℝ) : Prop where
  smooth : COn 2 u (slab I)
  eqn : ∀ x ∈ slab I, pds [0, 0] u x = Q.acc u x + f x
  path : YPath n I (ydata u)

/-- Equation on a pair, only requiring within derivatives in time.
Predicated at a single spatial point, so also supports localization. -/
def QSym.pairEq (Q : QEq ι) (f : X 4 → ι → ℝ) (y : ℝ → YData (ι → ℝ))
    (I : Set ℝ) (t : ℝ) (x : X 3) : Prop :=
  HasDerivWithinAt (fun s => (y s).1 x) ((y t).2 x) I t ∧
  HasDerivWithinAt (fun s => (y s).2 x) (Q.spatial t (y t) x + slice f t x) I t

/-! ## Coefficient bounds -/

/-- Periodic in spatial variables. -/
structure QPer (I : Set ℝ) (Q : QEq ι) : Prop where
  wp : ∀ t ∈ I, ∀ z, Torus.Per (fun x => Q.wp (X.cons t x, z))
  low : ∀ t ∈ I, ∀ z, Torus.Per (fun x => Q.low (X.cons t x, z))

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bound on all derivatives through order `n` (including order zero). -/
structure JetBound (n : ℕ) (f : E → F) (x : E) (M : ℝ) : Prop where
  smooth : CAt n f x
  bound : ∀ k ≤ n, ‖iteratedFDeriv ℝ k f x‖ ≤ M

/-- Smooth and hyperbolic with uniform bounds at one jet input. -/
structure QBound (n : ℕ) (Q : QEq ι) (x : X 4) (z : Option (Fin 4) → ι → ℝ) (M : ℝ) :
    Prop where
  wp : JetBound n Q.wp (x, z none) M
  low : JetBound n Q.low (x, z) M
  good : (Q.wp (x, z none)).Good
  elliptic : ∀ ξ, ‖ξ‖ ^ 2 ≤ M * (Q.wp (x, z none)).quad ξ

/-- Bounds in a vertical tube around given jets. -/
def QTube (n : ℕ) (I : Set ℝ) (Q : QEq ι) (y : ℝ → YData (ι → ℝ)) (r M : ℝ) : Prop :=
  ∀ t ∈ I, ∀ x z, ‖z - (y t).jet x‖ ≤ r → QBound n Q (X.cons t x) z M

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
