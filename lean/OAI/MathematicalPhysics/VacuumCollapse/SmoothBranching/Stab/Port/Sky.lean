module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Ports and sky tests

See Hi1 and V.I1. Spacetime metric `g` will be the chamber metric
(physical metric stripped of the pure time-dependent scale). Activities on
an open conic part of the port space. Phase variations are homogeneous of
degree one. We use **all** nonzero spatial momenta (not a particular section),
with the sign convention of `Bichar`: the optical spacetime covector is
past-raising.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open EAlg
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Event and spatial covector (a port). -/
abbrev Sky := V 4 × V 3

namespace Sky

def t (z : Sky) : ℝ := z.1 0

def phase (z : Sky) : Bichar.Phase := (sp z.1, z.2)

def ofPhase (s : ℝ) (e : Bichar.Phase) : Sky := (tx s e.1, e.2)

def dilate (r : ℝ) (z : Sky) : Sky := (z.1, r • z.2)

def shift (T : ℝ) (z : Sky) : Sky := (z.1 + tx T 0, z.2)

variable (g : Bichar.Met)

/-- Ray from a port (coinciding with it at the port's time). -/
def atTime (z : Sky) (s : ℝ) : Sky :=
  ofPhase s (Bichar.ray g z.t z.phase s)

/-- Generator of transport on port space, in coordinate time. -/
def rayGen (z : Sky) : Sky := ofPhase 1 (Bichar.field g (z.t, z.phase))

def cov (z : Sky) : V 4 := Bichar.wav (g z.1) z.2

def nullVec (z : Sky) : V 4 := -((g z.1)⁻¹ *ᵥ z.cov g)

/-- Optical transport coefficient. Dot with the chamber metric variation
`h` to get the variation of the Hamiltonian, the negative of the derivative
of the phase variation along rays. Same coefficient for outgoing integral. -/
def src (z : Sky) : Ten ℝ :=
  let v := z.nullVec g
  (2 * v 0)⁻¹ • dualTen (Matrix.vecMulVec v v)

end Sky

/-! ## Sky derivatives -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def vertical (i : Fin 3) (y : Sky → E) (z : Sky) : E :=
  fderiv ℝ y z (0, Pi.single i 1)

def vh (i j : Fin 3) (y : Sky → E) : Sky → E := vertical i (vertical j y)

/-- Detects the trace-free part of the Hessian on the sky. Use all entries
to allow redundant tests and avoid a frame choice. -/
def testSky (g : Bichar.Met) (i j k l : Fin 3) (y : Sky → E) (z : Sky) : E :=
  let q := fun a : Sky => a.cov g 0
  vh i j q z • vh k l y z - vh k l q z • vh i j y z

def DarkAt (g : Bichar.Met) (y : Sky → ℝ) (z : Sky) : Prop :=
  ∀ i j k l, testSky g i j k l y z = 0

/-- Unstable receive and send responses, in some real coordinates.
`v` used as unstable coordinate (receive) or **dual** (send).
`A` acts on unstable coordinates, not duals. -/
structure Responses (n : ℕ) where
  A : V n ≃ₗ[ℝ] V n
  C : Sky → V n
  S : Sky → V n

/-- Both PBH tests, restricted to ports in O. "Ordinary" is to be included
in the choice of O. -/
structure Responses.PBH {n : ℕ} (R : Responses n) (g : Bichar.Met) (O : Set Sky) : Prop where
  receive (v : V n) : (∀ z ∈ O, DarkAt g (fun a => R.C a ⬝ᵥ v) z) → v = 0
  send (v : V n) : (∀ z ∈ O, DarkAt g (fun a => R.S a ⬝ᵥ v) z) → v = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port
