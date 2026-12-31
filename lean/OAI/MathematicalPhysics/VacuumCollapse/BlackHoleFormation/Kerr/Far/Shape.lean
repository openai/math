module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.FarRep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Linear energy model at infinity

We describe the shape of the leading coefficients in a symmetric system
near `x = 0`. Derivatives are in conormal form (time, `x ∂ₓ` and rotations);
angular derivatives include a constant action to account for rotating
components. On an orthogonal projection `P` (depending only on angle), the
radial axis degenerates with main coefficient `x/2`. On the complementary
projection `Q` it instead has a strictly negative main coefficient times
`1/x`. This is suited to a weighted estimate up to a wall near `x = 0`
with outflow.

This module defines the shape and the equation operator `Shape.L` in
ordinary variables. Energy estimates in other modules will be phrased
using fields (`Jet`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Matrix ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Structure of the model system. The endomorphism coefficients depend
on angle; we specify smooth extensions off the sphere for convenience.
See `Shape.main` for their roles. -/
structure Shape (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  spin : Rep E
  /-- Symmetrizer (inner product). -/
  g : E →L[ℝ] E →L[ℝ] ℝ
  P : V 3 → End E
  T : V 3 → End E
  A : V 3 → End E
  B : Fin 3 → V 3 → End E
  cdP : ContDiff ℝ ∞ P
  cdT : ContDiff ℝ ∞ T
  cdA : ContDiff ℝ ∞ A
  cdB (i : Fin 3) : ContDiff ℝ ∞ (B i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rotation derivative (on functions of angle). -/
def Rep.rotD (σ : Rep E) (i : Fin 3) (F : V 3 → E) (n : V 3) : E :=
  fderiv ℝ F n (Pi.single i 1 ⨯₃ n) - σ.rot i (F n)

/-- Optional twisted conormal derivative (`none`: the identity). -/
def Rep.D? (σ : Rep E) : Option Axis → (V 4 → E) → V 4 → E
  | some a => σ.D a
  | none => id

namespace Shape

variable (s : Shape E)

def Q (n : V 3) : End E := ContinuousLinearMap.id ℝ E - s.P n

def Sym (L : End E) : Prop :=
  ∀ u v, s.g (L u) v = s.g u (L v)

/-- Properties at a fixed angle. -/
structure At (n : V 3) : Prop where
  symP : s.Sym (s.P n)
  symT : s.Sym (s.T n)
  symA : s.Sym (s.A n)
  symB (i : Fin 3) : s.Sym (s.B i n)
  PP (u : E) : s.P n (s.P n u) = s.P n u
  TP (u : E) : s.T n (s.P n u) = s.P n u
  AP (u : E) : s.A n (s.P n u) = 0
  posT (u : E) : u ≠ 0 → 0 < s.g u (s.T n u)
  posA (u : E) : u ≠ 0 → s.P n u = 0 → 0 < s.g u (s.A n u)
  rotP (i : Fin 3) : (s.spin.hom s.spin).rotD i s.P n = 0
  rotT (i : Fin 3) : (s.spin.hom s.spin).rotD i s.T n = 0
  rotA (i : Fin 3) : (s.spin.hom s.spin).rotD i s.A n = 0
  rotB (i k : Fin 3) :
    (s.spin.hom s.spin).rotD i (s.B k) n = ∑ j, eps i j k • s.B j n

/-- Symmetries and positivity for the model. -/
structure Good : Prop where
  valid : s.spin.Valid
  symm (u v : E) : s.g u v = s.g v u
  pos (u : E) : u ≠ 0 → 0 < s.g u u
  skew (i : Fin 3) (u v : E) : s.g (s.spin.rot i u) v = -s.g u (s.spin.rot i v)
  sphere {n : V 3} (hn : rad n = 1) : s.At n

/-- Coefficients of the model at angle `n` and `x = r`. We use index
`some a` for the term multiplying the derivative along axis `a`,
and index `none` for the zeroth order term. -/
def main (n : V 3) (r : ℝ) : Option Axis → End E
  | some .time => s.T n
  | some .radial => (r / 2) • s.P n - r⁻¹ • s.A n
  | some (.ang i) => s.B i n
  | none => (2 * r) • s.P n

/-- Equation LHS at `z`, with coefficient error `K`. -/
def L (z : V 4) (K : Option Axis → End E) (u : V 4 → E) : E :=
  ∑ i, (s.main (ang z) (x z) i + K i) (s.spin.D? i u z)

end Shape

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
