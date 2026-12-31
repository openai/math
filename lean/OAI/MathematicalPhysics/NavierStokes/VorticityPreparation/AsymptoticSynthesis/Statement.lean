module

public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.Vector
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Statement

/-!
# Harmonic synthesis (Colombeau version)

Colombeau reference construction, quantitative as in Paper I, for use
e.g. in Paper II. See `synthesize` in `Assemble`.

Input: regular incompressible motion localized in a ball. Output: a
reference motion with exact endpoints, and command (harmonic velocity
jet through degree 2) on an enlarged workspace. Here there is no longer
any error between velocity and command on workspace.

Inputs can be families (nearly internal velocity). Affine dependence
as for ordinary synthesis: zero-sum combinations of synthesized velocities
or commands are controlled by corresponding combinations of input velocities.

Costs measured in exponents. Rate `a` means jet amplitude bound exp a,
directions of norm ≤ exp(-a).
-/

open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.AsymptoticSynthesis

open Analysis.AsymptoticField Set Function
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

section
variable [Scale]

/-- Exterior twist around the third axis. -/
def twist (k : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  let θ := k * (x ⬝ᵥ x)
  ![ccos θ * x 0 - csin θ * x 1, csin θ * x 0 + ccos θ * x 1, x 2]

/-- Maps from the start, backward maps, Eulerian velocity. -/
structure Travel where
  f : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  b : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  v : 𝓡 → AsymptoticVector3 → AsymptoticVector3

abbrev Rate {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (a : ℝ) (f : X → Y) (x : X) :=
  JetBound {u | ‖u‖ ≤ exp (-a)} f x (exp a)

/-- The input request is a motion localized in a ball, with regular maps and
solenoidal velocity. We include a spatial Jacobian budget for maps in both directions. Also holds
with worse costs for our output motion. -/
structure Request (a : ℝ) (r : 𝓡) (m : Travel) : Prop where
  regular_f : Regular (uncurry m.f)
  regular_b : Regular (uncurry m.b)
  regular_v : Regular (uncurry m.v)
  start : m.f 0 = id
  left_inv (t) : LeftInverse (m.b t) (m.f t)
  right_inv (t) : RightInverse (m.b t) (m.f t)
  ode (t x) : HasDerivAt (fun s => m.f s x) (m.v t (m.f t x)) t
  sol (t x) : cdiv univ (m.v t) x = 0
  supp (t) {x} : r < clen x → m.v t x = 0
  silent {t} : t ∉ Ioo (0 : 𝓡) 1 → m.v t = 0
  rate_v (p) : Rate a (uncurry m.v) p
  jac_f (t x) : ‖jacobianWithin univ (m.f t) x‖ ≤ exp a
  jac_b (t x) : ‖jacobianWithin univ (m.b t) x‖ ≤ exp a

structure Piece extends Travel where
  cmd : 𝓡 → Col (VJet 2)

/-- Successful playback of `m` with cost factor C, input rate a,
and tracking rate h. We may have h much larger than a; it's crucial that
in the interior the spatial rate is only C times a. -/
structure Success (C a h : ℝ) (r W : 𝓡) (m : Travel) (g : Piece) : Prop
    extends Request (C * h) (32 * W) g.toTravel where
  endpoint : g.f 1 = m.f 1
  det (t x) : (jacobianWithin univ (g.f t) x).det = 1
  support (t) {x} : 32 * W ≤ clen x → g.f t x = x
  before {t} : t ≤ 0 → g.f t = id
  after {t} : 1 ≤ t → g.f t = g.f 1
  wave (t) {x} : clen x ≤ W → VJet.ceval (g.cmd t) x = g.v t x
  regular_cmd : Regular g.cmd
  quiet {t} : t ∉ Ioo (0 : 𝓡) 1 → g.cmd t = 0
  rate_cmd (t) : Rate (C * h) g.cmd t
  joint_f (p) : Rate (C * h) (fun z : 𝓡 × AsymptoticVector3 => g.f z.1 z.2 - z.2) p
  joint_b (p) : Rate (C * h) (fun z : 𝓡 × AsymptoticVector3 => g.b z.1 z.2 - z.2) p
  space_f {q} : a ≤ q → ∀ t, ∀ {x}, ‖x‖ ≤ exp q → Rate (C * q) (g.f t) x
  space_b {q} : a ≤ q → ∀ t, ∀ {x}, ‖x‖ ≤ exp q → Rate (C * q) (g.b t) x
  radial (t x) : |clen (g.f t x) - clen (m.f t x)| ≤ 1
  radial_sharp (t x) : ‖clen (g.f t x) - clen (m.f t x)‖ ≤ exp (-h)
  exterior (t) : ∃ k : 𝓡, ‖k‖ ≤ 1 ∧ ∀ {x}, 8 * r ≤ clen x → clen x ≤ W →
    ‖g.f t x - twist k x‖ ≤ exp (-h)

variable {J : Type} {J₀ : ℕ → Type} [Model J J₀]

/-- Input hypotheses. We allow a = 0 for nearly internal families as long
as the parameter set is a `KSet`. -/
structure Family (a h : ℝ) (r W : 𝓡) (S : Set J) (m : J → Travel) : Prop where
  nonneg : 0 ≤ a
  budget : a ≤ h
  one_le : 1 ≤ r
  workspace : r ≤ W
  norm_r : ‖r‖ ≤ exp a
  norm_W : ‖W‖ ≤ exp h
  size : KSet S ∨ 0 < a
  request : ∀ j ∈ S, Request a r (m j)
  ni_v : NearlyInternalOn (fun p : J × 𝓡 × AsymptoticVector3 => (m p.1).v p.2.1 p.2.2) (S ×ˢ univ)

/-- Output, with near-internality also for maps in both directions. -/
structure Works (C a h : ℝ) (r W : 𝓡) (S : Set J) (m : J → Travel) (g : J → Piece) : Prop where
  success : ∀ j ∈ S, Success C a h r W (m j) (g j)
  ni_cmd : NearlyInternalOn (fun p : J × 𝓡 => (g p.1).cmd p.2) (S ×ˢ univ)
  ni_f : NearlyInternalOn (fun p : J × 𝓡 × AsymptoticVector3 => (g p.1).f p.2.1 p.2.2) (S ×ˢ univ)
  ni_b : NearlyInternalOn (fun p : J × 𝓡 × AsymptoticVector3 => (g p.1).b p.2.1 p.2.2) (S ×ˢ univ)
  ni_v : NearlyInternalOn (fun p : J × 𝓡 × AsymptoticVector3 => (g p.1).v p.2.1 p.2.2) (S ×ˢ univ)
  affine {ι : Type} [Fintype ι] (w : ι → 𝓡) (j : ι → J) {D : ℝ} :
    ∑ k, w k = 0 → (∀ k, j k ∈ S) →
    (∀ t x, ‖∑ k, w k • (m (j k)).v t x‖ ≤ D) → ∀ t,
    ‖∑ k, w k • (g (j k)).cmd t‖ ≤ exp (C * h) * D ∧
    ∀ x, ‖∑ k, w k • (g (j k)).v t x‖ ≤ exp (C * h) * D

end

/-- Budget factor coming from lifting to ordinary motions and playing the
synthesized reference motion. -/
@[no_expose] def innerCost : ℝ := 270 * PotentialSynthesis.synthExp

/-- The cost factor we use with `Works`. Account also for the conversion from
motion to velocity. -/
@[no_expose] def cost : ℝ := 3 * innerCost

theorem innerCost_ge : 1 ≤ innerCost := by
  have : 1 ≤ (PotentialSynthesis.synthExp : ℝ) := by exact_mod_cast PotentialSynthesis.synthExp_pos
  unfold innerCost
  linarith

theorem cost_ge : 1 ≤ cost := by
  unfold cost
  linarith [innerCost_ge]

end VorticityPreparation.AsymptoticSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
