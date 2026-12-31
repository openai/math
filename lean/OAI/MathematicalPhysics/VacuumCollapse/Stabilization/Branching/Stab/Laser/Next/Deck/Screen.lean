module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WKB
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

/-!
# Outgoing rays at logarithmic ages

For the WKB expansions through the receiver, we need to use ray tubes
which need *not* leave the chamber in bounded time. Our interface to
this geometry uses a frequency-dependent window or `Screen`.
It includes:

* A capped base phase, retaining the ray tube phase inside a long
  but finite window;
* Two masks (encoded as in `Beam`), an open core for the eikonal
  and a smaller closed packet region for amplitude;
* Weights. Jets of phase cost powers of the mild weight `w`;
  amplitude decays paying even the steep weight `H`. The price
  accounts for the length of the window, spatial concentration,
  and damping along rays;
* Linear transport solvers in these weights. We need only a single
  pair of weights for *all* iteration steps. The bounds for
  transport do lose a little weight; we will recoup this loss from
  the Picard small factor (using a different rule for slow terms,
  where the high costs of phase are offset by amplitude decay).

See manuscript N3 for the relevant WKB construction, and
`Cruise` for our Picard scheme.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted jet bound, with budget evaluated at the test point.
We will not need to differentiate weights. -/
def Quote (A : Hy (Set X)) (j : ℕ) (B : Hy (X → ℝ)) (f : Hy (X → E)) :=
  ∀ x : Hy X, Ev (x ∈ A) → JetAt Budget.base j (B x) f x

/-- Weighted jet bound written with separate scale `a`. -/
abbrev WJB (A : Set X) (j : ℕ) (B : Hy (X → ℝ)) (a : Hy ℝ) (f : Hy (X → E)) :=
  Quote A j (fun x => a * B x) f

/-- A phase window.
For the masks we use the convention of Beam; no regularity
required of the mask itself. The age field is not used. -/
structure Screen extends Beam where
  w : Scalar
  H : Scalar
  amp : Carrier →ₗ[ℝ] Carrier
  phase : Scalar →ₗ[ℝ] Scalar

namespace Screen

instance : Inhabited Screen := ⟨⟨default, 1, 1, 0, 0⟩⟩

section Weights
variable (s : Screen)

/-- Weight paid by amplitudes. -/
def aw : Pad → ℝ := fun z => (s.H z.1)⁻¹

/-- Allowed price for sources of amplitude. -/
def aw' : Pad → ℝ := fun z => s.aw z / (s.w z.1) ^ 4
/-- Weight paid by phases. -/
def pw : Scalar := fun x => (s.w x) ^ 4
/-- Allowed price for sources of phase. -/
def pw' : Scalar := fun x => (s.w x) ^ 2

end Weights

section Transport
variable (s : Screen) (d : Deck)

def half : Matrix SymIx SymIx ℝ →L[ℝ] Ten ℝ →L[ℝ] Ten ℝ :=
  (2 : ℝ)⁻¹ • LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ))

/-- Potential in amplitude transport. -/
def potential (x : Sp) : Ten ℝ →L[ℝ] Ten ℝ :=
  half (((d.lc d.ξ d.u).uncurry x).phasePot (jCov s.φ x))

abbrev ray := s.vec d.baseA

end Transport

/-- Frequency-capped phase agrees with the base phase through
the core window and through the whole collar. -/
structure Matches (d : Deck) (q : ℕ) (K : ℝ) (s : Screen) : Prop where
  periodic : Function.Periodic s.φ d.jump
  packet : ∀ x ∈ d.active,
    s.ρ x ≤ 1 ↔ d.beam.ρ x ≤ 1 ∧ d.beam.age x ≤ Long q * Real.log K
  core : ∀ x ∈ d.active,
    s.ρ x < 6 ↔ d.beam.ρ x < 6 ∧ d.beam.age x < 2 * Long q * Real.log K
  agrees : EqOn s.φ d.beam.φ (s.core d.active)
  collar : EqOn s.φ d.beam.φ d.collar
  west : d.rate ≤ 0 → EqOn s.φ d.beam.φ d.active

def young (s : Screen) (d : Deck) (q : ℕ) (K : ℝ) :=
  {x ∈ s.core d.active | d.beam.age x < Long q / 2 * Real.log K}

structure Good (d : Deck) (q : ℕ) (ω : Scale) (s : Hy Screen) : Prop where
  matches' : Ev (Matches d q ω.K s)
  phase_cost : WJB d.active q s.w 1 s.φ
  size : Ev (∀ x ∈ d.active, 1 ≤ s.w x ∧
    s.w x ^ (1000 * q) ≤ s.H x ∧ s.w x ^ (1000 * q) ≤ ω.K)
  late : Ev (∀ x ∈ s.core d.active, x ∉ s.young d q ω.K → ω.K ^ (2 * q) ≤ s.H x)
  mild (x : Hy Sp) : Ev (x ∈ d.collar) → s.H x ≲ 1
  west : d.rate ≤ 0 → ∀ x : Hy Sp, Ev (x ∈ d.active) → s.H x ≲ 1
  phase {j : ℕ} {a : Hy ℝ} {f : Hy Scalar}
    (pos : 0 < j) (room : j + 100 ≤ q)
    (hf : WJB d.active j s.pw' a f)
    (dark : Ev (EqOn f 0 d.row)) :
    let u : Hy Scalar := s.phase f
    WJB d.active j s.pw a u ∧
    Ev (EqOn u 0 d.row ∧
      (Shifts d.active d.jump f → Shifts d.active d.jump u) ∧
      ∀ x ∈ s.core d.active, fderiv ℝ u x (s.ray d x) = f x)
  amp {j : ℕ} {a : Hy ℝ} {f : Hy Carrier}
    (pos : 0 < j) (room : j + 100 ≤ q)
    (hf : WJB (padded d.active) j s.aw' a f)
    (shape : Ev (Next.Shape s.toBeam d.active f))
    (dark : Ev (EqOn f 0 (padded d.row))) :
    let u : Hy Carrier := s.amp f
    WJB (padded d.active) j s.aw a u ∧
    Ev (Next.Shape s.toBeam d.active u ∧
      EqOn u 0 (padded d.row) ∧
      (Shifts (padded d.active) (d.jump, 0) f → Shifts (padded d.active) (d.jump, 0) u) ∧
      ∀ z ∈ padded (s.young d q ω.K),
        fderiv ℝ u z (s.ray d z.1, 0) + s.potential d z.1 (u z) = f z)

end Screen

class ScreenAPI : Prop where
  setup {d : Deck} {q b : ℕ} (ω : Scale) (hd : d.Firm q b)
    (per : Function.Periodic (d.lc d.ξ d.u).uncurry d.jump)
    (cd : ∀ x ∈ closure d.active, ContDiffAt ℝ (q-4 : ℕ) (d.lc d.ξ d.u).uncurry x) :
    ∃ s : Hy Screen, Screen.Good d q ω s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
