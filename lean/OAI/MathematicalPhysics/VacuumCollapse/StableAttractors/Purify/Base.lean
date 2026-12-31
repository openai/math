module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Path
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Setup for purification (Far.2)

The argument is stated at one scale and separated from the Einstein
algebra. `Purify.Frame.Sound` is the set of hypotheses, `Frame.Clear`
the conclusion.

* Start with a scene and PathCriterion as in `Path`.
* Work on two nested buffered regions for the two passes (coarse and
  fine). They are backward invariant for the controlled legs.
* The equation is a **slow** linear wave equation with action estimate.
  All the fast terms, including those containing second derivatives,
  go in the RHS.
* The RHS is built from carriers (and the field), modulo negligible errors.
* The conclusion is that on the smaller core, modulo negligible errors,
  the field splits into slow envelopes with carrier modulations.

The smallness in the RHS hypothesis depends just on the frequency cap M,
not the bound on bad-path duration.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify

set_option autoImplicit false

open scoped Matrix Matrix.Norms.Elementwise Accelerate FastAdditive

/-- One-scale purification data; α indexes charges, ι indexes field components. -/
structure Frame (α ι : Type) extends Game α where
  core : Test → (ℋ (X 4)) → Prop
  buffer : Test → ℋ (Set (X 4))
  δ : ℝ
  P : ℋ (Wave.LinearEq ι)
  Q : ℋ (X 4 × X 4 → Matrix ι ι ℝ)
  u : ℋ (X 4 → ι → ℂ)

variable {α ι : Type}

/-- LHS in acceleration convention. -/
def lhs [Fintype ι] (P : Wave.LinearEq ι) (v : X 4 → ι → ℂ)
    (x : X 4) : ι → ℂ :=
  pd 0 (pd 0 v) x - (P x).acc v x

namespace Frame

variable (f : Frame α ι)

def domain : View f.K (X 4) := View.of f.K f.Ω

def view (m : Test) : View f.K (X 4) :=
  ⟨f.core m, 1⟩

/-- Region hypotheses for a two-pass backward argument. -/
structure Rooms : Prop where
  stable {m : Test} {x y : ℋ (X 4)} :
    f.core m x → f.K.Bd (-0.001) (y - x) → f.core m y
  sub {m : Test} {x : ℋ (X 4)} : f.core m x → Ev (x ∈ f.buffer m)
  margin {m : Test} {x y : ℋ (X 4)} :
    Ev (x ∈ f.buffer m) → f.K.Bd (-0.001) (y - x) → f.domain.has y
  nest {x : ℋ (X 4)} : Ev (x ∈ f.buffer .fine) → f.core .coarse x
  back {m : Test} {L : Leg α} : f.Free m L → f.core m L.stop.x → f.core m L.start.x
  tail {x : ℋ (X 4)} : f.domain.has x → f.K.Bd 0 (X.tail x)

def Eikonal (q : ℋ α) : Prop :=
  ∀ x : ℋ (X 4), f.domain.has x → f.K.Allowed f.c q x →
    Ev ((f.g x).inv.bil (f.c.grad q x) (f.c.grad q x) = 0)

/-- Region, carrier and path hypotheses. -/
structure Scene : Prop extends f.Rooms where
  freq : 2 ≤ f.M
  tiny : f.δ ≤ 1e-10
  carrier : f.domain.CarrierOK f.c f.δ
  dichotomy (q : ℋ α) : f.Eikonal q ∨ ∀ x : ℋ (X 4), f.domain.has x → f.K.Allowed f.c q x →
    f.K.Lo 2 ((f.g x).inv.bil (f.c.grad q x) (f.c.grad q x))
  path (m : Test) : f.PathCriterion m

/-- Sums allowed on the RHS: forcing at carriers, or scattering by a tiny carrier
times field derivative. -/
inductive AtomSum : (ℋ (X 4 → ℂ)) → Prop where
  | source {a : ℋ (α → X 4 → ℂ)} {B : ℝ} :
      f.domain.Env f.c 0.001 B a → AtomSum (f.c.realize a)
  | scatter {a : ℋ (α → X 4 → ℂ)} (j : ι) (w : List (Fin 4)) :
      f.domain.Env f.c 0.001 (-10000 * f.M) a → w.length ≤ 2 →
      AtomSum (f.c.realize a * pds w (fun x => f.u x j))
  | add {g h : ℋ (X 4 → ℂ)} : AtomSum g → AtomSum h → AtomSum (g+h)

def Source (g : ℋ (X 4 → ℂ)) : Prop :=
  ∃ h : ℋ (X 4 → ℂ), f.AtomSum h ∧
    ∀ x : ℋ (X 4), f.domain.has x → f.K.Negl (g x - h x)

variable [Fintype ι]

def force : ℋ (X 4 → ι → ℂ) := lhs f.P f.u

/-- The principal metric and slow coefficients. -/
structure Geometry : Prop where
  principal : Ev (f.P.prin = fun x => Wave.wpOf (f.g x))
  wave : f.domain.Band 0 1e-10 1e-10 f.P
  metric : f.domain.Band 0 1e-10 0 f.g
  temporal : Ev (∀ x, Temporal (f.g x))
  size : ∃ C : ℝ, Ev (∀ x, temporalSize (f.g x) ≤ C)

/-- Desired splitting. -/
def Clear : Prop :=
  ∃ (v : ℋ (α → X 4 → ι → ℂ)) (B : ℝ),
    (f.view .fine).Env f.c 0.05 B v ∧
    (f.view .fine).Null (f.u - f.c.realize v)

variable [DecidableEq ι]

/-- Bound on transport rate of growth using action matrix Q. -/
structure Action : Prop where
  transpose : Ev (∀ p, (f.Q p).transpose = f.Q p)
  single {x ξ : ℋ (X 4)} :
    f.domain.has x → Ev ((f.g x).inv.bil ξ ξ = 0) → f.K.Bd 1e-6 ξ → f.K.Lo (-1e-6) ξ →
    (∀ η : ℋ (X 4), f.K.Bd (-0.009) (η - ξ) →
      f.K.g.Sym ⊤ f.Q (x, η) (fun _ => f.K.val ^ (1e-5 : ℝ)) (f.K.val ^ (1e-4 : ℝ))) ∧
    Ev (∀ w,
      let V := normalized (qwave f.g 0) (x, ξ)
      f.K.val ^ (-1e-4 : ℝ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (f.Q (x, ξ) *ᵥ w) ∧
      w ⬝ᵥ (fderiv ℝ f.Q (x, ξ) V *ᵥ w) +
        2 * (w ⬝ᵥ (f.Q (x, ξ) *ᵥ (Wave.gen f.P x ξ *ᵥ w))) ≤
        4 * (w ⬝ᵥ (f.Q (x, ξ) *ᵥ w)))

/-- One-scale purification hypotheses. Conclusion: `Clear`. -/
structure Sound : Prop extends f.Scene, f.Geometry, f.Action where
  field_cap : f.domain.Cap f.M f.u
  rhs (i : ι) : f.Source (fun x => f.force x i)

end Frame

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify
