module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WKB
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Trig
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK

/-!
# Key: fixed geometry, edge convention and transport operators

See Hl. We do an interior expansion at each interaction and an exterior
expansion on the complement of holes. These are coupled on fixed open
overlaps (edges). Here we set up the coordinates for those edges.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter
open scoped Topology ContDiff

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

set_option genInjectivity false
set_option genSizeOf false

open Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ SmoothBranching.Stab.Laser.Ray SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

abbrev MeanFn := V 4 → Ten ℝ
abbrev PhaseFn := V 4 → ℝ
abbrev WaveFn := V 4 × ℝ → Ten ℝ

/-- One-frame view of WKB data, used to compare cells at an edge. -/
abbrev View := MeanFn × PhaseFn × WaveFn

/-- Background shared by the exterior and interior expansions. -/
structure Key where
  count : ℕ
  fleet : Fleet count
  zone : Set (V 4)
  base : MeanFn
  param : V 4 → Reduced.Param
  «ω» : Scale

namespace Key

variable (K : Key)

def state (x : V 4) : Reduced.Param × Jet2 (Ten ℝ) :=
  (K.param x, j2 K.base x)

/-- Low background hypotheses on the open wedge. -/
structure Core : Prop where
  geometry : K.fleet.Core K.zone
  metric {x} : x ∈ K.zone → K.fleet.g x = Reduced.decode (K.base x)
  base_good {x} : x ∈ K.zone → Reduced.Good (K.base x)
  base_cd {x} : x ∈ K.zone → ContDiffAt ℝ ∞ K.base x
  dell {x} : x ∈ K.zone → (K.param x).2.1.1 = Pi.single 0 (-2)
  param_cd {x} : x ∈ K.zone → ContDiffAt ℝ ∞ K.param x
  wave {x} : x ∈ K.zone → Reduced.form.resid (K.state x) = 0

/-- Linearized operator on the background with parameters frozen. -/
def lc (x : V 4) : LC SymIx ℝ :=
  Reduced.form.lin (K.state x)

/-- Mean linearization. -/
def L (g : MeanFn) (x : V 4) : Ten ℝ :=
  (K.lc x).resid (j2 g x)

/-- Phase transport. Our eikonal sign is positive `ξᵀ a ξ`. -/
def D (φ ψ : PhaseFn) (x : V 4) : ℝ :=
  -((K.lc x).vec (grad φ x) ⬝ᵥ grad ψ x)

/-- Phase source from a mean change. -/
def h (φ : PhaseFn) (g : MeanFn) (x : V 4) : ℝ :=
  symb (fderiv ℝ Reduced.psym (K.base x) (g x)) (grad φ x)

/-- Amplitude transport (on the theta derivative). -/
def W (φ : PhaseFn) (B : WaveFn) (z : V 4 × ℝ) : Ten ℝ :=
  (K.lc z.1).transport (jCov φ z.1) (jFast B z).2.1

/-- Admissible interior diamond size in edge sessions. -/
def Range (T : ℝ) : Prop :=
  8*K.fleet.L ≤ T ∧ T < 15*K.fleet.L

variable (i : Fin K.count)

def overlap (T : ℝ) : Set (V 4) :=
  K.fleet.diamond i T ∩ K.fleet.exterior

def lane (s : Half) (w : ℝ) : Set (V 4) :=
  {x | ∃ l, K.fleet.On i s l x ∧ K.fleet.size l < w}

/-- Phase aperture: the two lanes where we compare phases. -/
def aperture (T : ℝ) : Set (V 4) :=
  {x | x ∈ K.overlap i T ∧ ∃ s, x ∈ K.lane i s 10}

open Classical in
/-- The two-lane phase obtained from one phase per side.
Only used on the aperture. -/
def combine (ψb ψo : PhaseFn) (x : V 4) : ℝ :=
  if x ∈ K.lane i .out 10 then ψo x else ψb x

end Key

/-! ## Jobs and roles -/

inductive Kind
  | nonlinear
  | nil
  | control
  | pin
deriving DecidableEq

def Kind.start : Kind → ℕ
  | .nonlinear => 1
  | .nil => 2
  | .control => 4
  | .pin => 4

/-- One real channel used on edges (possibly one of a pair).
`gain` is the amplitude, sometimes called h.
`force` is zero for nonlinear and nil roles.
`column` gives the mean drive at order two; unnecessary
in control or pin roles. -/
structure Role where
  kind : Kind
  gain : Hy ℝ
  force : Hy MeanFn
  column : Hy MeanFn

/-! ## Message predicates -/

section

variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Jet budget with, additionally, regularity and finiteness
(no aim at uniform constants) to all orders internally. -/
structure BoundedOn (β : Budget) (U : Set X) (f : Hy (X → Y)) : Prop where
  jet (x : Hy X) : Ev (x ∈ U) → AllJetAt β 1 f x
  smooth : Ev (∀ x ∈ U, ContDiffAt ℝ ∞ f x)
  bounded : Ev (∀ k : ℕ, ∃ C : ℝ, ∀ x ∈ U, jnorm k f x ≤ C)

end

namespace Key

variable (K : Key) (i : Fin K.count)

/-- A smooth through-node forcing offered to the exterior. -/
structure SendF (T : ℝ) (n : ℕ) (S : Hy View) (f : Hy MeanFn) : Prop where
  regular : BoundedOn K.ω.sub (K.fleet.diamond i T) f
  slim : n = 2 → BoundedOn K.ω.slim (K.fleet.diamond i T) f
  edge : Ev (∀ x ∈ K.overlap i T, f x = -S.1 x)

/-- Free (non-pinned) case: through-node solution returned by the exterior. -/
structure SendG (T : ℝ) (n : ℕ) (r : Role) (f g : Hy MeanFn) : Prop where
  regular : BoundedOn K.ω.sub (K.fleet.diamond i (15 * K.fleet.L)) g
  slim : n = 2 → BoundedOn K.ω.slim (K.fleet.diamond i (15 * K.fleet.L)) (g - K.ω.L • r.column)
  eqn : Ev (∀ x ∈ K.fleet.diamond i T, K.L g x = f x)

/-- Regular phase change on one side. -/
structure PhaseAt (T : ℝ) (S : Hy View) (s : Half) (g : Hy MeanFn) (ψ : Hy PhaseFn) : Prop where
  regular : BoundedOn K.ω.sub (K.overlap i T ∩ K.lane i s 12) ψ
  eqn : Ev (∀ x ∈ K.overlap i T ∩ K.lane i s 10,
    K.D K.fleet.phase ψ x + K.h K.fleet.phase g x = -S.2.1 x)

/-- Regular oscillatory wave on one side. The last field says that a
point carrying nonzero amplitude must have infinitesimal lane label. -/
structure WaveAt (T : ℝ) (n : ℕ) (β : Budget) (s : Half) (B : Hy WaveFn) : Prop where
  regular : BoundedOn β {z | z.1 ∈ K.overlap i T} B
  musical : ∃ m : ℕ, Ev (∀ x ∈ K.overlap i T, Musical m n (fun t => B (x,t)))
  support (z : Hy (V 4 × ℝ)) : Ev (z.1 ∈ K.overlap i T) → Ev (B z ≠ 0) →
    ∃ l : Hy Label, Near (𝓝 0) l ∧ Ev (K.fleet.On i s l z.1)

/-- Oscillatory wave change solving the inhomogeneous transport. -/
structure WaveDriven (T : ℝ) (n : ℕ) (S : Hy View) (s : Half) (B : Hy WaveFn) : Prop where
  reg : K.WaveAt i T n K.ω.sub s B
  eqn : Ev (∀ z : V 4 × ℝ, z.1 ∈ K.overlap i T ∩ K.lane i s 10 →
    K.W K.fleet.phase B z = -S.2.2 z)

/-- Outgoing wave change solving homogeneous transport. -/
structure WaveFree (T : ℝ) (n : ℕ) (B : Hy WaveFn) : Prop where
  reg : K.WaveAt i T n K.ω.sub .out B
  eqn : Ev (∀ z : V 4 × ℝ, z.1 ∈ K.overlap i T ∩ K.lane i .out 10 →
    K.W K.fleet.phase B z = 0)

end Key

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK
