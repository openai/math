module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.QA

/-!
# Peeling profiles

Conclusion of the abstract peeling theorem (`Spec`).
Plus a criterion for the quasianalyticity part (`QAEndSpec`).
See `Peeling`, `Quasi` respectively.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Real ContDiff

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

open Symp

variable {M Z : Type}
variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (P : Problem M Z)

/-- Equivariance and regularity of a family of canonical transformations, as a germ. -/
structure Canonical (l : Filter (Point M Z)) (f : Point M Z → Point M Z) : Prop where
  tendsto : Tendsto f l l
  params (x) : (f x).1 = x.1
  energy : ∀ᶠ x in l, (f x).h = x.h
  smooth : ∀ᶠ x in l, ContDiffAt ℝ ∞ f x
  preserves : ∀ᶠ x in l, Preserves P.Ω P.Ω (fderiv ℝ (fun u => (f (x.1,u)).2) x.2)
  periodic : ∀ᶠ x in l, ∀ (n : ℤ) (b : ℝ), f (x.add (2*π*n) b) = (f x).add (2*π*n) b
  sym : ∀ᶠ x in l, ∀ g ∈ P.sym, f (x.mapZ g) = (f x).mapZ g
  conserved : ∀ᶠ x in l, ∀ J ∈ P.conserved, J (f x).z = J x.z

/-- Inverse (as germs). -/
structure Inverse {E : Type} (l : Filter E) (f g : E → E) : Prop where
  tendsto : Tendsto g l l
  left : ∀ᶠ x in l, g (f x) = x
  right : ∀ᶠ x in l, f (g x) = x

/-- The special kind of relabeling of endpoint data: `p` here stands for limiting speed.
At fixed actions it acts on `z` by a canonical transformation independent of angles and adds
shifts to phase and clock. -/
structure Relabeling (f : Point M Z → Point M Z) : Prop extends Canonical P P.near f where
  zero : ∀ᶠ x in P.near, x.p = 0 → f x = x
  action : ∀ᶠ x in P.near, (f x).L = x.L
  equivariant : ∀ᶠ x in P.near, ∀ a b, f (x.add a b) = (f x).add a b

/-- A single two-sided peeling chart, in fact given for all sufficiently small (outgoing)
cuts, for the Hamiltonian with regular part `R`. Fix a sufficiently small `p > 0`: as a
function of parameters and labels, `C` gives a smooth map to that cut's oscillator
coordinates, symplectic with the clock, covering a patch of the seam (the parabolic locus).
`gap = 0` labels parabolic points. The phase is based on subtraction from p = +∞ rather than
a finite cut; so the phase shear has no regular term.

The whole `p`-parameterized profile makes precise what such patches have to do with trajectories,
including coverage: all oscillator data near the pole, D positive and scaled coordinates
bounded as specified in `good`, fall under this description. `C` with labels, clock and
parameters fixed follows an actual oscillator trajectory starting either at a turn
(positive gap) or at infinity. At the turn the transition to the incoming chart is explicit,
yielding W's wind formula exactly with this choice of peeling.
-/
structure Profile (R : Point M Z → ℝ) where
  /-- Input labels at a given cut, output oscillator coordinates. -/
  C : Point M Z → Point M Z
  invC : Point M Z → Point M Z
  canonical : Canonical P P.good C
  inverse : Inverse P.good C invC
  comparable : ∀ᶠ x in P.good, P.D (C x) ≤ 2 * P.D x ∧ P.D x ≤ 2 * P.D (C x)
  D_close : ∀ᶠ x in P.good, |P.D (C x) - P.D x| ≤ √(P.D x) ^ 3
  solves : ∀ᶠ x in P.good,
    HasDerivAt (fun s => (C (x.atP s)).2) (P.field (P.full R) (C x)) x.p
  turn : ∀ᶠ x in P.good, x.p = 0 → C (P.rev (P.shear x)) = P.rev (C x)
  toEnd : Point M Z → Point M Z
  fromEnd : Point M Z → Point M Z
  toEnd_spec : Relabeling P toEnd
  fromEnd_spec : Relabeling P fromEnd
  end_inverse : Inverse P.near toEnd fromEnd
  escape : ∀ᶠ x in P.near, 0 ≤ x.p → P.D x = 0 →
    Tendsto (fun s => (C (x.atP s)).z) (𝓝[>] x.p) (𝓝 (toEnd x).z) ∧
    Tendsto (fun s => (C (x.atP s)).L) (𝓝[>] x.p) (𝓝 x.L) ∧
    Tendsto (fun s => (C (x.atP s)).θ) (𝓝[>] x.p) atTop ∧
    Tendsto (fun s => (C (x.atP s)).t) (𝓝[>] x.p) atTop

/-- State on a cut, using escaping labels (so that endpoint angular coordinates are the
input angular coordinates). -/
def Profile.endChart {P : Problem M Z} {R : Point M Z → ℝ}
    (C : Profile P R) (p : ℝ) (x : ℝ × EndAux M Z) : State Z :=
  (C.C ((C.fromEnd (P.endPoint x.1 x.1 x.2)).atP p)).2.1

/-- Sectorial quasianalyticity of the escaping chart (endpoint-label convention). -/
def Profile.Quasi {P : Problem M Z} {R : Point M Z → ℝ} (C : Profile P R) : Prop :=
  ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ φ : ℝ, QA 3 (C.endChart p) (P.endBase φ)

/-- Abstract peeling theorem (interface).

Compared to Proposition Wcharts, we arrange for a single two-sided chart smooth to *all*
orders rather than a family depending on an order of truncation; in return we don't ask for
analyticity on the returning side, or of the relabeling.
-/
def Spec : Prop :=
  ∀ {M Z : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (P : Problem M Z) (R : Point M Z → ℝ),
    Regular P R → ∃ C : Profile P R, C.Quasi

end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

/-!
## Sectorial quasianalyticity for the escaping chart: interface

Regard the chart in W *after finite preliminary averaging*. Analytic changes
at the cut, such as undoing that preliminary averaging, preserve `QA`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

/-- A real trajectory in the preliminary coordinates, with the asymptotics needed
to identify it. `w` is speed, `a` contains all the other prescribed data; `c` the cut.
Phase `u` can have any reference, as long as its value at the cut is analytic in the data. -/
def Escaping {M Z : Type}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : Problem M Z) (R : Point M Z → ℝ) (c w : ℝ) (a : EndAux M Z)
    (f : ℝ → Point M Z) (u : ℝ → ℝ) : Prop :=
  let x := P.endPoint w w a
  (∀ p ∈ Ioc w c, (f p).1 = (x.m, p) ∧ (f p).h = x.h ∧
    HasDerivAt (fun s => (f s).2) (P.field (P.full R) (f p)) p ∧
    HasDerivAt u (-P.κ x.m * P.freq x.m x.L / P.D (x.atP p) ^ 2) p) ∧
  Tendsto (fun p => (f p).z) (𝓝[>] w) (𝓝 x.z) ∧
  Tendsto (fun p => (f p).θ - u p) (𝓝[>] w) (𝓝 x.θ) ∧
  Tendsto (fun p => ((f p).L - x.L) / P.D (x.atP p) ^ 4) (𝓝[>] w) (𝓝 0)

/-- Quasianalyticity criterion. -/
def QAEndSpec : Prop :=
  ∀ {M Z : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (P : Problem M Z) (R : Point M Z → ℝ),
    Averaged P 10 R → ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (φ : ℝ)
      (f : ℝ × EndAux M Z → ℝ → Point M Z) (u : ℝ × EndAux M Z → ℝ → ℝ),
      AnalyticAt ℝ (fun t => u t c) (0, P.endBase φ) →
      (∀ᶠ t in qaNhds (P.endBase φ), Escaping P R c t.1 t.2 (f t) (u t)) →
      QA 3 (fun t => (f t c).2.1) (P.endBase φ)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel
