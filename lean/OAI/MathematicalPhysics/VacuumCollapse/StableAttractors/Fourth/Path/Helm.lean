module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Clear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Sound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunStep

/-!
# Geometric path problem, interface to field estimates

Given an initial clearance, choose parameters and a stopping rule to
use with essentially any launch center and start seam atom of the
requested maximum frequency. These include a lower angle margin and a
step length prepared in that order; thus the analytic splice theorem
can be applied.

For the interior solver one can stop at any point sufficiently away
from the target set: terminal currents then vanish there (we do not try
to solve outside the set). More delicately, one must also stop for the
"core," only reachable at the detachment gate with an angle margin.

The reach specification on frequencies/geometry has two cases:
redshift by the full time, or a held frequency (in powers), with
bounded duration and entry/peel tests. This is sharp enough for loss
accounting because the redshift pays for growth at nominal order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path

set_option autoImplicit false
@[expose] public section
noncomputable section

open Run
open Scan (Node)
open Ep (K)

/-- Shared clock, step and spill ceilings, core scale and continuation test. -/
structure Helm where
  c : Clock
  steps : ℋ ℕ
  spills : ℕ
  r : ℋ ℝ
  accept : ℋ (Node → Prop)

variable [Epoch]

abbrev R := Region.interior

def Center (δ : ℋ ℝ) (y : ℋ (X 4)) : Prop :=
  Ev (y ∈ Ep.wedge 25 ∧ Ep.avoids Ep.haze δ y)

namespace Helm

variable (h : Helm) {k : Shape}

def input [Cur] (a : Atom R k) : Input R k :=
  ⟨a, h.accept, h.steps, h.spills⟩

def reach [Cur] : Run.Reach := stepReach h.c R

/-- Admissible launch. -/
def Seed (δ : ℋ ℝ) (x : ℝ) (a : ℋ (Atom R k)) : Prop :=
  (∃ y : ℋ (X 4), Center δ y ∧ Ev (dist a.pt y ≤ √h.c.d)) ∧
    Ev (a.Start ∧ K.val ^ R.base ≤ a.M ∧ a.M ≤ K.val ^ x)

/-- Terminal conditions used to handle stop currents. -/
def End [Cur] (p : Point) : Prop :=
  h.spills ≤ p.l ∨
  p.node.freq ≤ K.val ^ (0.9 * R.base) ∨
  Drop.Gate h.r p.node ∨
  ∀ x ∈ Ep.wedge 25, h.c.d ≤ dist x p.node.pt

/-- Extra information on a long peel. A ball about the endpoint can
meet the clear test locus away from bend neighborhoods only if this
node is clear for the splice theorem. -/
structure Peels (u : ℋ Node) : Prop where
  pose : Ep.PeelRay 1.025 u
  zone (x : ℋ (X 4)) : Ev (dist x u.pt ≤ √h.c.d) → Ev (x ∈ Ep.work 20) →
    Ep.PeelZone Ep.bendRadius x
  away (x : ℋ (X 4)) : Ev (dist x u.pt ≤ 2 * √h.c.d) →
    ¬ Ep.NearAny Ep.bendRadius x →
    Ev (Away R.rulings (h.c.d ^ (0.2 : ℝ)) u.pt)

structure Holds (u v : ℋ Node) (m m' T : ℝ) : Prop where
  high : 1.0558 * Ep.a ≤ m
  freq : m' = m
  limit : T ≤ 2.06 * Ep.b
  entry (d : ℝ) : d * Ep.b < T → Ep.EntryRay d u
  peel : 1.04 * Ep.b < T → h.Peels v
  notGate : ¬ Ev (Drop.Gate h.r v)

/-- Geometry guarantees for a single launch.
In the frequency test, `m`, `m'` are initial and final
frequency exponents; `T` duration in log K units. -/
structure Report (x : ℝ) (a : ℋ (Atom R k)) : Prop where
  valid : Input.Valid h.c h.reach x (h.input a)
  exit : Ev (∀ p, (h.input a).Reaches h.c.d h.reach p →
    (¬ (h.input a).Can p → h.End p) ∧
    (Drop.Gate h.r p.node → h.r ^ 5 ≤ p.node.t - a.s))
  time (p : ℋ Point) : Ev ((h.input a).Reaches h.c.d h.reach p) →
    Ev (a.s ≤ p.node.t) ∧ ∃ T, K.Mag T (Real.exp (p.node.t - a.s))
  frequency (p : ℋ Point) {m m' T : ℝ} :
    Ev ((h.input a).Reaches h.c.d h.reach p) →
    K.Mag m a.M → K.Mag m' p.node.freq → K.Mag T (Real.exp (p.node.t - a.s)) →
    0 ≤ T ∧ (m' - m ≤ -Ep.κ * T ∨ h.Holds a.node p.node m m' T)

/-- Guidance for any admissible launch of clearance `δ`
and frequency ceiling exponent `x`. -/
structure Guides (δ : ℋ ℝ) (x : ℝ) : Prop where
  good : h.c.Good R
  length (c : ℝ) : K.Modt (Real.exp (c * (h.steps * (3*h.c.d/2))))
  safe {y : ℋ (X 4)} : Center δ y → Ev (R.safeAt h.c.δ y)
  clear {y : ℋ (X 4)} : Center δ y →
    Ev (Away R.rulings (3 * √h.c.d) y)
  report {k : Shape} {a : ℋ (Atom R k)} :
    h.Seed δ x a → h.Report x a

end Helm

/-- Construct a helm; also request core scale at most `r` and spill ceiling
at least `n`. -/
def Routing : Prop :=
  ∀ (δ r : ℋ ℝ), Margin δ → Margin r →
    ∀ (x : ℝ) (n : ℕ), ∃ h : Helm, h.Guides δ x ∧ Margin h.r ∧ Ev (h.r ≤ r) ∧ n ≤ h.spills

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path
