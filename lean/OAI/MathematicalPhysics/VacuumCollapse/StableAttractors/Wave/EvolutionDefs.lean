module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTime

/-!
# Closed-space wave evolution

Reference [V], A5.1–2. True and para refactor as bounded perturbations of
one another at admissible levels common to both modes.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Torus Set

/-- True or para wave. Use fixed para prescription on the interval. -/
inductive Mode
  | raw
  | para (c : ConeCover 3) (b : ℕ)

def Mode.mul : Mode → D 3 → D 3 → D 3
  | .raw => mulD
  | .para c b => Torus.para c b

/-- Mode cost. -/
def Mode.cost (m : Mode) (n : ℕ) : ℝ :=
  match m with
  | .raw => 1
  | .para c b => c.cost n * 2 ^ b

/-- Sampling compatibility on a domain. -/
def Mode.Local (m : Mode) (d : Set (X 3)) : Prop :=
  match m with
  | .raw => True
  | .para c _ => c.Samples d d

variable {ι : Type} [Fintype ι]

/-- Acceleration on a fixed slice. -/
def Mode.acc (m : Mode) (a : X 3 → Coeff ι) (u : State ι) (i : ι) : D 3 :=
  (∑ j, ∑ k, m.mul (fcr fun x => (a x).p.c j k) (dp j (dp k (u.1 i)))) +
  (2 : ℂ) • (∑ j, m.mul (fcr fun x => (a x).p.d j) (dp j (u.2 i))) +
  ∑ k, ∑ j, m.mul (fcr fun x => (a x).low k i j) (u.jet k j)

namespace LinearEq

/-- Quantitative coefficient hypotheses for evolution at level s. N is the high
norm bound (ignored for para), M the low bound. Time intervals assumed compact. -/
structure Bounds (a : LinearEq ι) (m : Mode) (I : Set ℝ) (s M N : ℝ) : Prop where
  interval : OrdConnected I
  compact : IsCompact I
  low : a.Low I M
  nonneg : 0 ≤ N
  level : m = .raw → -1 ≤ s
  high : m = .raw → ∀ t ∈ I, Torus.Bd (s - 1) (slice a t) N

/-- Qualitative coefficient hypotheses. -/
def Valid (a : LinearEq ι) (m : Mode) (I : Set ℝ) (s : ℝ) : Prop :=
  ∃ M N, a.Bounds m I s M N

/-- Wave generator. -/
def gen (a : LinearEq ι) (m : Mode) (t : ℝ) (u : State ι) : State ι :=
  (u.2, m.acc (slice a t) u)

/-- Closed-space equation, with traces. -/
def Solves (a : LinearEq ι) (m : Mode) (I : Set ℝ) (u f : ℝ → State ι) : Prop :=
  (Y ι).Prim u (fun t => a.gen m t (u t) + f t) I

/-- Homogeneous evolution: `U t r` evolves from r to t. -/
def U (a : LinearEq ι) (m : Mode) (t r : ℝ) (x : State ι) : State ι :=
  Classical.epsilon fun y => ∃ (s : ℝ), a.Valid m (uIcc r t) s ∧ ∃ u,
    (Y ι).ContOn s u (uIcc r t) ∧ u r = x ∧ u t = y ∧ a.Solves m (uIcc r t) u 0

/-- Duhamel formula. -/
def run (a : LinearEq ι) (m : Mode) (r : ℝ) (x : State ι) (f : ℝ → State ι)
    (t : ℝ) : State ι :=
  a.U m t r x + (Y ι).intv r t (fun p => a.U m t p (f p))

end LinearEq

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
