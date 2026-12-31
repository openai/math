module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

/-!
# Periodic deformation [V F5]

**Grid.** Choose finitely many controls in the profile and a finite
dimensional readout of the seam augmented state and control parameters.
It's a good set of coordinates if it kills the kernel of the linearized
correction problem. Index zero will ensure invertibility then
(assuming the host hypotheses).

**Branch.** The knobs solve the periodic problem imposing the
requested readout. Uniqueness is local (path and knob), up to twin
(so run extensions arbitrary, as long as eligibility is maintained).

External profile changes, and (less importantly) as many prescribed
readout coordinates as there are knobs, give the model space. There are
also inputs to vary rates or force; rates may have to be kept fixed for
geometric reasons. No parameter scale is needed: one uses a single norm
for the inputs.

**Near candidates.** We isolate the convergence notion used in
continuation (in particular we may keep a branch with a known grid, or
retry at nearby solutions with a new grid).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter Topology
open Source (Config)

/-- Grid of controls and observations. -/
structure Grid (c : Config) (n : ℕ) where
  knob : X n →ₗ[ℝ] Source.Profile
  observe : RealSpace c (work c) × X n →L[ℝ] X n

namespace Grid

variable {c : Config} {n : ℕ} (g : Grid c n)

def empty (c : Config) : Grid c 0 := ⟨0, 0⟩

def control (z : X n) : Feed ℝ := .ofProfile (g.knob z)

def read (v : State c) (z : X n) := g.observe (v.realBundle (work c), z)

/-- Homogeneous seam test. -/
structure Works (p : Play c) : Prop where
  valid (z) : Source.Valid (g.knob z)
  inj (z v) : v.Has (work c) → v.Real → p.stepR (g.control z) v = v →
    g.read v z = 0 → v = 0 ∧ z = 0

/-- Trial solution; inputs `h` (external variation) and `y` (desired
readout change), outputs `z` (knob positions) and `q` (play). The readout
is only intended when the state increment has `work` regularity; in our
use near a host this will follow by automatic upgrade. -/
structure Trial (p : Play c) (h : Feed ℝ) (y z : X n) (q : Play c) : Prop where
  stage : q.toStage = p.toStage
  feed : q.feed = p.feed + h + g.control z
  candidate : q.Candidate
  read : g.read (q.state 0 - p.state 0) z = y

end Grid

variable {c : Config} {n : ℕ}

/-- Branch parameters for fixed support. -/
abbrev Param (p : Play c) (n : ℕ) (B : Set (X 3)) := Dose c B p.L × X n

/-- A local branch. Only continuity at center is specified; given a host
and grid as in the theorems (`BranchAPI`) one gets more regularity locally. -/
structure Branch (p : Play c) (g : Grid c n) (move : Bool) (B : Set (X 3)) where
  knob : Param p n B → X n
  play : Param p n B → Play c
  origin : knob 0 = 0 ∧ play 0 = p
  trial : ∀ᶠ d in 𝓝 0, g.Trial p (d.1.send move) d.2 (knob d) (play d)
  cont_knob : ContinuousAt knob 0
  cont : ContinuousAt (fun d => (play d).monitor p.toStage) 0

/-- Continuation convergence. -/
structure Near (p : Play c) (q : ℋ (Play c)) : Prop where
  stage : Ev (q.toStage = p.toStage)
  candidate : Ev q.Candidate
  path : Cv (p.delta q) 0
  speed : p.CanTune ∨ Ev (q.rates = p.rates)
  profile : Ev (Source.Valid q.profile)
  feed : ∃ (B : Set (X 3)) (r : ℋ ℝ), Box B ∧ Cv r 0 ∧
    Ev (Feed.Bound c B (forceReg c) r (q.feed - p.feed))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
