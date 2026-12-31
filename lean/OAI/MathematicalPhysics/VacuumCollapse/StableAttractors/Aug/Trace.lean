module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Input

/-!
# Topology of paths

Compare aligned slots and metric components directly on spacetime
slabs, through a high finite differentiability order. For periodic
solutions we may use all times instead.

A feature is that **we need not monitor seams** to recognize a solution
on the branch. We only require closeness of plays
in this comparatively low path norm (besides input/knob conditions),
not any prior bounds on remainder data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set
open Source (Config)

/-- Topology for continuation: monitor through this number of derivatives. -/
def watch (c : Config) := 65 * c.r / 100

/-- Aligned path data through k derivatives. -/
abbrev Record (c : Config) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Stage) (I : Set ℝ) (k : ℕ) : Type :=
  CKSpace k (s.slab I) (ER.Ten E) × CKSpace k I (Desk c E)

variable {c : Config}

def Record.pack {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Stage) (I : Set ℝ) (k : ℕ) (g : Tensor E) (z : ℝ → Desk c E) :
    Record c E s I k :=
  Classical.epsilon fun r => EqOn r.1.val g (s.slab I) ∧ EqOn r.2.val z I

namespace Play

variable (p : Play c)

/-- Eligible solution (no tests on the inputs or settings beyond
what is built into `Solves`, and no transport hypothesis). -/
structure Candidate : Prop where
  solves : p.Solves
  data : p.HasData (c.r + 1) 0

/-- Equality of plays up to extensions. -/
structure Twin (q : Play c) : Prop where
  stage : p.toStage = q.toStage
  feed : p.feed = q.feed
  same : p.Same univ p.path q.path

/-- Record with independently specified stage, for comparison. -/
def trace (s : Stage) (I : Set ℝ) (k : ℕ) : Record c ℝ s I k :=
  .pack s I k p.G p.slots

/-- Linearized record. -/
def linTrace (s : Stage) (I : Set ℝ) (k : ℕ) (x : Run c ℝ) : Record c ℝ s I k :=
  .pack s I k (p.linG x) x.slots

/-- Linearized record in the complex case: store both parts explicitly. -/
def linTraceC (s : Stage) (I : Set ℝ) (k : ℕ) (x : Run c ℂ) :=
  (p.linTrace s I k x.re, p.linTrace s I k x.im)

/-- Full-time record through watch order. -/
def monitor (s : Stage) := p.trace s univ (watch c)

/-- Distance for branch uniqueness (path component only, assumes same
stage). -/
def delta (q : Play c) := dist (p.monitor p.toStage) (q.monitor p.toStage)

end Play

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
