module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Slot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Defs

/-!
# Momentum and spin at addresses (Hb3.3, Hb6.4)

* `Address.loaded` gives the phase-space point **with** the frequency
  (as opposed to just the projective direction) determined by the phase.
  This doesn't require that the address be visible.
* `Address.screen` gives the transport of a frame from the seam.
  The seam frame uses the gauge from the chart: in box coordinates
  the one-step rotation on each wing depends only on `a`.
* `Cell.decode` tries to recover an address, with specified seam,
  from its direction.
* `SkillAPI` is the construction contract including spin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open Bichar hiding Phase
open scoped ContDiff Matrix.Norms.Elementwise

def Address.u (a : Address) (s : End) : BP :=
  wing s a.x.2.1 a.x.2.2

namespace Cell

/-- Longitudinal factor for the tautological form. -/
def pitch (c : Cell) (u : BP) : ℝ :=
  taut (c.dir u) (fderiv ℝ c.dir u longitudinal)

/-- Corresponding frequency for a clock phase. -/
def load (c : Cell) (p : ℝ) (s : End) (D : ℝ) (u : BP) : ℝ :=
  p * deriv (c.chart.clock s D) u.1.1 / c.pitch u

def seamFrame (c : Cell) (g : Met) (t : ℝ) (u : BP) : Spin.Pair :=
  Spin.rot (Spin.std c.face.1 (g (tx t (c.dir u).1)) (c.dir u).2)
    (Spin.cis (c.chart.gauge u))

/-- Spin implementation. A rotation in box gauges. -/
def Spins (c : Cell) (p : ℝ) (g : Met) : Prop :=
  ∀ u, ‖u‖ ≤ c.win.r →
    Spin.moved g 0 (c.dir u) p (c.seamFrame g 0 u) =
      Spin.rot (c.seamFrame g p (c.chart.step u))
        (Spin.cis (c.chart.spin (c.datum p g) u))

def decode (c : Cell) (p : ℝ) (g : Met) (s : End) (i : ℤ) (t : ℝ) (y : Bichar.Phase) :
    Address :=
  let u := c.coords (pRay g t y (i * p))
  ⟨i, t, u.1.1, side s u⟩

end Cell

namespace Address

def loaded (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) (D : ℝ) : Bichar.Phase :=
  rescale (c.load p s D (a.u s)) (ray g (a.i * p) (a.start c s) a.x.1)

def momentum (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) (D : ℝ) : V 3 :=
  (a.loaded c p g s D).2

def screen (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) : Spin.Pair :=
  Spin.moved g (a.i * p) (a.start c s) a.x.1 (c.seamFrame g (a.i * p) (a.u s))

def shift (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) (j : ℤ) : Address :=
  c.decode p g s j a.x.1 (a.direction c p g s)

end Address

def Setting.Spun (b : Setting) (p : ℝ) : Prop :=
  ∀ {g}, b.pass g → (b.cell g).Spins p g

class SkillAPI [Skill] : Prop where
  /-- Construct in a prescribed neighborhood. `V` can be `univ` if not needed.
  Construction includes the advice (skill) for efficient computation. -/
  build (n : ℕ) {p : ℝ} {g : Met} {e : Bichar.Phase} {b : Block × Block}
      {tests : Set (Block × Block)} {U : Set (V 4)} {V : Set Bichar.Phase}
      (h : AtBridge p g e b)
      (tests_ok : b ∈ interior tests)
      (reg : Through g {z | ContDiffAt ℝ 60 g z} 0 e p)
      (small : Through g (interior U) 0 e p)
      (near : V ∈ 𝓝 e) :
    ∃ s : Setting, s.Works n p ∧ s.Spun p ∧ Skill.ready s p ∧
      s.win.tests = tests ∧ s.keep ⊆ U ∧
      (∀ g' : Met, s.pass g' → ∀ u, ‖u‖ ≤ s.win.outer → (s.cell g').dir u ∈ V) ∧
      s.pass g ∧ (s.cell g).dir 0 = e ∧ (s.chart g).d = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
