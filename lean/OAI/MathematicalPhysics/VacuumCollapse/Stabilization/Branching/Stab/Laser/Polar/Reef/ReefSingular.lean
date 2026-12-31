module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveJoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabCuspPush
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Calculus
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Through-focus mean equation: singular sources

We use the local LC operator and the singular solver to approximately
invert the linearized wave equation on a polar-axis singularity up to
an error smooth through axis. This is on one chart; the global mean
problem can then have smooth forcing. See [V] K4.2.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

namespace Cove

/-- Linearized mean operator on chart fields. -/
def bar (c : Cove) (u : MeanFn) : MeanFn :=
  fun z ↦ c.mean (u ∘ c.toChart) (c.chart z)

def mill (c : Cove) (z : V 4) : LC SymIx ℝ :=
  (c.lc (c.chart z)).push (j2 c.toChart (c.chart z))

def spall [JointSolver] (c : Cove) (d' d K ε : ℝ) (f : MeanFn) : MeanFn × MeanFn :=
  JointSolver.sing d' d K c.mill ε f

variable {c : Cove} {z : V 4} {t : ℝ}

lemma Core.bar (g : c.Core) (hz : Polar.diamond c.maxT z) {u : MeanFn}
    (hu : ContDiffAt ℝ 2 u z) :
    c.bar u z = (c.mill z).resid (j2 u z) := by
  have hu' : ContDiffAt ℝ 2 u (c.toChart (c.chart z)) := by rwa [g.left_inv hz]
  rw [Cove.bar, mean, j2_comp hu' ((g.loc_cd hz).of_le (by decide)),
      g.left_inv hz, mill, LC.resid_push]

lemma Core.mill_axis (g : c.Core) (ht : |t| < c.maxT) :
    (c.mill (tx t 0)).a = c.psScale (c.chart (tx t 0)) • eta 4 := by
  rw [mill, LC.a_push, g.chart_center ht]
  exact g.chart_psym _ ht

end Cove

namespace Pier

variable {p : Pier} {d d' : ℝ}

lemma Hall.mill (g : p.Hall d) {z : Hy (V 4)} (hz : Ev (diamond d z)) :
    TameAt .base p.c.mill z :=
  (g.chart_jet hz).comp_left (tame_map
    ((g.core.lc (g.chart hz)).prodMk (j2_tame (g.loc_jet hz))) LC.push_cd)

lemma Hall.mill_axis (g : p.Hall d) (t : Hy ℝ) (ht : Ev (|t| < d)) :
    ∃ a : Hy ℝ, 1 ≲ a ∧ Ev ((p.c.mill (tx t 0)).a = a • eta 4) := by
  have hz : Ev (diamond d (tx t 0)) := ht.mono fun ht ↦ by simpa [diamond,rz_tx]
  exact ⟨_, g.core.psScale_lower (g.chart hz),
    (g.shell.and ht).mono fun h ↦ h.1.core.mill_axis (h.2.trans h.1.top)⟩

theorem Core.spall [JointSolver] [JointTheory] (g : p.Core) (h : p.Range d)
    (hd' : 0 < d') (hd : d' < d) {K ε : Hy ℝ} (hK : Huge 0 K)
    (hε : Ev (0 < ε)) (hε' : ε⁻¹ ≲[Budget.subpow 0 K] 1)
    {f : Hy MeanFn} (hf : Axis (Budget.subpow 0 K) d (fun z ↦ rz z ^ 2 • f z)) :
    let u : Hy MeanFn := (p.c.spall d' d K ε f).1
    let w : Hy MeanFn := (p.c.spall d' d K ε f).2
    Axis (Budget.subpow 0 K) d' u ∧
    (∀ z : Hy (V 4), Ev (diamond d' z) → TameAt (Budget.subpow 0 K) w z) ∧
    Ev (∀ z, punct d' z → p.c.bar u z = f z + w z) ∧
    Ev (∀ z, diamond d' z →
      (ε ≤ rz z → u z = 0) ∧
      ((∀ᶠ q in 𝓝 (tx (z 0) 0), punct d q → q 0 < z 0 → f q = 0) → u z = 0)) := by
  have gp : p.Hall d := ⟨g,h⟩
  obtain ⟨a,t,r,s⟩ := JointTheory.solve_sing hd' hd hK
    (fun _ ↦ gp.mill) gp.mill_axis hε hε' hf
  refine ⟨a,t,?_,s⟩
  filter_upwards [gp.shell,a.smooth,r] with i g sm r z hz
  exact (g.core.bar (g.dia (hz.1.mono hd.le)) ((sm z hz).of_le (by decide))).trans (r z hz)

end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
