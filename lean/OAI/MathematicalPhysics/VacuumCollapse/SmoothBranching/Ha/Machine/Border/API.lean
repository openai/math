module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.Border.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacLabel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.Border

open Stabilization

/-!
# Periodic bordered solver, uniform estimate

For a stationary machine whose essential spectrum is controlled strictly inside
the unit circle by its high-frequency condition `Cold`, a trivial kernel for
a square bordering of the period problem implies surjectivity. Moreover we have
a uniform estimate even when the machine varies (the border can stay fixed).
Used both in constructing the bifurcation point and in making branches there.

Setting for the uniformity is that of the almanac: reference machine `Established`
and variations `Similar`. Fixed chamber.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Ha Stabilization.Branching.Ha.Machine

open SmoothBranching.Ground Stabilization.Branching.Ground Set SmoothBranching.Ultra Stabilization.Branching.Ultra

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

class API : Prop where
  persist {I : Type} [Fintype I] [DecidableEq I]
      {l : Machine I} {c : Shop} {P r s : ℝ} {d : ℕ}
      {B : Border I d} {v : Hy (Machine I)}
      (hn : B.NoKernel l c P s) (hB : B.Regular c P s)
      (href : l.Established P r) (hfit : l.Fit c) (hp : c.Periodic P)
      (hs : 32 ≤ s) (hr : s ≤ r + 1)
      (hc : l.Cold c P s 0)
      (hv : l.Similar r v) (hvfit : Ev (v.Fit c)) (hvp : Ev (v.Periodic P)) :
    ∃ C : ℝ, Ev (B.Works v c P s C)

namespace NoKernel

export API (persist)
end NoKernel

variable {I : Type} [Fintype I] [DecidableEq I]
  {l : Machine I} {c : Shop} {P r s : ℝ} {d : ℕ} {B : Border I d}

theorem NoKernel.works [API]
    (hn : B.NoKernel l c P s) (hB : B.Regular c P s)
    (href : l.Established P r) (hfit : l.Fit c) (hp : c.Periodic P)
    (hs : 32 ≤ s) (hr : s ≤ r + 1) (hc : l.Cold c P s 0) :
    ∃ C : ℝ, B.Works l c P s C := by
  obtain ⟨C,hC⟩ := hn.persist hB href hfit hp hs hr hc href.similar
    (.of_forall hfit) (.of_forall href.period)
  exact ⟨C, hC.exists.choose_spec⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.Border
