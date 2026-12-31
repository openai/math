module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIEvolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APILens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIRun

/-!
# The AF prelude to core propagation

Preparation for propagation with a trial (ADd). All here standard,
before actual perturbation.

Use a given AF box (quiet past, regular window or fold). Prepare a
model on a possibly smaller domain. Include:

* the bend convention, compatible through the joint to scri,
* a retarded-time window for the target (with margins),
* the identification of news, on this window, in compact calibration,
* the reference ray or horizon features for quiet or fold.

The smaller domain allows a strictly spacelike final boundary even
in the fold case. The horizon section and cut still fit with room.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Cartan
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Direct

structure Portfolio (T : Trial) (k : ℕ∞ω) (M : Model) (d : Bend) (b : Band) : Prop where
  model : M.Valid k
  strict : M.Strict
  bend : d.Ok M
  play : Playground T M d
  aim : Aims T b
  quiet : M.quiet = b.full
  early : M.sl.early = T.b.early
  origin : d.origin = 0
  seat (x : V 3) : rad x ≤ d.anchor + 0.01 * T.b.R → d.seat3 x = x
  late : M.quiet = false → ∀ x, x ≠ 0 → b.hi x + 9 * b.gap ≤ M.late x
  disk : T.mode ≠ .fold → ∀ x, rad x ≤ M.R → tx 0 x ∈ M.K
  miss : T.mode = .fold → tx 0 0 ∉ M.K
  bottom : T.mode = .fold → ∃ c > 0, ∀ x,
    rad x ∈ Icc (T.sec (sph.toSph x) - c) M.R → tx 0 x ∈ M.K
  quietLens : T.mode = .quiet → QuietLens M T.b.catchBound
  foldLens : T.mode = .fold → FoldLens M k T.sec (fun θ => T.b.last θ.1)
  news (p : V 4) : sp p ≠ 0 → M.sl.early ≤ slip p → b.test (8 * b.gap) p →
    ∀ᶠ q in 𝓝 p, T.b.news (tx (slip q) (angle q)) =
      (2 : ℝ) • M.line.P M.f (M.sl.view q)
  news_zero (q : V 4) : sp q ≠ 0 → q 0 ≤ M.sl.early → T.b.news =ᶠ[𝓝 q] 0

class PreAPI : Prop where
  prepare {T : Trial} {t q : ℕ} (hv : T.Valid q) (cost : t + 100 ≤ q) (high : 32 ≤ t) :
    ∃ M d b, Portfolio T (T.mode.order t) M d b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
