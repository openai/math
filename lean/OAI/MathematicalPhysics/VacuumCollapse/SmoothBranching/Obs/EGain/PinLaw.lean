module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerScene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchEngine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Headline

/-!
# Pin law on deep seams (Ao1)

Sharp gain control for ray passages near the pin, on the closed pre side.
Use any ancient horizon with finite past on the open pre side and
radius convergence. Track gains in the actual normalized geometry,
comparing the passage with the horizon source rather than directly
with a prescribed model gain. This allows the passage error to be
much sharper than the errors in the period-by-period calibration of
the source gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set Graph
open Graph.HJ (seam)
open EngineConfig (script)
open ECore (Γ)
open Stride (T reps)

open scoped Topology

open Bichar Pin

class SharpPinLaw [BaseStation] [ECore] [SceneData] [EngineConfig] [Era]
    [IField] [EField] [Stride] : Prop where
  pin : ∀ᶠ n in atTop, ∀ G : Horizon,
    G.FinitePast (EField.phys n) (Iic 0) →
    (∀ t x, rad x = 1 →
      TendsCAt 2 atTop (fun j => HJ.shift (seam T j) G.r) Γ.r (t, x)) →
    LiftNull Γ BaseStation.e SceneData.src →
    HasTickets Era.cal script BaseStation.P BaseStation.e (lift Γ 0 SceneData.src) (EField.e n) ∧
    SharpPin (EField.e n) G T (lift Γ 0 SceneData.src)
      (fun i => 2 * (reps : ℝ) * √(Era.cal.detune script ((i : ℤ) * reps)))

/-! ## Sharp gain comparison at a pole -/

/-- Local gain comparison estimate. -/
def Match (g : Met) (S : Set (V 4)) (T : ℝ)
    (pole : Phase) (ref : ℕ → ℝ) : Prop :=
  ∃ ε > 0, ∃ N : ℕ, ∃ C : ℝ, ∀ a b, N ≤ a → a ≤ b →
    ∀ Y, Track g S Y (Icc (seam T b) (seam T a)) →
      (∀ i ∈ Icc a b, dist (Y (seam T i)) pole < ε) →
      ∑ i ∈ Finset.Ico a b, |fee g T Y i - ref i| ≤ C * sigNoise b

/-- The conclusion in `SharpPin` (for a given reference), as also used
outside A. -/
def Fares (g : Met) (T : ℝ) (z : Phase) (target : ℕ → ℝ)
    (S : Set (V 4)) (src : ℝ → Phase) : Prop :=
  ((fun i => fee g T src i - target i) =O[atTop] rr) ∧ Match g S T z (fee g T src)

/-! ## Creased setting

The comparison (crease) problem has trapping at the pin even at the
level of *all* rays through long intervals in E. Here is the sharp
estimate used near the pin in that case, formulated just in terms of
the past orbit serving as reference for costs and conditions on
finite/infinite past.
-/

open World

/-- Predictable E for our purposes: finite past. -/
def safe (ge : Met) : Set (V 4) :=
  {p ∈ eCoords | ∃ T, ∀ x, (Lor.ofSlice ge).Causal eCoords x p → T ≤ x 0}

/-- Local sharp pin estimate using just predictable-side constraint. -/
def BlockPin (ge g : Met) (T : ℝ) (z : Phase) (target : ℕ → ℝ) : Prop :=
  ∀ src b, Track g (closure (safe ge) \ safe ge) src (Iic b) →
    Tendsto (fun i => src (seam T i)) atTop (𝓝 z) →
    Fares g T z target (closure (safe ge)) src

class BlockPinLaw [BaseStation] [ECore] [EngineConfig] [Era]
    [IField] [EField] [Stride] : Prop where
  pin : ∃ z : Phase, ECore.src 0 = z.1 ∧
    (∀ e, Trapped BaseStation.e annulus e → e = z) ∧
    ∀ᶠ n in atTop,
      BlockPin (EField.phys n) (EField.e n) T z
        (fun i => 2 * (reps : ℝ) * √(Era.cal.detune script ((i : ℤ) * reps)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain
