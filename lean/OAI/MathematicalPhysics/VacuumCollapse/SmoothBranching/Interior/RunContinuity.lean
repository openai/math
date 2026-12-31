module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.API

/-!
Fixed-launch continuity separated from the full interior contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior

set_option autoImplicit false
@[expose] public section

open Filter Service
open scoped Topology Matrix.Norms.Elementwise

class RunContinuity [Target] [BaseStation] [BiSeries] [Scene] [Service] : Prop where
  continuity : ∀ᶠ n in atTop, ∀ {ι : Type} (l : Filter ι) (r : ι → Request) (r₀ : Request),
    Ready n r₀ → (∀ᶠ i in l, Ready n (r i)) →
    Tendsto (fun i => (r i).lam) l (𝓝 r₀.lam) →
    (∀ x ∈ inputDisk, Tendsto (fun i => (r i).d x) l (𝓝 (r₀.d x))) →
    (∀ x ∈ inputDisk, Tendsto (fun i => (r i).e x) l (𝓝 (r₀.e x))) →
    (∀ x ∈ tube, TendsCAt (Merger.reserve Target.r) l
      (fun i => (run n (r i)).u) (run n r₀).u x) ∧
    ∀ t, TendsCAt (Merger.reserve Target.r) l
      (fun i => (run n (r i)).c) (run n r₀).c t

theorem runContinuity [Target] [BaseStation] [BiGauge] [BiSeries] [Scene] [Service] [API] :
    RunContinuity :=
  ⟨API.continuity⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Interior.runContinuity

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior
