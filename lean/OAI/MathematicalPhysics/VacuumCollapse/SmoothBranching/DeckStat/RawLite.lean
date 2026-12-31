module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Ray comparison through the slab bottom

Used to map rays between chamber and slab on a short overlap
in the exterior-attachment argument (Rg3). Comparison by improved/corrected
coordinates is needed only *away from* the bottom here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat

set_option autoImplicit false

public section

open Bichar Ultra
open scoped Topology

/-- One-sided analogue of `Bichar.Lite`. Convergence of raw rays,
including frequencies, for nonnegative times. Includes rays in the backward direction.
-/
structure RawLite (U : Set (V 4)) (g : Hy Met) (g₀ : Met) : Prop where
  regular {x₀} : x₀ ∈ U → Regular g₀ x₀
  metric {x₀} {x : Hy (V 4)} :
    x₀ ∈ U → Near (𝓝 x₀) x → Ev (0 ≤ x 0) →
    Ev (Regular g x) ∧ Near (𝓝 (g₀ x₀)) (g x)
  flow {s₀ e₀ t₀} {s : Hy ℝ} {e : Hy Phase} {t : Hy ℝ} :
    Through g₀ U s₀ e₀ t₀ →
    Near (𝓝 s₀) s → Near (𝓝 e₀) e → Near (𝓝 t₀) t →
    Ev (0 ≤ s) → Ev (0 ≤ t) →
    Ev (Lives g s e t) ∧ Near (𝓝 (ray g₀ s₀ e₀ t₀)) (ray g s e t)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat
