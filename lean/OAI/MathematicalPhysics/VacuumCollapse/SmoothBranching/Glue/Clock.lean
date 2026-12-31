module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Tab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangent

/-!
# Clock lemmas

Existence of local clocks, and relative smoothing of parameters
subject to compact direction constraints (as used in labeling the
generators on the upper optical strip).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue

set_option autoImplicit false

public section

open Filter Set
open scoped Topology Matrix ContDiff

class ClockAPI : Prop where
  exists_clock {X : Tab} {m z}
      (hm : CdAt (flat 3) X.N 1 m z)
      (hp : (X.h.first (flat 3) m z).PosDef) (hg : (X.h.cone (m z)).Good) :
    ∃ t, X.Clock m z t
  smooth_clock {M : Mfd 4} (hr : Reg M ∞)
      {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k < ∞)
      {K : Set M} (hc : IsCompact K)
      {t : M → ℝ} (ht : ∀ x ∈ K, CdAt M line k t x)
      {V : Set (Tangent M)} (hv : IsCompact V)
      (hs : MapsTo Tangent.base V K)
      (hp : ∀ v ∈ V, 0 < (jac M line t v.base *ᵥ v.vec) 0)
      {B : Set M} (hb : IsClosed B) (hb' : B ⊆ K) :
    ∃ s : M → ℝ,
      (∀ x ∈ K, CdAt M line k s x) ∧
      (∀ v ∈ V, 0 < (jac M line s v.base *ᵥ v.vec) 0) ∧
      EqOn s t B ∧ EqOn (jac M line s) (jac M line t) B ∧
      (∀ x ∈ B, (∀ᶠ y in 𝓝 x, CdAt M line ∞ t y) → s =ᶠ[𝓝 x] t) ∧
      (∀ x ∈ K \ B, ∀ᶠ y in 𝓝 x, CdAt M line ∞ s y)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue
