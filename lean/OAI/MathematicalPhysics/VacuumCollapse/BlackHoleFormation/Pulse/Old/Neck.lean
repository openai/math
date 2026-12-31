module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Rig

/-!
# Two versions of the quiet past

* Leg: keeping most of the original chart of the seed quiet box,
  but unbending to a horizontal bottom through to spatial infinity.
  The end is explicit (in coordinates using the tortoise function).
* Rig: chart for perturbing the news (cone with straight generators).

Here's where we specify the relation between them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter SmoothBranching.NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-- Map from the unbent leg, and factor relating conformal gauges. -/
structure Neck (r : Rig) where
  l : Leg
  α : V 4 → V 4
  scale : V 4 → ℝ
  β : V 4 → V 4
  leg : l.Good ∞
  mass : l.m = 1
  left : ∀ p ∈ l.K, β ∘ α =ᶠ[𝓝 p] id
  vertex : α l.v = 0
  seam : ∀ x, α (l.base x) = r.σ x
  local_iff : ∀ p ∈ l.K, ∀ᶠ q in 𝓝 p,
    α q ∈ r.K ∧ 0 ≤ r.F (α q) ↔ q ∈ l.K
  seam_local : ∀ p ∈ l.K, ∀ᶠ q in 𝓝 p, r.F (α q) = 0 ↔ l.depth q = 0
  scri_local : ∀ p ∈ l.K, p ≠ l.v → ∀ᶠ q in 𝓝 p,
    (α q ∈ cone ↔ 0 ≤ l.Ω q) ∧ (α q ∈ scri ↔ l.Ω q = 0)
  reverse : ∀ p ∈ l.K,
    (Cone.ofSlice (l.g p)).temporal (fun i => -pd i (fun q => α q 0) p)
  chart : ∀ p ∈ l.K, ∀ᶠ q in 𝓝 p,
    ContDiffAt ℝ ∞ α q ∧ (jacmat α q).det ≠ 0 ∧
    ContDiffAt ℝ ∞ scale q ∧ 0 < scale q ∧
    r.Ω0 (α q) = scale q * l.Ω q ∧
    Coord.pullback α r.g0 q = scale q ^ 2 • l.g q

lemma Neck.inj {r : Rig} (n : Neck r) : InjOn n.α n.l.K :=
  LeftInvOn.injOn (fun _ hp => (n.left _ hp).eq_of_nhds)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
