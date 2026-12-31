module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectRayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Incoming

/-!
# Incoming and stability

See ADl3 and ADm. Two final steps for the rays: converting the marker
into the incoming condition stated with physical affine parameters;
and stability of the ray assertion on a perturbed patch. In the latter
step we work in a gauge with fixed defining function and marking.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray

set_option autoImplicit false

public section
noncomputable section

open Set Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise

class StableAPI : Prop where
  /-- Read off incoming rays through the disk. The rays are tracked
  backwards; their wall markings are reversed correspondingly. -/
  incoming {X : Universe} {μ : V 3 → X.M} {k A R} :
    Lit X.W.reverse X.U μ World.disk A → X.W.Local k X.U →
      (∀ z, cylRev z ∈ A → z ∈ R) → Incoming X μ R
  /-- Perturb a patch with a compact set of launch points. We need metric
  convergence only through the set `K` supporting the rays; on the
  perturbed wall we may use a slightly larger set `L`, and the endpoint
  window `A` likewise has to be slightly enlarged. The fixed timelike
  direction is only needed to relate time orientations at launch. -/
  stable {W : Wall (flat 4)} {W' : Hy (Wall (flat 4))} {K e B A}
      (h : Lit W K e B A)
      {D : Set (V 4)} {k} (hw : W.Local k D) (hK : K ⊆ D)
      (compact : IsCompact (e '' B))
      (v : V 4) (hv : ∀ x ∈ e '' B, W.h.time x v)
      (fixed : Ev (W'.Ω = W.Ω ∧ W'.mark = W.mark ∧ ∀ x ∈ e '' B, W'.h.time x v))
      (regular : ∃ O, K ⊆ O ∧ W.h.Regular 2 O ∧ Ev (W'.h.Regular 2 O))
      (lim : ∀ x ∈ K, TendsCAt 2 uf (fun i => (@W' i).h.mat) W.h.mat x)
      {R} (ha : A ⊆ interior R)
      {L} (hL : ∀ x ∈ K, L ∈ 𝓝[D] x) :
    Ev (Lit W' L e B R)

namespace Lit
export StableAPI (incoming stable)
end Lit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray
