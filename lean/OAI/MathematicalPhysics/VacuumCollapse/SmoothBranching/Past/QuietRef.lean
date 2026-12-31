module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.QuietCenter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Wedge.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.WP.API

/-!
# The dispersive reference space-time

Two steps in the proof of Wide past stability (Iq1.1):

* Produce an exact C²⁰⁰ vacuum reference development on a half-space,
  from the given regular quiet leg. Near null infinity this is like
  CLK L4a; see also `Scri.API`. The chart is built also at spatial infinity
  and at finite distances, so we can use a single seam to the exterior.
* Given such a reference, handle perturbed data via exterior and interior
  evolution with this seam. Cf. the W6a strategy of CLK.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Topology Ultra WP LR
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-- A reference, with marked Cauchy data, at a given time translation.
It has conormal estimates in the interior at late times, and it is exact
stationary geometry on the exterior, overlapping across the seam `α=0`. -/
structure QuietDevelopment (m : ℝ) (d : Data) (T : ℝ) (σ : V 3 → V 3) (g : MetricFn) : Prop where
  bij : Function.Bijective σ
  cd : ContDiff ℝ 201 σ
  cd_inv : ContDiff ℝ 201 (Function.invFun σ)
  vacuum (p : V 4) : T ≤ t p → VacuumAt 200 g p
  data : Coord.sliceData g T = d.flipK.pullback σ
  decay {p : Hy (V 4)} : Near atTop (t p) → Ev (-1 ≤ α p) → J 65 (t p)⁻¹ (dev g) p
  exterior (p : V 4) : T ≤ t p → α p ≤ 1 → g =ᶠ[𝓝 p] Wedge.exterior m T
  label (x : V 3) : α (tx T x) ≤ 1 → σ =ᶠ[𝓝 x] Wedge.label m

def QuietRef (m : ℝ) (d : Data) : Prop :=
  ∀ᶠ T in atTop, ∃ σ g, QuietDevelopment m d T σ g

class ReferenceAPI : Prop where
  exists_quiet_ref {d : Data} :
    QuietCenter d → ∃ m R, 0 ≤ m ∧ d.StaticEnd m R ∧ QuietRef m d

class ExteriorAPI : Prop where
  stable {m R : ℝ} {d : Data} (f : ℕ → Data) :
    0 ≤ m → d.SmoothVac → d.StaticEnd m R → QuietRef m d →
    (∀ n, (f n).SmoothVac) →
    (∀ k, Tendsto (fun n => wideSq k (f n - d)) atTop (𝓝 0)) →
    ∃ n, Complete (f n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past
