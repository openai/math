module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Probe.Probe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Obstruct.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardPlace

/-!
# The full cartridge, including the archive

This adds properties of the rectangle which are needed for the
corollary but *not* for designing the ends.

The geometric probe is on the outward chamber (`putAt` chart),
on physical tensors. Arbitrarily deep witnesses allow grafting
without any quantitative room requirements on the exterior
construction. The probe, rather than an actual radiation reading
during the induction, allows grafting to the end just once.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {X : Type}

def Raw.face (r : Raw X) (p : Pair) (b : Bool) :=
  Coord.pullback (putAt b) (r.g (r.label p))

/-- Properties of the raw family, including its record of probes for
*tangents*. `probe` is phrased for filters of label pairs: when their
scaled differences converge in the cube, the corresponding field
secants converge to a smooth field. Every nonzero coordinate of the
limit gives an obstruction to pure gauge for that field, on the
corresponding side. -/
structure Raw.Spec (r : Raw X) (T : ℝ) : Prop where
  power : ∀ j : ℕ, ∃ C : ℝ, ∀ x z, rad z < T → z ≠ 0 →
    ‖z‖ ^ j * ‖iteratedFDeriv ℝ j (r.g x) z‖ ≤ C * (1 + |Real.log ‖z‖|) ∧
    ‖z‖ ^ j * ‖iteratedFDeriv ℝ j (fun y => (r.g x y)⁻¹) z‖ ≤ C * (1 + |Real.log ‖z‖|) ∧
    ‖z‖ ^ j * ‖iteratedFDeriv ℝ j (fun y => ((r.g x y)⁻¹ 0 0)⁻¹) z‖ ≤ C * (1 + |Real.log ‖z‖|)
  strip : ∀ p q b (y : V 4), rad (sp y) ∈ Ioo 0.120 0.125 → rad (putAt b y) < T →
    r.g (r.label p) (putAt b y) = r.g (r.label q) (putAt b y)
  probe {ι : Type} (L : Filter ι) [L.NeBot]
      (p q v : ι → Pair) (t : ι → ℝ) (i j : Pair) :
    Tendsto p L (𝓝 i) → Tendsto q L (𝓝 i) → Tendsto v L (𝓝 j) → Tendsto t L (𝓝 0) →
    (∀ᶠ k in L, 0 < t k ∧ ∀ b n, (q k b n : ℝ) = p k b n + t k * v k b n) →
    ∃ h : Probe.Field,
      (∀ z, z ≠ 0 → rad z < T →
        TendsCAt ∞ L (fun k y => (t k)⁻¹ •
          (r.g (r.label (q k)) y - r.g (r.label (p k)) y)) h z) ∧
      (∀ b n, (j b n : ℝ) ≠ 0 → ∀ s,
        Probe.LinProbe s (r.face i b) (Coord.pullback (putAt b) h))
  singular : ∀ p, ¬ Obstruct.Removable (r.g (r.label p))

/-- The anchor enables rectangle cartridges with arbitrary requested
closeness on a fixed shell. -/
def Fuel (g₀ : V 4 → Mat 4 4) : Prop :=
  ∀ T s t ε : ℝ, 0 < s → s < t → t < T → 0 < ε →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (r : Raw X),
        r.Ready T ∧ r.Near g₀ s t ε ∧ r.Spec T

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
