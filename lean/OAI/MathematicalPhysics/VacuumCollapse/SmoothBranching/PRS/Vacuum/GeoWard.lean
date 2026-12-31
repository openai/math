module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets

/-!
# Killing shields

In the independent-radiation argument we use a variant of the ward construction
(`Cyl.Wards`). Here we work on both sides of the spacetime; we can probe a
few specific regions:

* a rim slice box, at every scale (Cauchy repair);
* both chambers, at all times (stabilization);
* a Cartesian ball inside the chamber overlap (divergence repair).

To create them by statistical realization we ask for effective matter
(`Lit`) across the corresponding chamber bands.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Cyl
open scoped Matrix.Norms.Elementwise

/-- Bright in each chamber, over levels covering the witness centers. We also
ask for brightness a little on the inside (`0.099`) for the reverse station
argument. -/
def Lit (g : Fabric) : Prop :=
  ∀ b u, rad (sp u) ∈ insert 0.099 (Icc 0.112 0.13) → Coord.ricci (met g) (into b u) ≠ 0

class LitAPI : Prop where
  stable {g : Fabric} : Good g → Echo 1 g → IsCd 2 g → Lit g →
    ∃ ε > 0, ∀ h, cdGauge 2 (h - g) ε → Lit h

class FaceAPI : Prop where
  stable {g : Fabric} {p : ℕ} :
    0 < p → Echo p g → IsCd 0 g → (∀ b, Base (face b g)) →
    ∃ ε > 0, ∀ h : Fabric, (∀ x ∈ X, ‖h x - g x‖ ≤ ε) → ∀ b, Base (face b h)

structure Shields (g : Fabric) : Prop where
  rim (a q : ℝ) (y : V 3) : 0 < a → |q| ≤ 0.001 → rad y = 0.125 →
    Coord.WBall (fun x => met g (a • x)) (tx q y) 0.001
  inner (b : Bool) (t : ℝ) (y : V 3) : rad y = 0.113 →
    Coord.NoHomothety (Coord.pullback (fun z => into b (tx (-z 0) (sp z))) (met g))
      (Metric.ball (tx t y) 0.00001)
  seam (j : ℤ) :
    ∃ x r, 0 < r ∧
      Metric.ball x r ⊆
        ofI '' {z | rad (sp z) ∈ Ioo (0.125 ^ 2 / 0.13) 0.13} ∩
          {x | rad x ∈ Ioo (1 / 128) (3 / 16)} ∧
      Coord.NoKilling (met (recenter j g)) (Metric.ball x r)

/-- Robust even without fixing the period. -/
def Hardened (g : Fabric) : Prop :=
  ∃ ε > 0, ∀ h, Good h → IsCd 2 h → cdGauge 1 (h - g) ε → Shields h

theorem Hardened.shields {g : Fabric} (hh : Hardened g) (hg : Good g) (hc : IsCd 2 g) :
    Shields g := by
  obtain ⟨ε, hp, hh⟩ := hh
  refine hh _ hg hc ?_
  rw [sub_self]
  exact (cdGauge_valid _).mono (cdGauge_valid _).zero hp.le

theorem Hardened.stable {g : Fabric} (hh : Hardened g) :
    ∃ ε > 0, ∀ h, cdGauge 1 (h - g) ε → Hardened h := by
  obtain ⟨ε, hp, hh⟩ := hh
  refine ⟨_, half_pos hp, fun h h₁ => ⟨_, half_pos hp, fun u hu hc h₂ => hh _ hu hc ?_⟩⟩
  have a := (cdGauge_valid _).add h₂ h₁
  rwa [sub_add_sub_cancel, add_halves] at a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum
