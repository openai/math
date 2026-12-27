module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.EulerFits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Crystal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Realizes

/-!
# Crystal and Fits bridges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory InnerProductSpace Real Metric
open scoped Topology ENNReal

namespace BSD.P5.Spec

open BSDSpec Ports

open Behavior P4.Spec P3.Potential

theorem flecks_iff {E : Set ℂ} : Flecks E ↔ IsCubic E := by
  constructor
  · intro h
    obtain ⟨C, hc⟩ := (bigO_pow (fun _ => Nat.cast_nonneg _) _).mp h.count
    exact IsCubic.of_bound C (hc.mono (fun R hr => ⟨h.finite R, hr⟩))
  · exact fun h => ⟨fun _ => h.finite_inter (isCompact_closedBall ..), h.count⟩

variable {P : ℂ → ℝ} {L : ℂ → ℂ} {σ : ℝ}

theorem crystal_iff : Crystal P ↔ FiniteGrowth P := by
  constructor
  · rintro ⟨-, hg, r, hs, hc, hm⟩
    obtain ⟨ha, rfl⟩ := sparks_iff.mp hs
    exact ⟨.of_atomic ha hg hm, ha, flecks_iff.mp hc⟩
  · intro h
    exact ⟨h.locallyIntegrable, h.growth, _, sparks_iff.mpr ⟨h.atomic, rfl⟩,
      flecks_iff.mpr h.cubic, h.residue_mass h.atomic⟩

theorem fits_iff : Fits P L σ ↔ FiniteGrowth P ∧ Realizes P L σ := by
  constructor
  · intro h
    have hc := crystal_iff.mp h.crystal
    exact ⟨hc, hc.atomic, h.identity, h.analytic, h.nonzero⟩
  · rintro ⟨hc, h⟩
    exact ⟨crystal_iff.mpr hc, h.analytic, h.nonzero, h.matches_log⟩

end BSD.P5.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
