module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Density

/-!
# Scalar analytic conventions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSD.P4.Spec

open Ports

open P3 Potential Metric

theorem near_iff {z : ℂ} {f : ℂ → ℝ} {v : ℝ} :
    Near z f v ↔ Tendsto f (ap z) (𝓝 v) := by
  rw [nhds_basis_closedBall.tendsto_right_iff]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  rw [Filter.Eventually, mem_ap_ball]
  have h (r : ℝ) :
      ball z r \ {w | f w ∈ closedBall v ε} = ball z r ∩ {w | ε < |f w - v|} := by
    ext; simp [mem_closedBall, Real.dist_eq]
  simp_rw [h]

theorem subharmonic_iff {u : ℂ → EReal} :
    Ports.Subharmonic u ↔ Potential.Subharmonic u := by
  constructor
  · intro h
    refine ⟨h.ne_top, h.usc, fun {z} hz r hr => ?_⟩
    obtain ⟨a,b,c⟩ := h.le_mean z hz r hr
    exact ⟨a.mono fun w hw => ⟨h.ne_top w,hw⟩, b, c⟩
  · intro h
    refine ⟨h.ne_top, h.usc, fun z hz r hr => ?_⟩
    obtain ⟨a,b,c⟩ := h.leMean_circ hz hr
    exact ⟨a.mono fun _ => And.right, b, c⟩

theorem normalized_iff {f : ℂ → ℝ} :
    Ports.Normalized f ↔ Potential.Normalized f := by
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨a,b,c⟩

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
