module

public import OAI.NumberTheory.Langlands.BlochKato.Mirror
public import OAI.NumberTheory.Langlands.BlochKato.Eye.Law.Measurable
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.Geometry.Langlands.Rescaled.CAT0Rescaled

/-!
# Change of solar units
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open _root_.MeasureTheory _root_.Filter EN Lab
open scoped Topology

variable {X : Geo finiteKit} {A : Lab finiteKit}

namespace Shade

open Geometry.Langlands

/-- Change of units by positive factor c. -/
def change (d : Shade X) (c : ℝ) : Shade X where
  D x y := c * d.D (dilate c⁻¹ x) (dilate c⁻¹ y)

variable [IsCone X] {d : Shade X} {c : ℝ}

omit [IsCone X] in
@[simp] theorem change_D (x y : State X A) :
    (d.change c).D x y = c * d.D (dilate c⁻¹ x) (dilate c⁻¹ y) := rfl

private theorem dist_eq (hc : 0 < c) (x y : State X A) :
    c * dist (dilate c⁻¹ x) (dilate c⁻¹ y) = dist x y := by
  rw [dist_dilate _ _ (by positivity), mul_inv_cancel_left₀ hc.ne']

theorem Law.change (h : d.Law) (hc : 0 < c) : (d.change c).Law where
  exists_image A := by
    obtain ⟨F⟩ := h.exists_image A
    exact ⟨{
      Space := Rescaled ⟨c,hc⟩ F.Space
      pt x := ⟨F.pt (dilate c⁻¹ x)⟩
      dist_pt x y := by rw [Rescaled.dist_eq, F.dist_pt]; rfl
    }⟩
  le x y := (mul_le_mul_of_nonneg_left (h.le ..) hc.le).trans_eq (dist_eq hc x y)
  norm x := by
    rw [change_D, dilate_zero, h.norm, dist_dilate_zero _ (by positivity),
      mul_inv_cancel_left₀ hc.ne']
  gate e x y := by rw [change_D, ← push_dilate, ← push_dilate, h.gate]; rfl
  pad B x y := by rw [change_D, dilate_tens, dilate_tens, dilate_zero, h.pad]; rfl
  line A s t := by
    rw [change_D, ← dist_eq hc,
      dilate_anchor _ _ _ (by positivity), dilate_anchor _ _ _ (by positivity), h.line]

theorem Prismatic.change (p : d.Prismatic) (hc : 0 < c) : (d.change c).Prismatic where
  sector x y := by
    rw [change_D, ← dist_eq hc, dilate_tens, dilate_tens, dilate_zero, dilate_zero,
      p.sector]

theorem Law.change_j (h : d.Law) (hc : 0 < c) (x y : State X A) :
    (d.change c).j x y = c * d.j x (dilate c⁻¹ y) := by
  set z := dilate c⁻¹ y
  apply (h.change hc).of_trap x y _ (c^2 * dist z 0 ^ 2)
  intro s hs
  rw [change_D, dilate_dilate _ (by positivity) hs.le]
  have H := h.trap x z (t := c⁻¹ * s) (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_trans (le_of_eq (abs_of_nonneg H.1)) H.2)
    (sq_nonneg c))
  rw [← abs_of_nonneg (sq_nonneg c), ← abs_mul]
  congr 1
  change 2 * s * (c * d.j x z) + (c * d.D _ z)^2 - _ = _
  field_simp

end Shade

namespace Eye.Law

variable {Ω Ω' : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {e : Eye X Ω} (h : e.Law μ)

private theorem scale [IsCone X] (t : Tone A) {c : ℝ} (hc : 0 < c) :
    Tone.state X (c⁻¹ • t) = dilate c⁻¹ (Tone.state X t) := by
  by_cases ht : t.Good
  · exact Tone.state_smul _ ht (by positivity)
  · have he : ¬Tone.Good (c⁻¹ • t) := fun H =>
      ht (by simpa [hc.ne'] using H.smul hc.le)
    rw [Tone.state, ite_eq_right he, Tone.state, ite_eq_right ht, dilate_zero]

include h

theorem change_shade (f : Ω' → Ω) (c : Ω' → ℝ) (ω) :
    (e.change f c).shade ω = (e.shade (f ω)).change (c ω) := by
  ext A x y
  change c ω * e.δ x y (1 / c ω) (f ω) = _
  rw [h.δ_eq, one_div]
  rfl

variable [IsCone X] {f : Ω' → Ω} {c : Ω' → ℝ}

theorem change_prismatic (p : e.Prismatic) (hc : ∀ ω, 0 < c ω) :
    (e.change f c).Prismatic := by
  intro ω
  rw [h.change_shade]
  exact (p _).change (hc ω)

variable [MeasurableSpace Ω'] {ν : Measure Ω'}

theorem change (hf : Measure.QuasiMeasurePreserving f ν μ) (hc : ∀ ω, 0 < c ω)
    (hm : AEMeasurable c ν) : (e.change f c).Law ν where
  law ω := by rw [h.change_shade]; exact (h.law _).change (hc ω)
  meas_D x y := by
    let d ω := e.shade (f ω)
    have hg : (Eye.ofShade d).Law ν :=
      .ofShade (fun _ => h.law _) (fun _ z v => (h.meas_D z v).comp_quasiMeasurePreserving hf)
    simp only [h.change_shade, Shade.change_D]
    exact hm.mul (hg.δ_aemeasurable
      aestronglyMeasurable_const aestronglyMeasurable_const hm.inv)
  δ_eq {A} x y s ω := by
    have hp : 0 ≤ (c ω)⁻¹ := inv_nonneg.mpr (hc ω).le
    have ds (z : State X A) : dilate (c ω)⁻¹ (dilate s z) = dilate (s / c ω) z := by
      rw [← dilate_clamp s, dilate_dilate _ hp (le_max_right ..),
        mul_max_of_nonneg _ _ hp, mul_zero, dilate_clamp, mul_comm, div_eq_mul_inv]
    change c ω * e.δ x y (s / c ω) (f ω) = _
    rw [h.change_shade, h.δ_eq, Shade.change_D, ds, ds]
  J_eq x t ω := by
    change c ω * e.J x ((c ω)⁻¹ • t) (f ω) = _
    rw [h.change_shade, h.J_eq, (h.law _).change_j (hc ω), scale t (hc ω)]

end Eye.Law
end OAI.NumberTheory.Langlands.BlochKato
