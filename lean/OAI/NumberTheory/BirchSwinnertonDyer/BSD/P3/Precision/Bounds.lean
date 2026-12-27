module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy

/-!
# Length bounds at exponential precision

Length of an image computes a capacity between two subgroups on the
precision site. We bound that capacity via the capacity of star-balls
at slightly changed exponents; this avoids analyzing any continuity
across an increasing union in the second argument.

For a fixed arrow, this sandwich suffices to compute the image length
exactly from the shrinking asymptotic of its operator cost.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal NNReal Topology

namespace BSD.P3.Precision
open Probe Probe.RAb Vol

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

open SharedCat

variable (i : Index) (X : ℕ → Ban 𝕜 P)

/-- Star-ball at rate r. -/
def orb (r : ℝ) : (starObj i X).Part :=
  Part.star i.U weight (fun n => (X n).ball (Real.exp (r*n)))

theorem orb_le_zone (r : ℝ) :
    orb i X r ≤ (zone i X r).part := by
  simpa [orb] using star_le_zone i X r (SublinearAt.const 0)

theorem zone_le_orb {r t : ℝ} (hr : r < t) :
    (zone i X r).part ≤ orb i X t := by
  rw [zone_part]
  refine iSup_le fun s => Part.star_mono_eventually ?_
  filter_upwards [s.property.eventually_le_mul (sub_pos.mpr hr)] with n hn
  exact (X n).gauge.ball_mono (Real.exp_le_exp.mpr (by linarith))

variable {X} {Y : ℕ → Ban 𝕜 P} {f : ∀ n, X n ⟶ Y n}
variable [P.Saturated]

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

theorem erk_asMap (hf : IsGood f) :
    erk (asMap i hf) =
      h ((zone i X 0).part.image (starHom i f)) (zone i Y (-1)).part := by
  change esize (imageSubobject (asMap i hf)) = _
  rw [esize_eq, ← h_image_zero _ (gradeι (zone i Y (-1)) (zone i Y 0)), ← part_push,
    asMap, image_gradeMap_push, part_push, h_image_proj, part_push]

theorem h_orb (f : ∀ n, X n ⟶ Y n) (r t : ℝ) :
    h ((orb i X r).image (starHom i f)) (orb i Y t) =
      Up.scale i.U weight (fun n => ocost (f n) ((t-r)*n)) := by
  rw [orb, orb, starHom, ← Part.star_image, h_star]
  congr 1
  funext n
  rw [Ban.ocost_scaled _ _ (Real.exp_pos (r*n)), ← Real.exp_add,
    sub_mul, sub_add_cancel]

theorem le_erk_asMap (hf : IsGood f) {c : ℝ} (hc : c < 1) :
    Up.scale i.U weight (fun n => ocost (f n) (-(c*n))) ≤ erk (asMap i hf) := by
  rw [erk_asMap]
  simpa [h_orb] using h_mono
    (Part.image_mono (starHom i f) (orb_le_zone i X 0))
    (zone_le_orb i Y (neg_lt_neg hc))

theorem erk_asMap_le (hf : IsGood f) {c : ℝ} (hc : 1 < c) :
    erk (asMap i hf) ≤ Up.scale i.U weight (fun n => ocost (f n) (-(c*n))) := by
  rw [erk_asMap]
  simpa [h_orb, show -1-(c-1) = -c by ring] using h_mono
    (Part.image_mono (starHom i f) (zone_le_orb i X (sub_pos.mpr hc)))
    (orb_le_zone i Y (-1))

theorem scale_of_slope {a : ℝ → ℝ≥0∞} {r : ℝ≥0∞} {c : ℝ}
    (h : Tendsto (fun t => a t / ENNReal.ofReal t) atTop (𝓝 r)) (hc : 0 < c) :
    Up.scale i.U weight (fun n => a (c*n)) = r * ENNReal.ofReal c := by
  apply i.scale_eq
  have h' : Tendsto (fun n : ℕ => c*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  refine (ENNReal.Tendsto.mul_const (h.comp h') (Or.inr ENNReal.ofReal_ne_top)).congr
    (fun n => ?_)
  simp only [Function.comp_apply]
  rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_natCast, mul_comm, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]

theorem erk_of_slope {V W : Ban 𝕜 P} (g : V ⟶ W) {r : ℝ≥0∞}
    (h : Tendsto (fun t => ocost g (-t) / ENNReal.ofReal t) atTop (𝓝 r)) :
    erk ((asFunctor i).map g) = r := by
  have l : Tendsto (fun c => r * ENNReal.ofReal c) (𝓝 (1:ℝ)) (𝓝 r) := by
    have he : ENNReal.ofReal (1:ℝ) ≠ 0 := by simp
    simpa using ENNReal.Tendsto.const_mul (a := r)
      (ENNReal.tendsto_ofReal tendsto_id) (Or.inl he)
  apply le_antisymm
  · apply ge_of_tendsto (l.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)))
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [← scale_of_slope i (a := fun t => ocost g (-t)) h (zero_lt_one.trans hc)]
    exact erk_asMap_le i (HasRate.const g) hc
  · apply le_of_tendsto (l.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with c hc
    rw [← scale_of_slope i (a := fun t => ocost g (-t)) h hc.1]
    exact le_erk_asMap i (HasRate.const g) hc.2

end BSD.P3.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
