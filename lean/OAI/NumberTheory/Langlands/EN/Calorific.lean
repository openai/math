module

public import OAI.NumberTheory.Langlands.EN.EntropyHeat
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.TitsMap

/-!
# Thermal-line preserving contractions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit} (G : Geo K) (A : Lab K)

namespace Calorific

theorem anchor_line : IsGeoLine (anchor G A) :=
  .of_dist _ (fun _ _ => dist_warm_warm_self ..)

theorem anchor_end : titsEnd (anchor G A) = thermalDir G A 1 := by
  refine Tits.unique (anchor G A 0) fun t ht => ?_
  rw [(anchor_line G A).ray.titsEnd_ray ht, thermalDir_ray _ _ _ ht, mul_one, anchor_zero]
  rfl

theorem anchor_back : titsBack (anchor G A) = thermalDir G A (-1) := by
  rw [← titsEnd_rev]
  refine Tits.unique (anchor G A (-0)) fun t ht => ?_
  rw [(anchor_line G A).rev.ray.titsEnd_ray ht, thermalDir_ray _ _ _ ht, mul_neg_one,
    neg_zero, anchor_zero]
  rfl

variable {G A}

theorem parallel (x : State G A) : GeoParallel (anchor G A) x := by
  rw [GeoParallel, anchor_end, anchor_back, anchor_zero, busemann_thermalDir, busemann_thermalDir]
  ring

theorem bus (x : State G A) :
    (titsEnd (anchor G A)).busemann (anchor G A 0) x = - lon x := by
  rw [anchor_end, anchor_zero, busemann_thermalDir, one_mul]

theorem slide_anchor (x : State G A) (t) : slide (anchor G A) x t = warm x t := by
  unfold slide
  split
  · next ht => rw [anchor_end, thermalDir_ray _ _ _ ht, mul_one]
  · next ht => rw [anchor_back, thermalDir_ray _ _ _ (by linarith), mul_neg_one, neg_neg]

end Calorific

variable {G A} {X : Type*} [MetricSpace X] [Zero X]

/-- A radial contraction preserving the thermal line as line. -/
structure Calorific (f : State G A → X) (l : ℝ → X) : Prop where
  dist_le (x y) : dist (f x) (f y) ≤ dist x y
  norm (x) : dist (f x) 0 = dist x 0
  anchor_eq (t) : f (anchor G A t) = l t
  line : IsGeoLine l

namespace Calorific

variable {f : State G A → X} {l : ℝ → X}

theorem zero (h : Calorific f l) : f 0 = 0 := by simpa using h.norm 0

theorem line_zero (h : Calorific f l) : l 0 = 0 := by
  rw [← h.anchor_eq, anchor_zero, h.zero]

variable [CAT0 X] [CompleteSpace X]

theorem track (h : Calorific f l) (x) :
    GeoParallel l (f x) ∧ (titsEnd l).busemann 0 (f x) = - lon x ∧
      ∀ t, f (warm x t) = slide l (f x) t := by
  have e : dist (l 1) (l 0) = 1 * dist (anchor G A 1) (anchor G A 0) := by
    rw [h.line_zero, ← h.anchor_eq, h.norm, anchor_zero, one_mul]
  simpa only [slide_anchor, h.line_zero, bus, one_pow, one_mul] using
    (anchor_line G A).map_parallel h.line (fun x y => (h.dist_le x y).trans
      (one_mul _).symm.le) e h.anchor_eq (parallel x)

variable {K' : LabelKit} {G' : Geo K'} {A' : Lab K'} {f' : State G' A' → X}

/-- Polarization between two calorific images. -/
theorem warm_pair (h : Calorific f l) (k : Calorific f' l) (x y t) :
    pairing (f (warm x t)) (f' y) = pairing (f x) (f' y) + t * lon y := by
  have z : GeoParallel l 0 := h.line_zero ▸ h.line.parallel 0
  rw [(h.track x).2.2, pairing, pairing,
    h.line.dist_slide_sq (h.track x).1 z,
    h.line.dist_slide_sq (h.track x).1 (k.track y).1]
  have e := (titsEnd l).busemann_add (f x) 0 (f' y)
  rw [(k.track y).2.1] at e
  rw [← e]
  ring

end Calorific

end OAI.NumberTheory.Langlands.EN
