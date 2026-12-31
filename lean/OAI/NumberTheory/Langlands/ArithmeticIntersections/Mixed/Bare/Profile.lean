module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampOrd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC

/-!
# Padding level ramps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Bare
open Arith
open scoped Ac

variable {R : Arith} [Full R] [HaveCanSpec] {X Z : R.Bundle} (v : R.Place) {t : ℝ}

private theorem ramp_rank {u : LayerRamp X} (hu : u.Good) (ht : 0 ≤ t) :
    rk (u.lat v t) = t * u.mass := by
  have h := (hu.sends v ht).rk_sub
  rw [Score.mean_scale _ ht, hu.mean] at h
  simpa using h

/-- Ordinary point agrees with that of the padded belt's profile. -/
theorem pad_point [LMS.CompletionTheory.{0}]
    {u : LayerRamp X} {w : LayerRamp (Z.tensor X)}
    (hu : u.Good) (hw : w.Good)
    (hl : ∀ s, (tLeft Z.gen).sub (u.level s) = w.level s) (hm : u.mass = w.mass)
    (hr : Z.rank = 1) (hx : 0 < X.rank) (hz : 0 < Z.rank)
    (ht : 0 ≤ t) :
    v.system.mul (A := Z.row hz) (B := X.row hx) 0 (u.lat v t).pt =
      (w.lat v t).pt := by
  have hlo := (hu.lat_le_iff v ht).mp le_rfl
  have hle : w.lat v t ≤ (0 : v.Lat Z).tensor (u.lat v t) := by
    rw [hw.lat_le_iff v ht]
    intro s hs
    have h := v.canSpec.scalar_tensor_strip 0 (s*t) 0 Z X (u.level s)
    rw [Place.scalarLat_zero, add_zero, add_zero, Sb.top_tensor, hl] at h
    rw [← h]
    exact Place.Lat.tensor_mono le_rfl (hlo _ hs)
  symm
  apply eq_of_le_of_rk_ge
  · rw [← Place.Lat.pt_zero, Place.Lat.mul_pt, Place.Lat.pt_le]
    exact hle
  · rw [LMS.rk_mul, Place.Lat.rank_pt, Place.Lat.rank_pt,
      ramp_rank v hw ht, ramp_rank v hu ht, hm]
    simp [Row.dim_mul, show (Z.row hz).dim = 1 from hr]

end Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
