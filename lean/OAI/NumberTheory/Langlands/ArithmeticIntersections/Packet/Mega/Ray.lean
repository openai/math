module

public import OAI.NumberTheory.Langlands.Cells
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Interpolation and parallel rays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Langlands

open Arith

open _root_.Filter
open scoped _root_.Topology

private theorem interp_app {R : Arith} [LengthComplete R.G] [LMS.CompletionTheory.{0}]
    {v : R.Place} (s : Specialization v) [s.Good]
    {A : Row R.B} (x : R.generic A) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    s.app (interp 0 x t) = interp 0 (s.app x) t := by
  apply eq_of_dist_eq_zero
  apply dist_interp_eq_zero ht ht'
  · rw [s.dist_app_zero, dist_interp_left _ _ ht ht', dist_comm 0 (s.app x),
      s.dist_app_zero, dist_comm 0 x]
  · refine (s.dist_app ..).trans ?_
    rw [dist_interp_right _ _ ht ht', dist_comm 0 (s.app x),
      s.dist_app_zero, dist_comm 0 x]

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
variable [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v)

@[simp] theorem sunPt_zero (p) : M.sunPt s p 0 = 0 := by
  have h := s.strip_lower 0 0 M.hub (M.repCut p)
  rw [min_self] at h
  unfold sunPt
  rw [max_self, le_antisymm (s.strip_upper _ _ _ _) h]
  exact (Place.Lat.pt_scalarLat (A := M.hubRow) 0).trans (shift_zero _)

theorem sunPt_max (p t) : M.sunPt s p (max t 0) = M.sunPt s p t := by
  unfold sunPt; rw [max_eq_left (le_max_right t 0)]

variable [s.Good]

def sunBase (M : Mega W) [M.Quality] (p : M.space.pred Mat.one) : M.S.generic M.hubRow :=
  M.hubRow.ofScore (.ind (M.repCut p))

theorem sunPt_app (p t) : M.sunPt s p t = s.app (dilate t (M.sunBase p)) := by
  rw [← sunPt_max M s p t, ← dilate_clamp t]
  rcases (le_max_right t 0).eq_or_lt with h|h
  · rw [← h, sunPt_zero, zero_dilate, s.app_zero]
  · rw [sunPt, max_eq_left h.le]
    exact (s.app_dilate_ind M.hubRow h _).symm

theorem interp_sunPt (p b) {t} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp 0 (M.sunPt s p b) t = M.sunPt s p (t*b) := by
  rw [sunPt_app, sunPt_app, ← interp_app s _ ht ht', interp_zero_left _ ht ht',
    ← dilate_clamp b, dilate_dilate _ ht (le_max_right b 0),
    mul_max_of_nonneg _ _ ht, mul_zero, dilate_clamp]

theorem Cell.interp_sun {z} {p : M.space.pred Mat.one} (hp : Lives z p) (b)
    {t} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp 0 (Cell.sun M s hp b) t = Cell.sun M s hp (t*b) := by
  apply Cell.ext
  simp only [Cell.pt_interp, Cell.pt_zero, Cell.pt_sun, interp_sunPt M s p b ht ht']

variable {M s} {z : Set Wire}

theorem Cell.tendsto_parallel {f : M.Cell s z → v.system M.hubRow}
    (hf : Isometry f) {d : ℝ} (h : ∀ x, dist (f x) x.pt ≤ d)
    {p : M.space.pred Mat.one} (hp : Lives z p) (t) :
    Tendsto (fun r : ℝ => interp (f 0) (M.sunPt s p (r*t)) r⁻¹) atTop
      (𝓝 (f (Cell.sun M s hp t))) := by
  have a : Tendsto (fun r : ℝ => r⁻¹*d) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const d
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ a
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 := lt_of_lt_of_le zero_lt_one hr
  have ir := inv_nonneg.mpr hr0.le
  have ir' := inv_le_one_of_one_le₀ hr
  have k := dist_interp_interp_le (f 0) (f (sun M s hp (r*t)))
    (f 0) (M.sunPt s p (r*t)) ir ir'
  rw [← hf.interp, interp_sun M s hp _ ir ir', inv_mul_cancel_left₀ hr0.ne',
    dist_self, mul_zero, zero_add, dist_comm] at k
  exact k.trans (mul_le_mul_of_nonneg_left (h _) ir)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
