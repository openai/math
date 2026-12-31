module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Stations
public import OAI.NumberTheory.Langlands.BlochKato.HS.Trace
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope
import Mathlib.Tactic.LinearCombination

/-! # Joint miss and spectral stability -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Station
open scoped RealInnerProductSpace

variable {D : Deck} (j : Station D) {y : D.X}

def M : ℝ := (D.d.mix j.a j.b).M 1 j.x

def val : D.X → ℝ := D.d.mix j.a j.b

lemma val_eq (y) : j.val y = j.a * D.d.h y + j.b * D.d.v y :=
  D.d.mix_apply j.ha j.hb y

lemma M_eq : j.M = j.a * j.h + j.b * j.v + j.a * j.b * j.S := j.mix_M

def miss (y : D.X) : ℝ := j.M - j.val y + halfDist j.x y

lemma half_le_miss (hy : y ∈ D.d.dom) : halfDist j.z y ≤ j.miss y := by
  have := half_gap (D.d.mix j.a j.b) one_pos j.x hy
  rwa [one_mul] at this

lemma miss_nonneg (hy : y ∈ D.d.dom) : 0 ≤ j.miss y :=
  (halfDist_nonneg ..).trans (j.half_le_miss hy)

@[simp] lemma miss_z : j.miss j.z = 0 := by
  rw [miss, j.M_eq, j.val_eq, j.joint_eq]
  ring

lemma val_z : j.val j.z = j.M + halfDist j.x j.z := by
  rw [j.M_eq, j.val_eq, j.joint_eq]

lemma pz_le : dist j.p j.z ≤ dist j.x j.z := by
  apply le_of_sq_le_sq _ dist_nonneg
  have h : halfDist j.p j.z ≤ halfDist j.x j.z := by
    linear_combination j.due_nonneg + j.due_eq + halfDist_nonneg j.q j.z
  exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp h

lemma qz_le : dist j.q j.z ≤ dist j.x j.z := by
  apply le_of_sq_le_sq _ dist_nonneg
  have h : halfDist j.q j.z ≤ halfDist j.x j.z := by
    linear_combination j.due_nonneg + j.due_eq + halfDist_nonneg j.p j.z
  exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp h

lemma sq_le_miss (hx : j.x ∈ D.d.dom) : dist j.x j.z ^ 2 ≤ 2 * j.miss j.x := by
  have := j.half_le_miss hx
  rw [halfDist, dist_comm] at this
  linarith

lemma h_le : j.h ≤ D.d.h j.z := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ j.ha
  rw [j.horiz_eq]
  exact add_nonneg (add_nonneg (mul_nonneg j.ab_pos.le j.S_nonneg) j.vgap_nonneg)
    (halfDist_nonneg ..)

lemma v_le : j.v ≤ D.d.v j.z := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ j.hb
  rw [j.vert_eq]
  exact add_nonneg (add_nonneg (mul_nonneg j.ab_pos.le j.S_nonneg) j.hgap_nonneg)
    (halfDist_nonneg ..)


lemma le_h (hx : j.x ∈ D.d.dom) : D.d.h j.x ≤ j.h := by
  simpa using! D.d.h.le_M j.ha j.x hx.1

lemma le_v (hx : j.x ∈ D.d.dom) : D.d.v j.x ≤ j.v := by
  simpa using! D.d.v.le_M j.hb j.x hx.2

lemma S_le_miss (hx : j.x ∈ D.d.dom) : j.a * j.b * j.S ≤ j.miss j.x := by
  have := j.ha.le
  have := j.hb.le
  rw [miss, M_eq, val_eq, halfDist_self]
  linear_combination j.a * j.le_h hx + j.b * j.le_v hx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {w : D.X → H}

lemma stable_sq (hw : HS.Trace D.d w 0) (hy : y ∈ D.d.dom) :
    dist (w y) (w j.z) ^ 2 ≤ 4 * j.miss y * (j.S + j.miss y / (j.a * j.b)) := by
  have := hw.stable j.ha j.hb j.x hy
  rwa [HS.above, sub_zero] at this

private lemma quad {t m s d : ℝ} (ht : 0 < t) (hm : 0 ≤ m) (hs : 0 ≤ s)
    (hd : d ^ 2 ≤ 4 * m * (s + m / t^2)) :
    t * d ≤ 2 * m + t^2 * s := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hd (sq_nonneg t)).trans
  calc
    _ = (2 * m + t^2 * s)^2 - (t^2 * s)^2 := by field_simp; ring
    _ ≤ _ := sub_le_self _ (sq_nonneg _)


lemma stable (hw : HS.Trace D.d w 0) (hy : y ∈ D.d.dom)
    {t : ℝ} (ht : 0 < t) (hab : j.a * j.b = t ^ 2) :
    t * dist (w y) (w j.z) ≤ 2 * j.miss y + j.a * j.b * j.S := by
  rw [hab]
  apply quad ht (j.miss_nonneg hy) j.S_nonneg
  rw [← hab]
  exact j.stable_sq hw hy

end OAI.NumberTheory.Langlands.BlochKato.SR.Station
