module
public import OAI.NumberTheory.BSD.RADCOM.C13.Amp.BoostDefs
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross
import Mathlib.Tactic.Module
import Mathlib.Algebra.Order.Archimedean.Real.Basic

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Amp

open QMat Function

variable {d : ℕ}

/-- Marker-width lower bounds. -/
abbrev Above (t : ℚ) (a : Fin d → ℚ) := ∀ i, t < a i

lemma Above.update {a : Fin d → ℚ} {t} (h : Above t a)
    (i) {b} (hb : t < b) : Above t (update a i b) := by
  intro j
  by_cases hj : j = i
  · simpa [hj]
  · simpa [hj] using h j

variable (M : Marks d) (A H : Fin d → ℚ) (i : Fin d)

private lemma center (a w t : ℚ) :
    M.center (update A i a) (update H i w) (update 0 i t) =
      M.diag (update A i 0) (update H i 0) +
      a • (unitRow (M.Y i) - t • unitRow M.vl).sq +
      w • (unitRow (M.Z i) - t • unitRow (M.vr i)).sq := by
  rw [M.center_update_t, update_self, update_self, Marks.center_zero]
  simp only [Pi.zero_apply, zero_smul, sub_zero, M.diag_update_y, M.diag_update_z]
  module

private lemma vert (y l : QRow ℕ) (a b h : ℚ) :
    (a*b*(a-b)*h^2) • l.sq + a • (y - (b*h) • l).sq =
      b • (y - (a*h) • l).sq + (a-b) • y.sq := by
  simp only [QMat.sq_sub, sq_rat_smul, cross_rat_smul]
  module

private lemma horiz (z m : QRow ℕ) (w a b δ n : ℚ) :
    w • (z - (b*(δ*n)) • m).sq +
      δ • (z - ((w*(a-b)+δ*a)*n) • m).sq =
      (w*(w+δ)*δ*(a-b)^2*n^2) • m.sq + (w+δ) • (z - (a*(δ*n)) • m).sq := by
  simp only [QMat.sq_sub, sq_rat_smul, cross_rat_smul]
  module

private lemma dominate (z m : QRow ℕ) {δ : ℚ} (h : 0 < δ) (k : ℚ) :
    (3 : ℝ) • (δ • (z - k • m).sq) ≤ (6*δ) • z.sq + (6*δ*k^2) • m.sq := by
  rw [show (3 : ℝ) = ((3 : ℚ) : ℝ) by norm_num, Rat.cast_smul_eq_qsmul]
  apply sub_nonneg.mp
  convert smul_nonneg (show 0 ≤ 3 * δ by positivity) (z - (-k) • m).sq_nonneg using 1
  simp only [QMat.sq_sub, sq_rat_smul, cross_rat_smul]
  module

lemma axis_step (i : ℕ) {q : ℚ} (h : 0 ≤ q) : (q • (unitRow i).sq).Step := by
  rw [sq_unitRow]
  exact (HMat.Step.axis i).rat_smul h

lemma axis_on {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (q : ℚ) :
    (q • (unitRow i).sq).On s := by
  rw [sq_unitRow]
  exact (((HMat.Width.diagId _).mono (by simpa using hi)).rat_smul q).on

private lemma gain {a b w δ : ℚ} {ν : ℝ} (hb : 0 < b) (ha : b < a)
    (hw : 0 < w) (hδ : 0 < δ)
    (ineq : (w : ℝ)*((w : ℝ)+δ) < ν*b*δ) (K : ℝ) :
    ∃ n : ℚ, K ≤ (↑(a*b*(a-b)*(δ*n)^2) : ℝ)*ν - ↑(w*(w+δ)*δ*(a-b)^2*n^2) := by
  let c := ((a : ℝ)-b)*δ*(a*(ν*b*δ) - ((a : ℝ)-b)*(w*((w : ℝ)+δ)))
  have h : 0 < (a : ℝ)-b := sub_pos.mpr (by exact_mod_cast ha)
  have ha' : 0 < (a : ℝ) := by exact_mod_cast hb.trans ha
  have hc : 0 < c := by
    refine mul_pos (by positivity) (sub_pos.mpr ?_)
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))
      (mul_lt_mul_of_pos_left ineq ha')
  obtain ⟨n,hn⟩ := exists_rat_gt (max 1 (K/c))
  refine ⟨n, ?_⟩
  have hn' : K/c ≤ (n : ℝ)^2 :=
    (le_max_right ..).trans (hn.le.trans (le_self_pow₀ ((le_max_left ..).trans hn.le) (by decide)))
  apply ((div_le_iff₀ hc).mp hn').trans_eq
  push_cast
  unfold c
  ring

variable {M A H}

lemma boost (hM : M.Valid) {ta tw a b w δ : ℚ} {ν : ℝ}
    (hb : 0 < b) (ha : b < a) (hw : 0 < w) (hδ : 0 < δ)
    (hA : Above ta (update A i b)) (hH : Above tw (update H i (w+δ)))
    (ineq : (w : ℝ)*((w : ℝ)+δ) < ν*b*δ) :
    Boost M ta tw ν (update A i a) (update H i w)
      (((a-b)/2) • (unitRow (M.Y i)).sq)
      ((6*δ) • (unitRow (M.Z i)).sq) := by
  refine ⟨_, _, hA, hH, fun K => ?_⟩
  obtain ⟨n,hn⟩ := gain hb ha hw hδ ineq K
  have ha' := hb.trans ha
  have h := sub_pos.mpr ha
  let k := (w*(a-b)+δ*a)*n
  have hz := M.Z_mem_all i
  have hm := M.vr_mem_all i
  have ray := ray_center ((hM.color _ hz).trans (hM.color _ hm).symm) k
  refine ⟨i, a*b*(a-b)*(δ*n)^2, w*(w+δ)*δ*(a-b)^2*n^2,
    update 0 i (b*(δ*n)), update 0 i (a*(δ*n)),
    δ • (unitRow (M.Z i) - k • unitRow (M.vr i)).sq,
    (6*δ*k^2) • (unitRow (M.vr i)).sq,
    by positivity, by positivity, hn, ⟨_,_,_,ray,hδ,rfl⟩,
    ((ray.width (cols_center hz hm k)).rat_smul _).on,
    axis_step _ (by positivity), axis_on (M.vr_mem_free i) _,
    ⟨3, by norm_num, dominate _ _ hδ k⟩, ?_⟩
  rw [kick, center, center]
  have combine (D Y Y' Z Z' L R J X : HMat ℕ)
      (v : L + Y = Y' + (a-b) • X) (z : Z + J = R + Z') :
      L - R + (D + Y + Z + J) =
        D + Y' + Z' + ((a-b)/2) • X + ((a-b)/2) • X := by
    rw [add_assoc (D+Y), z, show Y = _ from eq_sub_of_add_eq' v]
    module
  exact combine _ _ _ _ _ _ _ _ _ (vert ..) (horiz ..)

end OAI.NumberTheory.BSD.RADCOM.C13.Amp
