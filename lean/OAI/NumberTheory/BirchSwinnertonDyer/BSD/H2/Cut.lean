module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Solar.Radial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Inds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Score


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2

open CAT

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
    [Zero X] [Based X] [CAT0 X] [IsCone X]
variable {Y : Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Loose Y]
    [Zero Y] [Based Y] [CAT0 Y] [CompleteSpace Y] (R : Solar X Y)

namespace Solar

section
variable {x x' : X} {y y' : Y}

section
omit [Based X] [Based Y]

theorem J_diff_mono (hx : x ≤ x') (hy : y ≤ y') :
    R.J x' y - R.J x y ≤ R.J x' y' - R.J x y' := by
  rw [sub_le_iff_le_add]
  apply R.J_le _ _ (dist 0 y ^ 2 / 2 + dist 0 y' ^ 2 / 2)
  intro t ht
  have h := dist_sq_sort (R (scale t x)) (R (scale t x')) y' y
  have m := R.monotone (scale_mono t hx)
  rw [inf_eq_left.mpr m, inf_eq_right.mpr hy, sup_eq_right.mpr m, sup_eq_left.mpr hy] at h
  have e := R.J_le_pair ht x y'
  have a := R.pair_le_J ht x y
  have b := R.pair_le_J ht x' y'
  simp only [pair] at e a b ⊢
  linarith only [e,a,b,h]

theorem J_mono_right (hx : 0 ≤ x) (hy : y ≤ y') : R.J x y ≤ R.J x y' := by
  simpa using R.J_diff_mono hx hy

theorem J_mono_left (hx : x ≤ x') (hy : 0 ≤ y) : R.J x y ≤ R.J x' y := by
  simpa using R.J_diff_mono hx hy

end

theorem J_incr_left {b : ℝ} (hx : x ≤ x') (hy : y ≤ shift b 0) :
    R.J x' y - R.J x y ≤ b * (vol x' - vol x) := by
  calc
    _ ≤ _ := R.J_diff_mono hx hy
    _ = _ := by simp [J_shift_right,mul_sub]

theorem J_incr_right {b : ℝ} (hx : x ≤ shift b 0) (hy : y ≤ y') :
    R.J x y' - R.J x y ≤ b * (vol y' - vol y) := by
  have h := R.J_diff_mono hx hy
  simp [J_shift_left] at h
  linarith

theorem J_ind_of_le {H : ℝ} (hx : IsInd x) (hH : 0 ≤ H)
    (hy : 0 ≤ y) (hy' : y ≤ R (scale H x)) :
    R.J x y = vol y := by
  apply le_antisymm
  · simpa using R.J_incr_right hx.le hy
  · have k := R.J_incr_right hx.le hy'
    have p := R.pair_le_map x (scale H x)
    rw [pair_scale_right hH,pair_self,hx.dist_sq] at p
    rw [vol_map,vol_scale hH] at k
    linarith

end

end Solar

variable [CompleteSpace X] [Tight X]

theorem IsInd.scale_clip {x : X} (hx : IsInd x)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    scale t x ⊓ shift s 0 = scale s x := by
  rcases hs.eq_or_lt with rfl|hs
  · simp [scale_nonneg t hx.nonneg]
  have ht := hs.trans_le hst
  let u : Inds X := ⟨x,hx⟩
  change scale t u.val ⊓ shift s 0 = scale s u.val
  apply score_injective
  apply P2.Score.ext
  intro a
  rw [score_inf,score_scalar,P2.Score.level_inf,P2.Score.level_const,level_score,level_score,
    threshold_scale _ ht,threshold_scale _ hs,threshold_ind,threshold_ind]
  simp only [div_le_iff₀ ht,div_le_iff₀ hs,
    zero_mul,one_mul]
  by_cases h : a ≤ s
  · simp [h,h.trans hst]
  · have e := hs.trans (not_le.mp h)
    simp [h,e.not_ge]

namespace Solar

variable {x : X} {z : Y}

omit [Based Y] in
theorem J_clip {H : ℝ} (hx : IsInd x) (hH : 0 ≤ H)
    (hz : z ≤ shift H 0) :
    R.J x (R (scale H x) ⊓ z) = R.J x z := by
  let c := R (scale H x) ⊓ z
  refine le_antisymm (R.J_mono_right hx.nonneg inf_le_right) ?_
  apply R.J_le _ _ (dist 0 z ^ 2 / 2)
  intro t ht
  have hd : dist (R (scale t x)) c ≤ dist (R (scale t x)) z := by
    rcases le_total t H with h|h
    · have k := R.monotone (scale_mono_nonneg hx.nonneg h)
      simpa [c, k] using dist_inf_left_le (R (scale H x)) (R (scale t x)) z
    · have e : c = R (scale t x) ⊓ z := by
        unfold c
        rw [← hx.scale_clip hH h,R.map_inf_const,inf_assoc,inf_eq_right.mpr hz]
      rw [e]
      exact dist_inf_self_le ..
  change _ ≤ t * R.J x c + _
  have k := R.pair_le_J ht x c
  simp only [pair] at k ⊢
  linarith only [k,pow_le_pow_left₀ dist_nonneg hd 2]

theorem J_ind {H : ℝ} (hx : IsInd x) (hH : 0 ≤ H)
    (hz : 0 ≤ z) (hz' : z ≤ shift H 0) :
    R.J x z = vol (R (scale H x) ⊓ z) := by
  rw [← R.J_clip hx hH hz']
  refine R.J_ind_of_le hx hH (le_inf ?_ hz) inf_le_left
  simpa using R.monotone (scale_nonneg H hx.nonneg)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Solar
