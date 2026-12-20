module
public import OAI.NumberTheory.RankCircuits.Leaf.Normal
import OAI.NumberTheory.RankCircuits.Cash
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Normal
open ProbabilityTheory MeasureTheory

local notation "ν" => gaussianReal 0 1

def curve (s x : ℝ) := (ν).real (Set.Ici (-x/s))

theorem curve_bounds (s x) : 0 ≤ curve s x ∧ curve s x ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem curve_mono {s} (hs : 0 < s) : Monotone (curve s) :=
  fun _ _ h => measureReal_mono (Set.Ici_subset_Ici.mpr
    (div_le_div_of_nonneg_right (neg_le_neg h) hs.le))

private theorem density : ν ≤ volume := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  refine le_trans (b := volume.withDensity 1) (withDensity_mono ?_) (by simp)
  refine Filter.Eventually.of_forall fun x => ?_
  change ENNReal.ofReal _ ≤ 1
  rw [ENNReal.ofReal_le_one, gaussianPDFReal]
  simp
  apply OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (by cash [Real.two_le_pi]) (by positivity)
  rw [Real.exp_le_one_iff]
  cash

private theorem strip {a b : ℝ} (h : a ≤ b) :
    (ν).real (Set.Icc a b) ≤ min 1 (b - a) := by
  apply le_min measureReal_le_one
  rw [← Real.volume_real_Icc_of_le h]
  exact ENNReal.toReal_mono (by simp) (density _)

/-- Integrate hinge-square expansion; crossing-zero strip has probability
at most length in standard normal coordinates. -/
theorem taylor {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    |tail s (x+y)^2 - tail s x^2 - (2*y)*owe s x - curve s x * y^2|
      ≤ min 1 (2*|y|/s) * y^2 := by
  have i := (hinge_mem s (x+y)).integrable_sq
  have j := (hinge_mem s x).integrable_sq
  have k := (hinge_integrable s x).const_mul (2*y)
  have l := (integrable_const (μ:=ν) (y^2)).indicator (measurableSet_Ici (a:= -x/s))
  rw [tail_sq,tail_sq,owe,curve,← integral_const_mul,← smul_eq_mul _ (y^2),
    ← integral_indicator_const _ measurableSet_Ici,
    ← integral_sub i j,← integral_sub _ k,← integral_sub _ l]
  swap; exact (i.sub j).sub k
  swap; exact i.sub j
  apply abs_integral_le_integral_abs.trans
  have st := strip (a := (-x-|y|)/s) (b := (-x+|y|)/s)
    (div_le_div_of_nonneg_right (by cash) hs.le)
  rw [show (-x+|y|)/s - (-x-|y|)/s = 2*|y|/s by ring] at st
  apply le_trans _ (mul_le_mul_of_nonneg_right st (sq_nonneg y))
  rw [← smul_eq_mul _ (y^2),← integral_indicator_const _ measurableSet_Icc]
  apply integral_mono (((i.sub j).sub k).sub l).abs ((integrable_const _).indicator measurableSet_Icc)
  intro z
  simp [Set.indicator, div_le_iff₀ hs, le_div_iff₀ hs]
  rw [mul_comm z s,← add_assoc]
  simp only [show -x ≤ s*z ↔ 0 ≤ s*z + x by constructor <;> intro <;> cash,
    show -x ≤ s*z + |y| ↔ -|y| ≤ s*z+x by constructor <;> intro <;> cash, add_comm x (s*z), max_def]
  generalize s*z+x = a
  simp only [← abs_le]
  split_ifs <;> cash [a*(a+2*y),(a+y)^2]

private def scaled (s : ℝ) := Measure.map (s * ·) ν
private instance (s : ℝ) : SFinite (scaled s) := by unfold scaled; infer_instance

private theorem tail_cv (s : ℝ) : Continuous (tail s) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using tail_lip s x s y

private theorem image (s x) :
    tail s x ^ 2 = ∫ z, max (z+x) 0 ^ 2 ∂scaled s := by
  rw [scaled, integral_map (by fun_prop) (by fun_prop), tail_sq]

private theorem combo (s x t u : ℝ) (e : t^2+s^2=u^2) :
    tail u x ^ 2 = ∫ z, tail s (x+t*z) ^ 2 ∂ν := by
  have p : (scaled t).conv (scaled s) = scaled u := by
    simp [scaled, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
    congr
    ext; exact e
  rw [image, ← p,integral_conv]
  · have h z : (∫ y, max (z + y + x) 0 ^ 2 ∂scaled s) = tail s (x+z)^2 := by
      simp [image, add_comm, add_left_comm]
    simp_rw [h]
    have c := tail_cv s
    rw [scaled,integral_map (by fun_prop) (by fun_prop)]
  · rw [p, scaled, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (hinge_mem ..).integrable_sq

def taylorC := 2 * ∫ z, |z|^3 ∂ν

/-- Expansion for variance increase, by `taylor` and Gaussian convolution. -/
theorem heat {s : ℝ} (hs : 0 < s) (x t u : ℝ) (e : t^2+s^2=u^2) :
    |tail u x^2 - tail s x^2 - curve s x * t^2|
      ≤ taylorC * (|t|/s)*t^2 := by
  let D := 2*(|t|/s)*t^2
  let A := 2*t*owe s x
  let B := curve s x * t^2
  let diff z := tail s (x+t*z)^2 - tail s x^2 - A*z - B*z^2
  have err z : |diff z| ≤ D * |z|^3 := by
    rw [show diff z = tail s (x+t*z)^2 - tail s x^2 -
        (2*(t*z))*owe s x - curve s x * (t*z)^2 by unfold diff A B; ring]
    apply (taylor hs x (t*z)).trans
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)) (le_of_eq ?_)
    rw [show |z|^3 = |z| * |z|^2 by ring,sq_abs,abs_mul]
    unfold D; ring
  have htail := tail_cv s
  have integrable : Integrable (fun z => D * |z|^3) ν := by
    have h : MemLp id (↑(3:ℕ)) ν := by
      simpa using memLp_id_gaussianReal (μ:=0) (v:=1) 3
    exact (h.integrable_norm_pow (by decide)).const_mul _
  have i : Integrable diff ν := integrable.mono' (by unfold diff; fun_prop)
    (Filter.Eventually.of_forall err)
  have m : MemLp id 2 ν := by simpa using memLp_id_gaussianReal (μ:=0) (v:=1) 2
  have j : Integrable (fun z => B*z^2) ν := m.integrable_sq.const_mul _
  have k : Integrable (fun z => A*z) ν := (m.integrable (by norm_num)).const_mul _
  have v : ∫ z, z^2 ∂ν = 1 := by
    have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
    simpa using h
  have p z : tail s (x+t*z)^2 = diff z + B*z^2 + A*z + tail s x^2 := by
    unfold diff; ring
  rw [combo _ _ _ _ e]
  simp_rw [p]
  rw [integral_add _ (integrable_const _), integral_add _ k, integral_add i j,
    integral_const_mul, integral_const_mul, integral_id_gaussianReal, v]
  · have h := abs_integral_le_integral_abs.trans (integral_mono i.abs integrable err)
    rw [integral_const_mul] at h
    convert h using 1 <;> simp [B, taylorC, D] ; ring
  · exact i.add j
  · exact (i.add j).add k

end OAI.NumberTheory.RankCircuits.Normal
