module

public import OAI.NumberTheory.Langlands.EN.RecessionDefs
import OAI.NumberTheory.Langlands.Tits.BusemannPairing
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Solar defect and quantitative recession
P1 sensors:recession.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

variable {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X]

namespace SunMap

variable {Y : Type} [MetricSpace Y] [Zero Y] (R : SunMap X Y) {T : ℝ}

lemma defect_nonneg (hT : 0 < T) (x y : X) : 0 ≤ R.defect T x y :=
  sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) ((div_le_iff₀' hT).mpr
    ((R.dist_le ..).trans (dist_dilate _ _ hT.le).le)) 2)

omit [CAT0Cone X] in
lemma sq_mul_defect (hT : 0 < T) (x y : X) :
    T ^ 2 * R.defect T x y =
      T ^ 2 * dist x y ^ 2 - dist (R (dilate T x)) (R (dilate T y)) ^ 2 := by
  rw [defect, mul_sub, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hT.ne')]

variable [CAT0 Y] [CompleteSpace Y]

lemma dist_sq_le_heatEnergy (hT : 0 ≤ T) (x : X) (z : Y) :
    dist (R (dilate T x)) z ^ 2 ≤ R.heatEnergy T x z := by
  have h := (R.dir x).dist_ray_sq_le 0 z hT
  rw [R.dir_ray, R.dir_speed, dist_comm 0 z] at h
  rw [heatEnergy, J]
  linear_combination h

lemma heatEnergy_nonneg (hT : 0 ≤ T) (x : X) (z : Y) :
    0 ≤ R.heatEnergy T x z := (sq_nonneg _).trans (R.dist_sq_le_heatEnergy hT x z)

lemma J_div_sub_pairing_nonneg (hT : 0 < T) (x y : X) :
    0 ≤ R.J x (R (dilate T y)) / T - pairing x y := by
  rw [sub_nonneg, le_div_iff₀' hT]
  simpa [R.dir_ray] using R.J_dir_ray x y 0 hT.le

lemma J_div_sub_pairing_le_defect (hT : 0 < T) (x y : X) :
    R.J x (R (dilate T y)) / T - pairing x y ≤ R.defect T x y / 2 := by
  have h := R.dist_sq_le_heatEnergy hT.le x (R (dilate T y))
  rw [heatEnergy, R.norm, dist_dilate_zero _ hT.le] at h
  rw [sub_le_iff_le_add, div_le_iff₀ hT, pairing]
  apply le_of_mul_le_mul_left _ hT
  linear_combination h / 2 - R.sq_mul_defect hT x y / 2

-- Estimate J at a test partway from zero to m.
private lemma at_fraction (hT : 0 < T) (x : X) (m : Y) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    s * (T ^ 2 * dist x 0 ^ 2 - dist m (R (dilate T x)) ^ 2 + (1 - s) * dist 0 m ^ 2) ≤
      2 * T * R.J x (interp 0 m s) := by
  have h := (R.dir x).busemann_le_Q 0 (interp 0 m s) hT

  rw [Tits.Q, le_div_iff₀ (by positivity), R.dir_ray, R.dir_speed] at h
  have k := dist_interp_sq_le 0 m (R (dilate T x)) hs hs'
  rw [dist_comm 0 (R _), R.norm, dist_dilate_zero _ hT.le] at k
  rw [J]
  linear_combination h + k

private lemma exists_test_fraction (hT : 0 < T) (x y : X) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ z : Y, T * (s * R.defect T x y / 4 - s ^ 2 * (dist x 0 ^ 2 + dist y 0 ^ 2) / 2)
      ≤ R.J x z + R.J y z - 2 * R.J (interp x y (1/2)) z := by
  have ha : (0 : ℝ) ≤ 1/2 := by norm_num
  have hb : (1/2 : ℝ) ≤ 1 := by norm_num
  let m := interp (R (dilate T x)) (R (dilate T y)) (1/2)
  let M := interp x y (1/2)
  refine ⟨interp 0 m s, ?_⟩
  have h := R.at_fraction hT x m hs hs'
  have k := R.at_fraction hT y m hs hs'
  rw [dist_interp_left _ _ ha hb] at h
  rw [dist_interp_right _ _ ha hb] at k
  have l : R.J M (interp 0 m s) ≤ s * dist 0 m * dist M 0 := by
    have l := (R.dir M).abs_busemann 0 (interp 0 m s)
    rw [dist_comm, dist_interp_left _ _ hs hs', R.dir_speed] at l
    exact (neg_le_abs _).trans l

  have q : dist 0 m ^ 2 ≤ T ^ 2 * (dist x 0 ^ 2 + dist y 0 ^ 2) / 2 := by
    rw [dist_comm]
    refine (dist_interp_sq_le _ _ _ ha hb).trans ?_
    rw [R.norm, R.norm, dist_dilate_zero _ hT.le, dist_dilate_zero _ hT.le]
    apply (sub_le_self _ (by positivity)).trans
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ hT
  linear_combination h / 2 + k / 2 + (2 * T) * l +
    s * sq_nonneg (dist 0 m - T * dist M 0) +
    (s * T ^ 2) * dist_interp_sq_le x y 0 ha hb +
    (s ^ 2) * q + s * R.sq_mul_defect hT x y / 4

lemma exists_test (hT : 0 < T) (x y : X) :
    ∃ z : Y, T * R.defect T x y ^ 2 ≤
      32 * (dist x 0 ^ 2 + dist y 0 ^ 2) * (R.J x z + R.J y z - 2 * R.J (interp x y (1/2)) z) := by
  let B := dist x 0 ^ 2 + dist y 0 ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  have hd : R.defect T x y ≤ 2 * B := by
    apply (sub_le_self _ (sq_nonneg _)).trans
    apply (pow_le_pow_left₀ dist_nonneg (dist_triangle x 0 y) 2).trans
    rw [dist_comm 0]
    dsimp [B]
    linear_combination sq_nonneg (dist x 0 - dist y 0)
  have hd0 := R.defect_nonneg hT x y
  change ∃ z : Y, T * R.defect T x y ^ 2 ≤ 32 * B * _
  rcases hB.eq_or_lt with h|h
  · have : R.defect T x y = 0 := by linarith
    exact ⟨0, by simp [this, ← h]⟩
  · let s := R.defect T x y / (4 * B)
    have hp : 0 < 4 * B := by positivity
    obtain ⟨z, hz⟩ := R.exists_test_fraction hT x y (s := s)
      (div_nonneg hd0 hp.le) ((div_le_iff₀ hp).mpr (by linarith))
    refine ⟨z, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hz (by positivity))⟩
    rw [show R.defect T x y = s * (4 * B) from (div_mul_cancel₀ _ hp.ne').symm]
    dsimp only [B]
    ring

end SunMap

namespace CostConvex

variable {V : Type} {Y : V → Type} [∀ v, MetricSpace (Y v)] [∀ v, Zero (Y v)]
  {wt : V → ℝ} {height : X → EReal} {R : ∀ v, SunMap X (Y v)}
  {x y : X} {a b : ℝ}

omit [CAT0Cone X] in
lemma interp_budget (h : CostConvex wt height R)
    (hx : height x ≤ a) (hy : height y ≤ b) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (s : Finset V) (z : ∀ v, Y v) :
    height (interp x y t) ≤ ↑((1 - t) * a + t * b -
      ∑ v ∈ s, wt v * ((1-t) * (R v).J x (z v) + t * (R v).J y (z v)
        - (R v).J (interp x y t) (z v))) := by
  let f (x : X) := ∑ v ∈ s, wt v * (R v).J x (z v)
  have ha : baseCost wt height R s z x ≤ ↑(a - f x) := by
    rw [baseCost, EReal.coe_sub]
    exact add_le_add hx le_rfl
  have hb : baseCost wt height R s z y ≤ ↑(b - f y) := by
    rw [baseCost, EReal.coe_sub]
    exact add_le_add hy le_rfl
  have hm := h s z ha hb ht ht'
  rw [baseCost] at hm
  have k := add_le_add hm (le_refl (f (interp x y t) : EReal))
  rw [EReal.sub_add_cancel, ← EReal.coe_add] at k
  convert k using 2
  simp_rw [mul_sub, mul_add, mul_left_comm (wt _) (1-t), mul_left_comm (wt _) t,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp [f]
  ring

variable [∀ v, CAT0 (Y v)] [∀ v, CompleteSpace (Y v)]

/-- Quantitative recession inequality. The height terms are upper bounds for
`x` and `y`, and a lower bound for the midpoint. With homogeneous height, twice
the height of the midpoint is the height of the cone sum. -/
theorem recession_bound (h : CostConvex wt height R)
    (hx : height x ≤ a) (hy : height y ≤ b) {c : ℝ}
    (hm : ↑c ≤ height (interp x y (1/2)))
    (s : Finset V) (hw : ∀ v ∈ s, 0 ≤ wt v) (T : V → ℝ) (hT : ∀ v ∈ s, 0 < T v) :
    ∑ v ∈ s, wt v * T v * (R v).defect (T v) x y ^ 2 ≤
      32 * (dist x 0 ^ 2 + dist y 0 ^ 2) * (a + b - 2*c) := by
  choose! z hz using (fun v hv ↦ (R v).exists_test (hT v hv) x y)
  have p := EReal.coe_le_coe_iff.mp
    (hm.trans (h.interp_budget hx hy (by norm_num) (by norm_num) s z))
  let d (v : V) := (1 - 1/2) * (R v).J x (z v) + 1/2 * (R v).J y (z v) -
    (R v).J (interp x y (1/2)) (z v)
  have q : 2 * (∑ v ∈ s, wt v * d v) ≤ a + b - 2*c := by
    dsimp only [d]
    linear_combination 2 * p

  refine le_trans ?_ (mul_le_mul_of_nonneg_left q (by positivity))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (hz v hv) (hw v hv))
    (le_of_eq (by dsimp only [d]; ring))

lemma dist_sun_clear (h : CostConvex wt height R) (hn : ∀ z, 0 ≤ height z)
    (hx : height x = 0) (hy : height y = 0) {v : V} (hv : 0 < wt v) :
    dist (R v x) (R v y) = dist x y := by
  have p := h.recession_bound (a := 0) (b := 0) (c := 0) (x := x) (y := y)
    (by simp [hx]) (by simp [hy]) (by simpa using hn _)
    {v} (by simp [hv.le]) (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
  have q : (R v).defect 1 x y ^ 2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ hv
    simpa using p
  have d := sq_eq_zero_iff.mp (q.antisymm (sq_nonneg _))
  simp only [SunMap.defect, one_dilate, div_one, sub_eq_zero] at d
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp d.symm

end CostConvex

end OAI.NumberTheory.Langlands.EN
