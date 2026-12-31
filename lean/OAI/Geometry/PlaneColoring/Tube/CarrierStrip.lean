module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Module

/-!
# Collapsing a collar along part of a circle

Inside an open zone near a circular arc, use a width `w·` positive
precisely there and tapering quadratically. With `d` signed depth,
collapse the band `0 ≤ d ≤ w` to the circle. Continue the
projection into the rest of the shape by displacement normally
outward by exactly `w`, where `w` uses the (pre-projection)
site itself, not its foot-point. Taking `w` Lipschitz/2 ensures
this remaining core maps bijectively to the original shape.
-/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology Metric NormedSpace
namespace OAI.Geometry.PlaneColoring.Tube

structure Strip (ε : ℝ) where
  pos : 0 < ε
  c : ℂ
  sign : ℝ
  sign_eq : sign = 1 ∨ sign = -1
  zone : Set ℂ
  open_zone : IsOpen zone
  half_lt ⦃x⦄ : x ∈ zone → 1/2 < dist x c

namespace Strip
variable {ε : ℝ} (S : Strip ε) {x y : ℂ}

def d (x : ℂ) : ℝ := S.sign * (dist x S.c - 1)
def v (x : ℂ) : ℂ := S.sign • NormedSpace.normalize (x - S.c)
def size (x : ℂ) : ℝ := min 1 (infDist x S.zoneᶜ)
def k (_S : Strip ε) : ℝ := min 1 ε / 4
def w (x : ℂ) : ℝ := S.k * S.size x ^ 2

def shift (x : ℂ) : ℝ := min (S.w x) (max (S.d x) 0)

def move (x : ℂ) : ℂ := x - S.shift x • S.v x

lemma c_not : S.c ∉ S.zone := by
  intro h
  have := S.half_lt h
  rw [dist_self] at this
  linarith

lemma size_nonneg (x) : 0 ≤ S.size x := le_min zero_le_one infDist_nonneg
lemma size_le (x) : S.size x ≤ 1 := min_le_left ..

lemma size_lip (x y) : |S.size x - S.size y| ≤ dist x y := by
  refine (abs_min_sub_min_le_max ..).trans (max_le (by simp) ?_)
  simpa [Real.dist_eq] using (lipschitz_infDist_pt S.zoneᶜ).dist_le_mul x y

lemma k_pos : 0 < S.k :=
  div_pos (lt_min zero_lt_one S.pos) (by norm_num)
lemma k_lt : S.k < ε := by
  unfold k; linarith [min_le_right 1 ε,S.pos]
lemma k_le : S.k ≤ 1/4 := by
  unfold k; linarith [min_le_left 1 ε]

lemma w_nonneg (x) : 0 ≤ S.w x := mul_nonneg S.k_pos.le (sq_nonneg _)
lemma w_le (x) : S.w x ≤ S.k := by
  apply mul_le_of_le_one_right S.k_pos.le
  nlinarith [S.size_le x,S.size_nonneg x]

lemma w_pos (hx : x ∈ S.zone) : 0 < S.w x := by
  apply mul_pos S.k_pos
  apply pow_pos
  exact lt_min zero_lt_one
    ((S.open_zone.isClosed_compl.notMem_iff_infDist_pos ⟨_, S.c_not⟩).mp (not_not.mpr hx))

lemma w_zero (hx : x ∉ S.zone) : S.w x = 0 := by
  simp [w,size,infDist_zero_of_mem (show x ∈ S.zoneᶜ from hx)]

lemma w_lip (x y) : |S.w x - S.w y| ≤ dist x y / 2 := by
  rw [w,w,← mul_sub,sq_sub_sq,abs_mul,abs_mul,abs_of_pos S.k_pos]
  have h : |S.size x + S.size y| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (S.size_nonneg _) (S.size_nonneg _))]
    linarith [S.size_le x,S.size_le y]
  apply (mul_le_mul S.k_le (mul_le_mul h (S.size_lip x y) (abs_nonneg _) (by norm_num))
    (by positivity) (by norm_num)).trans
  exact le_of_eq (by ring)

lemma shift_zero (hx : x ∉ S.zone) : S.shift x = 0 := by
  rw [shift,S.w_zero hx,min_eq_left (le_max_right ..)]

lemma shift_le (x) : S.shift x ≤ S.w x := min_le_left ..
lemma shift_nonneg (x) : 0 ≤ S.shift x := le_min (S.w_nonneg x) (le_max_right ..)

lemma outside (hx : x ∉ S.zone) : S.move x = x := by
  rw [move,S.shift_zero hx,zero_smul,sub_zero]

lemma dir_norm (hx : x ∈ S.zone) :
    ‖NormedSpace.normalize (x - S.c)‖ = 1 :=
  norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr (by rintro rfl; exact S.c_not hx))

lemma v_norm (hx : x ∈ S.zone) : ‖S.v x‖ = 1 := by
  rw [v,norm_smul,S.dir_norm hx]
  rcases S.sign_eq with h|h <;> rw [h] <;> simp

lemma dist_le (x) : dist x (S.move x) ≤ S.w x := by
  by_cases hx : x ∈ S.zone
  · rw [move,dist_eq_norm,sub_sub_cancel,norm_smul,S.v_norm hx,mul_one,
      Real.norm_of_nonneg (S.shift_nonneg x)]
    exact S.shift_le x
  · rw [S.outside hx,dist_self]
    exact S.w_nonneg x

lemma close (x) : dist x (S.move x) < ε :=
  (S.dist_le x).trans_lt ((S.w_le x).trans_lt S.k_lt)

lemma taper (hy : y ∉ S.zone) (x) : dist x (S.move x) ≤ dist x y ^ 2 := by
  apply (S.dist_le x).trans
  have hs : S.size x ≤ dist x y :=
    (min_le_right ..).trans (infDist_le_dist_of_mem (show y ∈ S.zoneᶜ from hy))
  exact (mul_le_of_le_one_left (sq_nonneg (S.size x)) (by linarith [S.k_le])).trans
    (pow_le_pow_left₀ (S.size_nonneg x) hs 2)

lemma inside (hx : x ∈ S.zone) : S.move x ∈ S.zone := by
  by_contra h
  have := S.w_lip x (S.move x)
  rw [S.w_zero h, sub_zero, abs_of_nonneg (S.w_nonneg x)] at this
  linarith [S.dist_le x, S.w_pos hx]

lemma continuous_d : Continuous S.d := by unfold d; fun_prop

lemma continuous_w : Continuous S.w :=
  continuous_const.mul ((continuous_const.min (continuous_infDist_pt _)).pow 2)

lemma continuous : Continuous S.move := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = S.c
  · subst x
    apply continuousAt_id.congr
    have : ∀ᶠ y in 𝓝 S.c, y ∈ ball S.c (1/2) :=
      ball_mem_nhds _ (by norm_num)
    filter_upwards [this] with y hy
    exact (S.outside (fun h => (mem_ball.mp hy).not_gt (S.half_lt h))).symm
  have hs : Continuous S.shift := S.continuous_w.min (S.continuous_d.max continuous_const)
  refine continuousAt_id.sub (hs.continuousAt.smul ?_)
  unfold v NormedSpace.normalize
  have : ‖x - S.c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  fun_prop

/-- Normal coordinates. -/
lemma normal (hx : x ∈ S.zone) {t : ℝ} (ht : |t| ≤ S.k) :
    S.d (x + t • S.v x) = S.d x + t ∧ S.v (x + t • S.v x) = S.v x := by
  have hp : 0 < dist x S.c + t * S.sign := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp ht
    rcases S.sign_eq with h|h <;> rw [h] <;> linarith [S.k_le,S.half_lt hx]
  have e : x + t • S.v x - S.c =
      (dist x S.c + t * S.sign) • NormedSpace.normalize (x - S.c) := by
    rw [add_smul,dist_eq_norm,norm_smul_normalize,v,mul_smul]
    abel
  constructor
  · rw [d,d,dist_eq_norm,e,norm_smul,S.dir_norm hx,mul_one,Real.norm_of_nonneg hp.le]
    rcases S.sign_eq with h|h <;> rw [h] <;> ring
  · rw [v,e,normalize_smul_of_pos hp,
      normalize_eq_self_of_norm_eq_one (S.dir_norm hx)]
    rfl

lemma normal_move (x) :
    S.d (S.move x) = S.d x - S.shift x ∧ S.v (S.move x) = S.v x := by
  by_cases hx : x ∈ S.zone
  · rw [move,sub_eq_add_neg,← neg_smul]
    exact S.normal hx (by
      rw [abs_neg,abs_of_nonneg (S.shift_nonneg x)]
      exact (S.shift_le x).trans (S.w_le x))
  · rw [S.outside hx,S.shift_zero hx,sub_zero]; exact ⟨rfl,rfl⟩

lemma d_move_nonneg (hx : 0 ≤ S.d x) : 0 ≤ S.d (S.move x) := by
  rw [(S.normal_move x).1,shift,max_eq_left hx]
  exact sub_nonneg.mpr (min_le_right ..)

lemma d_move_collar (hx : 0 ≤ S.d x) (hc : S.d x ≤ S.w x) : S.d (S.move x) = 0 := by
  rw [(S.normal_move x).1,shift,max_eq_left hx,min_eq_right hc,sub_self]

lemma fixed (hx : S.d x ≤ 0) : S.move x = x := by
  rw [move,shift,max_eq_right hx,min_eq_right (S.w_nonneg x),zero_smul,sub_zero]

lemma move_core (hx : S.w x ≤ S.d x) :
    S.move x = x - S.w x • S.v x := by
  rw [move,shift,min_eq_left (hx.trans (le_max_left ..))]

lemma inj (hx : S.w x ≤ S.d x) (hy : S.w y ≤ S.d y)
    (hxz : x ∈ S.zone) (e : S.move x = S.move y) : x = y := by
  have hv : S.v y = S.v x := by
    rw [← (S.normal_move x).2,e,(S.normal_move y).2]
  rw [S.move_core hx,S.move_core hy,hv,
    sub_eq_sub_iff_sub_eq_sub,← sub_smul] at e
  have hd : dist x y = |S.w x - S.w y| := by
    rw [dist_eq_norm,e,norm_smul,S.v_norm hxz,mul_one]; rfl
  exact dist_le_zero.mp (by linarith [S.w_lip x y])

lemma onto (hy : 0 ≤ S.d y) (hyz : y ∈ S.zone) :
    ∃ x ∈ S.zone, S.w x ≤ S.d x ∧ S.move x = y := by
  let f (t : ℝ) := t - S.w (y + t • S.v y)
  have hf : Continuous f := by
    have := S.continuous_w
    unfold f
    fun_prop
  have h0 : f 0 ≤ 0 := sub_nonpos.mpr (S.w_nonneg _)
  have hk : 0 ≤ f S.k := sub_nonneg.mpr (S.w_le _)
  obtain ⟨t,⟨ht0,htk⟩,he⟩ :=
    intermediate_value_Icc S.k_pos.le hf.continuousOn ⟨h0,hk⟩
  let x := y + t • S.v y
  have hw : S.w x = t := (sub_eq_zero.mp he).symm
  obtain ⟨hd,hv⟩ := S.normal hyz (t := t) (by rw [abs_of_nonneg ht0]; exact htk)
  have hx : S.w x ≤ S.d x := by rw [hw,hd]; linarith
  have e : S.move x = y := by
    rw [S.move_core hx, hw,hv]
    exact add_sub_cancel_right ..
  refine ⟨x,?_,hx,e⟩
  by_contra h
  rw [S.outside h] at e
  exact h (e ▸ hyz)

lemma d_zero_iff : S.d x = 0 ↔ dist x S.c = 1 := by
  have hn : S.sign ≠ 0 := by rcases S.sign_eq with h|h <;> rw [h] <;> norm_num
  rw [d,mul_eq_zero,or_iff_right hn,sub_eq_zero]

end Strip
end OAI.Geometry.PlaneColoring.Tube
