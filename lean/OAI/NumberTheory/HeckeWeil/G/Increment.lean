module
public import OAI.NumberTheory.HeckeWeil.G.Fee

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR

namespace Increment

variable {X Y : Type*} [Cone X] [Cat Y]

private lemma flow_inc (D E : Tits Y) (p z : Y) {t : ℝ} (ht : 0 ≤ t) :
    t * ((rayPair D z - rayPair D p) - (rayPair E z - rayPair E p)) ≤
      dist (flow D p t) (flow E p t) * dist p z + dist p z ^ 2 / 2 := by
  have h := four_point (flow D p t) (flow E p t) z p
  rw [pair, pair, pair, pair, dist_flow_self _ _ ht, dist_flow_self _ _ ht, dist_comm z] at h
  linarith [dist_sq_flow_le D p z ht, le_dist_sq_flow E p z ht]

variable {R : X → Y} (hR : IsSolar R)
include hR

lemma near (p x : X) {t : ℝ} (ht : 0 ≤ t) :
    dist (flow (hR.dir x) (R p) t) (R (cadd p (dil t x))) ^ 2 ≤
      2 * t * (charge R x (R p) - pair x p) := by
  have i := pair_cadd p (dil t x) x
  rw [pair_comm p, pair_dil_left ht, pair_self, pair_comm (cadd ..)] at i
  have j := pow_le_pow_left₀ dist_nonneg (hR.dist_le p (cadd p (dil t x))) 2
  rw [dist_comm p, dist_cadd_left, size_dil ht] at j
  refine (dist_sq_flow_le _ _ _ ht).trans ?_
  rw [hR.rayPair_dir, hR.speed]
  linarith [mul_le_mul_of_nonneg_left (i.trans (hR.pair_le_charge ..)) ht]

private lemma near' (p x : X) {L : ℝ} (hL : 0 < L) (r : ℝ) :
    dist (flow (hR.dir x) (R p) (L ^ 2)) (R (cadd p (dil (L ^ 2) x))) * r ≤
      L * ((charge R x (R p) - pair x p) + r ^ 2 / 2) := by
  apply le_of_mul_le_mul_left _ hL
  linarith [near hR p x (sq_nonneg L), sq_nonneg
    (dist (flow (hR.dir x) (R p) (L ^ 2)) (R (cadd p (dil (L ^ 2) x))) - L * r)]

omit hR in
private lemma scalar (d r L : ℝ) (hL : 1 ≤ L) :
    d * r + r ^ 2 / 2 ≤ L * (r ^ 2 + d ^ 2) := by
  linarith [sq_nonneg (d - r), sq_nonneg d, mul_le_mul_of_nonneg_right hL
    (add_nonneg (sq_nonneg r) (sq_nonneg d))]

lemma variation (p x y : X) (z : Y) {L : ℝ} (hL : 1 ≤ L) :
    L * ((charge R x z - charge R x (R p)) - (charge R y z - charge R y (R p))) ≤
      (charge R x (R p) - pair x p) + (charge R y (R p) - pair y p) +
      2 * dist (R p) z ^ 2 +
      dist (cadd p (dil (L ^ 2) x)) (cadd p (dil (L ^ 2) y)) ^ 2 := by
  have pos := zero_lt_one.trans_le hL
  apply le_of_mul_le_mul_left _ pos
  have i := flow_inc (hR.dir x) (hR.dir y) (R p) z (sq_nonneg L)
  rw [hR.rayPair_dir, hR.rayPair_dir] at i
  let f (a : X) := flow (hR.dir a) (R p) (L ^ 2)
  let g (a : X) := cadd p (dil (L ^ 2) a)
  let r := dist (R p) z
  have j := dist_triangle4 (f x) (R (g x)) (R (g y)) (f y)
  rw [dist_comm (R (g y)) (f y)] at j
  have hr : 0 ≤ r := dist_nonneg
  linarith [near' hR p x pos r, near' hR p y pos r, scalar (dist (g x) (g y)) r L hL,
    mul_le_mul_of_nonneg_right j hr,
    mul_le_mul_of_nonneg_right (hR.dist_le (g x) (g y)) hr]

end Increment

namespace Bare
open Finset Filter
open scoped Topology BigOperators

variable {P : Type} {ν : P → ℝ} (S : Bare ν) (s : Finset P) {A B : S.F}

/-- Fee with basepoint and its solar image. -/
def gain (x p : S.X A) : ℝ := S.fee s x p (fun v => S.R v p)

lemma variation (p x y m : S.X A) (z : ∀ v, S.Y v A) {L : ℝ} (hL : 1 ≤ L) :
    L * ((S.fee s x m z - S.gain s x p) - (S.fee s y m z - S.gain s y p)) ≤
      S.gain s x p + S.gain s y p +
      (∑ v ∈ s, ν v * (2 * dist (S.R v p) (z v) ^ 2 + 2 * dist p m ^ 2)) +
      (∑ v ∈ s, 2 * ν v) * dist (cadd p (dil (L ^ 2) x)) (cadd p (dil (L ^ 2) y)) ^ 2 := by
  simp only [gain, fee, ← sum_sub_distrib, sum_mul, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun v _ => ?_
  have g := Increment.variation isSolar_id p y x m hL
  simp only [charge_id, id_eq, dist_comm (cadd _ (dil _ y))] at g
  have l := Increment.variation (S.solar v).toIsSolar p x y (z v) hL
  linarith [mul_le_mul_of_nonneg_left (add_le_add l g) (S.pos v).le]

lemma gain_nonneg (x p : S.X A) : 0 ≤ S.gain s x p := S.fee_nonneg ..

lemma gain_subset {t} (h : s ⊆ t) (x p : S.X A) :
    S.gain s x p ≤ S.gain t x p :=
  sum_le_sum_of_subset_of_nonneg h fun v _ _ =>
    mul_nonneg (S.pos v).le (sub_nonneg.mpr ((S.solar v).pair_le_charge ..))

lemma continuous_gain (x : S.X A) : Continuous (S.gain s x) :=
  continuous_iff_continuousAt.mpr fun p =>
    S.tendsto_fee s tendsto_const_nhds tendsto_id (fun v => (S.solar v).continuous.tendsto p)

lemma gain_zero (p : S.X A) : S.gain s 0 p = 0 := S.fee_zero ..

lemma gain_zero_right (x : S.X A) : S.gain s x 0 = 0 := by
  simp only [gain, R_zero]
  exact S.fee_ref_zero ..

lemma gain_shift (x p : S.X A) (t : ℝ) : S.gain s x (shift p t) = S.gain s x p := by
  simp only [gain, R_shift, fee_ref_shift]

lemma gain_anchor (x : S.X A) (t : ℝ) : S.gain s x (anchor t) = 0 :=
  (S.gain_shift ..).trans (S.gain_zero_right ..)

lemma gain_ten (x p : S.X A) (y q : S.X B) :
    S.gain s (x ⊗ᵍ y) (p ⊗ᵍ q) = S.gain s x p + S.gain s y q := by
  simp only [gain, R_ten]
  rw [S.fee_ten _ _ _ (fun v => S.len_R v p) (fun v => S.len_R v q)]

lemma gain_stack (I : Slots) (x p : I → S.X A) :
    S.gain s (stack I x) (stack I p) = 𝔼 i, S.gain s (x i) (p i) := by
  simp only [gain, R_stack]
  rw [S.fee_stack s I x p (fun i v => S.R v (p i))]

lemma gain_mono (x p : S.X A) {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) :
    S.gain s x (dil t p) ≤ S.gain s x (dil u p) := by
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (S.pos v).le
  rw [pair_dil_right ht, pair_dil_right (ht.trans h)]
  have k := (S.solar v).charge_flow_ge x p (((S.solar v).dir p) t) (sub_nonneg.mpr h)
  rw [flow_apply _ ht (sub_nonneg.mpr h), add_sub_cancel,
    (S.solar v).dir_apply, (S.solar v).dir_apply] at k
  linarith

end OAI.NumberTheory.HeckeWeil.G.Bare
