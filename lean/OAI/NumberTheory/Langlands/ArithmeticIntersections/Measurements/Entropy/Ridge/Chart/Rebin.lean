module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Chart.Coarse
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Rebidding at a coarser chart

Enlarge each band by a tiny fixed relative amount, and send every
request to one of these coarser-grid requests. This preserves the
packs (and bin allowances), and changes the charge by a controlled
amount. That amount accounts for band length, uncovered boundary,
and the very small change in the reassembly remainder.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Chart

open Filter Finset
open Real (log)
open scoped Topology


variable {J : ℕ} (T : Chart J) {M : ℝ}

theorem one_le_prod (hM : 1 ≤ M) : 1 ≤ T.m * M :=
  one_le_mul_of_one_le_of_one_le T.one_le hM

theorem z_one (hM : 1 ≤ M) (i) : 1 ≤ T.z M i :=
  one_le_slope (T.one_le_prod hM) _ _

theorem z_pos (hM : 1 ≤ M) (i) : 0 < T.z M i :=
  zero_lt_one.trans_le (T.z_one hM i)

theorem z_strictMono (hM : 1 ≤ M) : StrictMono (T.z M) :=
  slope_strictMono (T.one_le_prod hM) T.pos

theorem start (hM : 1 ≤ M) {j} (hj : j < J) : alpha J j * M ≤ T.z M (T.g j) :=
  (mul_le_mul_of_nonneg_right (T.starts hj) (zero_le_one.trans hM)).trans_eq (by
    unfold z slope; ring)

theorem first_sq {j} (hj : j < J) : T.g j < T.H ^ 2 := by
  rw [sq]
  exact (T.first hj).trans_le (Nat.le_mul_of_pos_right _ T.pos)

private theorem ratio (hM : 1 ≤ M) (i) : T.z M (i+1) ≤ 2 * T.z M i := by
  have h : alpha T.H 1 ≤ 2 :=
    (alpha_strictMono T.pos |>.monotone T.pos).trans_eq (alpha_self T.pos)
  have e : alpha T.H (i+1) = alpha T.H 1 * alpha T.H i := by
    unfold alpha; push_cast; rw [← Real.exp_add]; congr 1; ring
  have ez : T.z M (i+1) = alpha T.H 1 * T.z M i := by
    unfold z slope; rw [e]; ring
  exact ez.trans_le (mul_le_mul_of_nonneg_right h (T.z_pos hM i).le)

private def weight (M : ℝ) (j : ℕ) : ℝ :=
  let z := T.z M
  (∑ i ∈ T.bins j, z (i+1) * aperture (z i) (z (i+1))) + 1/(2*z (T.H^2))

private theorem weight_le (hM : 1 ≤ M) {j} (hj : j < J) :
    T.weight M j ≤ 1 / M := by
  have M0 := zero_lt_one.trans_le hM
  have h i : T.z M (i+1) * aperture (T.z M i) (T.z M (i+1)) ≤
      1 / T.z M i - 1 / T.z M (i+1) := by
    have hl := T.z_pos hM i
    have hh := T.z_strictMono hM (Nat.lt_succ_self i)
    refine (mul_le_mul_of_nonneg_right (T.ratio hM i) (aperture_pos hl hh).le).trans ?_
    linarith [mul_aperture_le hl hh]
  refine (add_le_add_left (sum_le_sum (s := T.bins j) fun i _ => h i) _).trans ?_
  have e := congrArg Neg.neg (sum_Ico_sub (fun i => 1 / T.z M i) (T.first_sq hj).le)
  simp only [← sum_neg_distrib, neg_sub] at e
  rw [bins, e]
  have l := T.z_pos hM (T.H^2)
  have k := (le_mul_of_one_le_left M0.le (one_le_alpha J j)).trans (T.start hM hj)
  linarith [one_div_le_one_div_of_le M0 k, one_div_le_one_div_of_le l (show _ ≤ 2*T.z M (T.H^2) by linarith)]

private def rim (M : ℝ) (j : ℕ) : ℝ :=
  1 / (2 * alpha J j * M) - 1 / (2 * T.z M (T.g j))

private theorem rim_bounds (hT : T.Near) (hM : 1 ≤ M) {j} (hj : j < J) :
    0 ≤ T.rim M j ∧ T.rim M j ≤ (T.m - 1) * (1/M) := by
  let z := T.z M (T.g j)
  let b := alpha J j * M
  have M0 := zero_lt_one.trans_le hM
  have m0 := zero_lt_one.trans_le T.one_le
  have Mb : M ≤ b := le_mul_of_one_le_left M0.le (one_le_alpha ..)
  have bz : b ≤ z := T.start hM hj
  have b0 := M0.trans_le Mb
  have z0 := b0.trans_le bz
  have h : z ≤ T.m * b := by
    unfold b z Chart.z slope
    rw [mul_assoc, mul_comm M]
    gcongr
    exact hT.lower hj
  rw [rim, mul_assoc]
  change 0 ≤ 1 / (2*b) - 1 / (2*z) ∧ _
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by gcongr))
  · calc
      _ ≤ T.m / (2*z) - 1 / (2*z) :=
        sub_le_sub ((div_le_div_iff₀ (show 0 < 2*b by positivity)
          (by positivity)).mpr (by linarith)) le_rfl
      _ = (T.m - 1) * (1 / (2*z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le M0 (by linarith)) (sub_nonneg.mpr T.one_le)

variable {d R CI ℓ : ℝ} {q N : ℕ}

/-- Absolute-error modulus for coarsening. -/
def slip (d R CI m : ℝ) : ℝ :=
  R * CI * (log m + d * (1 + CI) * (m - 1))


private theorem delta (d R CI ℓ M) (q N : ℕ) (Y) (j) :
    T.cost d R CI ℓ M q N (Y ∘ T.g) j -
      charge d R CI (ℓ + log T.m) (T.m * M) T.H q N Y (T.g j) =
    R * CI * q * ((q * log T.m) * T.weight M j +
      (d * log (1 + 2 * (T.H:ℝ)^2) + (d * log N - q * ℓ)) * T.rim M j) := by
  let v := R * CI * q
  let a := (q:ℝ) * log T.m
  let k := d * log N - q * ℓ
  let k' := d * log N - q * (ℓ + log T.m)
  let l := d * log (1 + 2 * (T.H:ℝ)^2)
  let z := T.z M
  let w i := z (i+1) * aperture (z i) (z (i+1))
  let y := Y (T.g j)
  let F (k : ℝ) i := ((y i).height +
    R * (CI * q * z (i+1)) * (k - (y i).entropy)) * aperture (z i) (z (i+1))
  let u := 2 * alpha J j * M
  let t := 2 * z (T.H ^ 2)
  let s := 2 * z (T.g j)
  let b := T.bins j
  have hk : k' = k - a := by unfold k' k a; ring
  have hf i : F k i - F k' i = v * a * w i := by rw [hk]; unfold F v w; ring
  have hs : 2 * alpha T.H (T.g j) * (T.m * M) = s := by unfold s z Chart.z slope; ring
  rw [charge]
  rw [hs]
  change (b.sum (F k) + v * (l / u + k * (1/u - 1/s + 1/t))) -
      (b.sum (F k') + v * (l / s + k'/t)) =
    v * (a * (b.sum w + 1/t) + (l+k) * (1/u-1/s))
  rw [add_sub_add_comm, ← sum_sub_distrib]
  rw [sum_congr rfl (fun i _ => hf i)]
  rw [← mul_sum, hk]
  ring

theorem cost_le (hT : T.Near) (hd : 1 ≤ d) (hR : 1 ≤ R) (hc : 1 ≤ CI) (hℓ : 0 ≤ ℓ)
    (hl : log (1 + 2 * (T.H:ℝ)^2) ≤ q) (hn : log (N:ℝ) ≤ CI * q)
    (hM : 1 ≤ M) (Y) {j} (hj : j < J) :
    T.cost d R CI ℓ M q N (Y ∘ T.g) j ≤
      charge d R CI (ℓ + log T.m) (T.m * M) T.H q N Y (T.g j) +
      (q : ℝ)^2/M * slip d R CI T.m := by
  have d0 := zero_le_one.trans hd
  have R0 := zero_le_one.trans hR
  have c0 := zero_le_one.trans hc
  have lm := Real.log_nonneg T.one_le
  obtain ⟨lo, hi⟩ := T.rim_bounds hT hM hj
  rw [← sub_le_iff_le_add', delta]
  calc
    _ ≤ R * CI * q * ((q * log T.m) * (1/M) +
        (d * q + d * (CI * q)) * ((T.m - 1) * (1/M))) := by
      gcongr ?_ * (?_ + ?_)
      · exact mul_le_mul_of_nonneg_left (T.weight_le hM hj) (by positivity)
      · refine mul_le_mul ?_ hi lo (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hl d0)
          ((sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left hn d0))
    _ = _ := by unfold slip; ring

theorem good_coarse (hT : T.Near) {a b : ℝ} (ha : 0 < a) (hb : a < b)
    (hM : 1 ≤ M) (hq : 0 < q) (hN : 0 < N) {C} (S : Model d C) {Y}
    (h : Choice S.pack a (b*T.m) (T.m*M) T.H q N Y) :
    T.Good S.pack a b M q N (Y ∘ T.g) := by
  intro j hj i hi
  have hy := h _ (T.first hj) i hi
  let v := T.z M i
  let w := T.z M (i+1)
  let x := alpha J j
  let y := alpha T.H (T.g j)
  have xv : 0 < x := alpha_pos ..
  have yv : 0 < y := alpha_pos ..
  have hv : 1 ≤ v := T.z_one hM _
  have vw : v < w := T.z_strictMono hM (Nat.lt_succ_self _)
  have v0 := zero_lt_one.trans_le hv
  have w0 := v0.trans vw
  have low : y*a/w ≤ x*a/w := by
    gcongr
    exact hT.lower hj
  have band : x*a/w < x*b/v :=
    (div_le_div_of_nonneg_left (by positivity) v0 vw.le).trans_lt (by gcongr)
  have high : x*b/v ≤ y*(b*T.m)/v := by
    rw [show y*(b*T.m) = (T.m*y)*b by ring]
    have := ha.trans hb
    gcongr
    exact T.starts hj
  exact S.weaken ⟨hv, vw, hq, by positivity, low.trans_lt (band.trans_le high), hN⟩ hy
    hq le_rfl low band high

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Chart
