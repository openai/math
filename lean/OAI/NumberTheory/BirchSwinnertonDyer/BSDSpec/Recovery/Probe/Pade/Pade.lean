module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Ridge
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade
open FP Filter Metric Finset

/-- The Taylor coefficient at zero. -/
def jc (f : ℂ → ℂ) (k : ℕ) : ℂ := iteratedDeriv k f 0 / k.factorial

variable {f g : ℂ → ℂ} {n : ℕ}

lemma jc_congr (h : f =ᶠ[nhds 0] g) (k : ℕ) :
    jc f k = jc g k := by rw [jc, jc, h.iteratedDeriv_eq]

lemma jc_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    jc (fun z => f z - g z) k = jc f k - jc g k := by
  unfold jc
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

lemma jc_sum {ι : Type*} (s : Finset ι) (p : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, AnalyticAt ℂ (p i) 0) (k : ℕ) :
    jc (fun z => ∑ i ∈ s, p i z) k = ∑ i ∈ s, jc (p i) k := by
  unfold jc
  rw [iteratedDeriv_fun_sum (fun i hi => (h i hi).contDiffAt), sum_div]

lemma jc_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    jc (fun z => f z * g z) k = ∑ j ∈ range (k+1), jc f j * jc g (k-j) := by
  unfold jc
  rw [show (fun z => f z * g z) = f * g from rfl, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, sum_div]
  apply sum_congr rfl
  intro j hj
  rw [Nat.cast_choose ℂ (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

lemma jc_const_mul (c : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    jc (fun z => c * f z) k = c * jc f k := by
  unfold jc; rw [iteratedDeriv_const_mul_field, mul_div_assoc]

lemma norm_jc_le {r M : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hs : ∀ z ∈ closedBall 0 r, ‖f z‖ ≤ M) (k : ℕ) :
    ‖jc f k‖ ≤ M / r ^ k := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
    (hf.differentiableOn.diffContOnCl_ball (Set.Subset.refl _))
    (fun z hz => hs z (sphere_subset_closedBall hz))
  unfold jc
  rw [norm_div, Complex.norm_natCast,
    div_le_iff₀' (by exact_mod_cast k.factorial_pos), ← mul_div_assoc]
  exact h

def B (n : ℕ) (i : ℤ) : ℝ := ((2:ℝ)^n)^i

variable {i j : ℤ}

@[simp] lemma B_one (n) : B n 1 = 2^n := by simp [B]
@[simp] lemma B_zero (n) : B n 0 = 1 := by simp [B]

lemma bp : 0 < B n i := by unfold B; positivity
lemma bm (le : i ≤ j) : B n i ≤ B n j := by
  exact zpow_le_zpow_right₀ (one_le_pow₀ (by norm_num)) le
lemma ba : B n (i+j) = B n i * B n j := zpow_add₀ (by positivity) _ _

lemma bn : n ≤ B n 1 := by
  rw [B_one]; exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
lemma bt (hn : 0 < n) : 2 ≤ B n 1 := by
  rw [B_one]; exact le_self_pow₀ (by norm_num) hn.ne'

lemma bt_mul (hn : 0 < n) : 2 * B n i ≤ B n (i+1) := by
  rw [add_comm, ba]
  exact mul_le_mul_of_nonneg_right (bt hn) bp.le

lemma bsum {m : ℕ} (le : m ≤ n) {f : ℕ → ℂ}
    (h : ∀ j < m, ‖f j‖ ≤ B n i) :
    ‖∑ j ∈ range m, f j‖ ≤ B n (i+1) := by
  apply (norm_sum_le_of_le _ (fun j hj => h j (mem_range.mp hj))).trans
  rw [sum_const, nsmul_eq_mul, card_range, add_comm, ba]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr le).trans bn) bp.le

lemma bmul {x y : ℂ} (hx : ‖x‖ ≤ B n i) (hy : ‖y‖ ≤ B n j) :
    ‖x * y‖ ≤ B n (i+j) := by
  rw [norm_mul, ba]; exact mul_le_mul hx hy (norm_nonneg _) bp.le

lemma bsub (hn : 0 < n) {x y : ℂ} (hx : ‖x‖ ≤ B n i) (hy : ‖y‖ ≤ B n i) :
    ‖x - y‖ ≤ B n (i+1) :=
  (norm_sub_le ..).trans ((add_le_add hx hy).trans (by rw [← two_mul]; exact bt_mul hn))

lemma badd (hn : 0 < n) {x y : ℂ} (hx : ‖x‖ ≤ B n i) (hy : ‖y‖ ≤ B n i) :
    ‖x + y‖ ≤ B n (i+1) :=
  (norm_add_le ..).trans ((add_le_add hx hy).trans (by rw [← two_mul]; exact bt_mul hn))

def poly (n : ℕ) (v : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ range n, v j * z^j

lemma poly_an (v : ℕ → ℂ) (z : ℂ) :
    AnalyticAt ℂ (poly n v) z :=
  (range n).analyticAt_fun_sum (fun _ _ => analyticAt_const.mul (analyticAt_id.pow _))

lemma norm_poly {v : ℕ → ℂ} {z : ℂ} (hv : ∀ j < n, ‖v j‖ ≤ B n i) (hz : ‖z‖ ≤ 1) :
    ‖poly n v z‖ ≤ B n (i+1) := by
  apply bsum le_rfl
  intro j hj
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans (hv _ hj)

lemma jc_poly (v : ℕ → ℂ) {k : ℕ} (hk : k < n) :
    jc (poly n v) k = v k := by
  unfold poly
  rw [jc_sum _ (fun j z => v j * z^j) (fun _ _ => analyticAt_const.mul (analyticAt_id.pow _))]
  rw [sum_eq_single_of_mem k (mem_range.mpr hk)]
  · rw [jc_const_mul, jc, iteratedDeriv_fun_pow_zero, _root_.ite_eq_left rfl,
      div_self (by exact_mod_cast k.factorial_ne_zero), mul_one]
  · intro j _ hj
    rw [jc_const_mul, jc, iteratedDeriv_fun_pow_zero, _root_.ite_eq_right (Ne.symm hj)]
    simp

structure Small (n : ℕ) (i : ℤ) (f : ℂ → ℂ) : Prop where
  an : AnalyticOnNhd ℂ f (closedBall 0 1)
  bd : ∀ z ∈ closedBall 0 1, ‖f z‖ ≤ B n i

lemma Small.at0 (s : Small n i f) : AnalyticAt ℂ f 0 := s.an 0 (by simp)

lemma Small.jet (s : Small n i f) (k) : ‖jc f k‖ ≤ B n i := by
  simpa using norm_jc_le zero_lt_one s.an s.bd k

lemma Small.tail (s : Small n i f) (hn : 0 < n) {z : ℂ} (hz : ‖z‖ ≤ (2^16)⁻¹) :
    ‖f z - poly n (jc f) z‖ ≤ B n (i + -16 + 1) := by
  have tsum := Complex.hasSum_taylorSeries_on_ball
    (s.an.differentiableOn.mono ball_subset_closedBall)
    (show z ∈ ball (0:ℂ) 1 by rw [mem_ball_zero_iff]; exact hz.trans_lt (by norm_num))
  have a : HasSum (fun k => jc f k * z ^ k) (f z) := by
    apply tsum.congr_fun
    intro k
    simp only [jc, sub_zero, smul_eq_mul]
    ring
  apply le_trans _ (bt_mul hn)
  have rat : HasSum (fun k : ℕ => ((2:ℝ)⁻¹)^k) 2 := by
    nth_rw 2 [show (2:ℝ) = (1 - 2⁻¹)⁻¹ by norm_num]
    exact hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  apply ((hasSum_nat_add_iff' n).mpr a).norm_le_of_bounded (rat.mul_right _)
  intro k
  have hzn : ‖z‖^n ≤ B n (-16) := by
    unfold B
    calc
      _ ≤ ((2^16)⁻¹)^n := pow_le_pow_left₀ (norm_nonneg _) hz _
      _ = _ := by rw [inv_pow, pow_right_comm, zpow_neg]; rfl
  rw [norm_mul, norm_pow, pow_add, ba, mul_left_comm]
  gcongr
  · exact hz.trans (by norm_num)
  · exact bp.le
  · exact s.jet _

def num (a q : ℕ → ℂ) (i : ℕ) : ℂ :=
  ∑ j ∈ range (i+1), q j * a (i-j)

/-- Denominator fitting matrix. Last row encourages normalization at z. -/
def design (n : ℕ) (a : ℕ → ℂ) (z : ℂ) (i j : ℕ) : ℂ :=
  if i = n then ((2:ℂ)^n)^12 * z^j else if j ≤ i then a (i-j) else 0

def response (n : ℕ) (i : ℕ) : ℂ :=
  if i = n then ((2:ℂ)^n)^12 else 0

def den (n : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℕ → ℂ :=
  ridge (n+1) n 1 (design n a z) (response n)

/-- Padé value with denominator normalized at z. -/
def trial (n : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  poly n (num a (den n a z)) z / poly n (den n a z) z

@[fun_prop] lemma trial_FC {α : Type} [Code α]
    {n : α → ℕ} {a : α → ℕ → ℂ} {z : α → ℂ}
    (hn : F n) (ha : FC (fun x : α × ℕ => a x.1 x.2)) (hz : FC z) :
    FC (fun x => trial (n x) (a x) (z x)) := by
  unfold trial poly num den design response
  with_reducible_and_instances fun_prop

lemma fit_iff (n : ℕ) (a q : ℕ → ℂ) (z : ℂ) (r : ℝ) :
    (∀ i < n+1, ‖(∑ j ∈ range n, design n a z i j * q j) - response n i‖ ≤ r) ↔
      (∀ i < n, ‖num a q i‖ ≤ r) ∧ B n 12 * ‖poly n q z - 1‖ ≤ r := by
  have first (i) (hi : i < n) :
      (∑ j ∈ range n, design n a z i j * q j) - response n i = num a q i := by
    simp only [design, response, _root_.ite_eq_right hi.ne, sub_zero, ite_mul, zero_mul, ← sum_filter]
    have : (range n).filter (fun j => j ≤ i) = range (i+1) := by
      ext j; simp; omega
    rw [this, num]
    exact sum_congr rfl fun _ _ => mul_comm ..
  have last :
      (∑ j ∈ range n, design n a z n j * q j) - response n n =
        (2^n)^12 * (poly n q z - 1) := by
    simp only [design, response, _root_.ite_eq_left, mul_sub, mul_one, poly, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have e : ‖((2:ℂ)^n)^12‖ = B n 12 := by rw [norm_pow, norm_pow, Complex.norm_ofNat]; rfl
  constructor
  · intro h; constructor
    · intro i hi; rw [← first i hi]; apply h; omega
    · specialize h n (by omega)
      rwa [last, norm_mul, e] at h
  · rintro ⟨h, h'⟩ i hi
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with hi|rfl
    · rw [first i hi]; exact h i hi
    · rwa [last, norm_mul, e]

/-- Exact-interpolation numerator with approximate data:
any q multiplied in the coefficient ring. -/
lemma residual {a u : ℕ → ℂ} {q : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (ha : ∀ k < n, ‖a k - jc f k‖ ≤ B n (-32))
    (hq : AnalyticAt ℂ q 0) (hu : ∀ k < n, jc q k = u k)
    (ub : ∀ k < n, ‖u k‖ ≤ B n i) {k} (hk : k < n) :
    ‖num a u k - jc (fun x => q x * f x) k‖ ≤ B n (i + -32 + 1) := by
  rw [jc_mul hq hf, num, ← sum_sub_distrib]
  apply bsum hk
  intro j hj
  rw [hu _ (by omega), ← mul_sub]
  exact bmul (ub _ (by omega)) (ha _ (by omega))

theorem trial_bound (hn : 0 < n) {a : ℕ → ℂ} {z : ℂ} {t h : ℂ → ℂ}
    (hz : ‖z‖ ≤ (2^16)⁻¹)
    (hf : AnalyticAt ℂ f 0)
    (ha : ∀ k < n, ‖a k - jc f k‖ ≤ B n (-32))
    (st : Small n 1 t) (sh : Small n 1 h) (tz : t z = 1)
    (he : h =ᶠ[nhds 0] (fun x => t x * f x)) :
    ‖trial n a z - h z‖ ≤ B n (-4) := by
  -- Test on truncated t.
  have th : ∀ k < n, ‖num a (jc t) k‖ ≤ B n 2 := by
    intro k hk
    have h₁ := residual hf ha st.at0 (fun _ _ => rfl)
      (fun k _ => st.jet k) hk
    rw [← jc_congr he] at h₁
    rw [← sub_add_cancel (num ..) (jc h k)]
    exact badd hn (h₁.trans (bm (by decide))) (sh.jet k)
  have th' : B n 12 * ‖poly n (jc t) z - 1‖ ≤ B n 2 := by
    rw [← tz, norm_sub_rev]
    apply (mul_le_mul_of_nonneg_left (st.tail hn hz) bp.le).trans
    rw [← ba]; exact bm (by decide)
  have size : ((n+1:ℕ):ℝ) + n ≤ B n 2 ^ 2 := by
    have u := bt hn
    have v := bn (n := n)
    rw [show (2:ℤ) = 1+1 from rfl, ba]
    have w : B n 1 * B n 1 ≥ 2 * B n 1 :=
      mul_le_mul_of_nonneg_right u bp.le
    push_cast
    nlinarith only [u, v, w]
  have ⟨fit, sz⟩ := ridge_fits zero_lt_one bp.le bp.le size
    ((fit_iff ..).mpr ⟨th, th'⟩)
    (fun k _ => by rw [one_mul]; exact (st.jet k).trans (bm (by decide)))
  rw [fit_iff, ← ba] at fit
  let q := den n a z
  let p := num a q
  have pb : ∀ k < n, ‖p k‖ ≤ B n 4 := fit.1
  have qb : ∀ k < n, ‖q k‖ ≤ B n 4 := by
    intro k hk
    specialize sz k hk
    rw [one_mul, ← ba] at sz
    exact sz
  let P := poly n p
  let Q := poly n q
  have large : 1 ≤ 2 * ‖Q z‖ := by
    have small : ‖Q z - 1‖ ≤ B n (-8) := by
      apply le_of_mul_le_mul_left _ (bp (n := n) (i := 12))
      rw [← ba]; exact fit.2
    have r : 2 * B n (-8) ≤ B n 0 :=
      (bt_mul hn).trans (bm (by decide))
    have := norm_sub_norm_le (1:ℂ) (Q z)
    rw [norm_one, norm_sub_rev] at this
    rw [B_zero] at r
    linarith only [this, r, small]
  -- Cross-difference: modest sup gives tail bound at z.
  let r x := P x * t x - Q x * h x
  have sr : Small n 7 r := by
    constructor
    · intro x hx
      exact ((poly_an p x).mul (st.an x hx)).sub ((poly_an q x).mul (sh.an x hx))
    · intro x hx
      have x1 := mem_closedBall_zero_iff.mp hx
      exact bsub hn (bmul (norm_poly pb x1) (st.bd x hx))
        (bmul (norm_poly qb x1) (sh.bd x hx))
  -- First n coefficients: primary cancellation.
  let d x := P x - Q x * f x
  have aa : AnalyticAt ℂ P 0 := poly_an p _
  have ab : AnalyticAt ℂ Q 0 := poly_an q _
  have ad : AnalyticAt ℂ d 0 := aa.sub (ab.mul hf)
  have re : r =ᶠ[nhds 0] fun x => d x * t x := by
    filter_upwards [he] with x hx
    dsimp only [r, d]
    rw [hx]
    ring
  have rd (k) (hk : k < n) : ‖jc d k‖ ≤ B n (-27) := by
    rw [show d = (fun x => P x - Q x * f x) from rfl,
      jc_sub aa (ab.fun_mul hf), jc_poly p hk]
    exact residual hf ha ab (fun _ hj => jc_poly _ hj) qb hk
  have rj (k) (hk : k < n) : ‖jc r k‖ ≤ B n (-25) := by
    rw [jc_congr re, jc_mul ad st.at0]
    exact bsum hk (fun _ hj => bmul (rd _ (by omega)) (st.jet _))
  have rz : ‖r z‖ ≤ B n (-7) := by
    rw [← sub_add_cancel (r z) (poly n (jc r) z)]
    exact badd hn (sr.tail hn hz)
      ((norm_poly rj (hz.trans (by norm_num))).trans (bm (by decide)))
  have hnz : 0 < ‖Q z‖ := by linarith only [large]
  have e : (trial n a z - h z) * Q z = r z := by
    change (P z / Q z - _) * _ = _
    rw [sub_mul, div_mul_cancel₀ _ (norm_pos_iff.mp hnz)]
    simp [r, tz, mul_comm]
  rw [← e, norm_mul] at rz
  calc
    _ ≤ 2 * (‖trial n a z - h z‖ * ‖Q z‖) := by
        rw [mul_left_comm]
        exact le_mul_of_one_le_right (norm_nonneg _) large
    _ ≤ 2 * B n (-7) := by gcongr
    _ ≤ _ := (bt_mul hn).trans (bm (by decide))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade
