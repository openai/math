module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Interface
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville

/-!
Recover a Laurent band by discrete Fourier samples at `node`.
Truncation remainder on the unit circle quantified via extra radial room.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout

open Set Metric Filter
open scoped Topology

open scoped Real ComplexConjugate

def node (N j : ℕ) : ℂ := Complex.exp (((2*π*(N:ℝ)⁻¹:ℝ):ℂ)*Complex.I)^j

@[simp] lemma node_norm (N j : ℕ) : ‖node N j‖ = 1 := by
  rw [node, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]

def dft (K : ℕ) (Y : ℕ → ℂ) (i : ℕ) : ℂ :=
  (∑ j ∈ Finset.range (2*K),
    let w := node (2*K) j
    (Y j * w^K) * conj w ^ i) * ((2*K:ℕ):ℂ)⁻¹

def cut (K : ℕ) (A : ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range K, A i * w^i

def invcut (K : ℕ) (B : ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range K, B i / w^(i+1)

variable {K N : ℕ}

private lemma orth {i k : ℕ} (hi : i < N) (hk : k < N) :
    ∑ j ∈ Finset.range N, node N j ^ k * conj (node N j) ^ i =
      if k = i then (N:ℂ) else 0 := by
  have hN : N ≠ 0 := by omega
  let z := Complex.exp (2 * π * Complex.I / N)
  have h : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp _ hN
  have e (j) : node N j ^ k * conj (node N j) ^ i = (z^k/z^i)^j := by
    have eq : node N j = z^j := by
      unfold node z
      push_cast
      ring_nf
    rw [← Complex.inv_eq_conj (by simp), eq, div_pow, inv_pow,
      pow_right_comm z j, pow_right_comm z j, div_eq_mul_inv]
  simp_rw [e]
  have hn : z ^ i ≠ 0 := pow_ne_zero _ (h.ne_zero hN)
  split_ifs with hik
  · simp [hik, div_self hn]
  have : z ^ k / z ^ i ≠ 1 := mt (fun e => h.pow_inj hk hi ((div_eq_one_iff_eq hn).mp e)) hik
  rw [geom_sum_eq this, div_pow, pow_right_comm z k, pow_right_comm z i, h.pow_eq_one]
  simp

lemma invert_poly (Y : ℕ → ℂ) (A : ℕ → ℂ)
    (hY : ∀ j, Y j * node (2*K) j ^ K = cut (2*K) A (node (2*K) j))
    {i : ℕ} (hi : i < 2*K) : dft K Y i = A i := by
  simp only [dft, hY, cut, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [orth hi hi, _root_.ite_eq_left rfl, mul_inv_cancel₀, mul_one]
    exact_mod_cast (show 2*K ≠ 0 by omega)
  intro k hk hki
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [orth hi (Finset.mem_range.mp hk), _root_.ite_eq_right hki, zero_mul, mul_zero]

def band (K : ℕ) (A B : ℕ → ℂ) (i : ℕ) : ℂ :=
  if i < K then B (K-1-i) else A (i-K)

lemma band_cut (A B : ℕ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    cut (2*K) (band K A B) w = (cut K A w + invcut K B w) * w^K := by
  rw [two_mul, cut, Finset.sum_range_add, add_mul, add_comm]
  congr 1
  · simp only [band, cut, (Nat.not_lt_of_ge (Nat.le_add_right K _)),
      ↓reduceIte, Nat.add_sub_cancel_left, pow_add, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · rw [← Finset.sum_range_reflect, invcut, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [band, _root_.ite_eq_left (by omega), show K-1-(K-1-i) = i by omega, div_mul_eq_mul_div,
      eq_div_iff (by positivity), mul_assoc, ← pow_add, show K-1-i+(i+1) = K by omega]

lemma dft_band {Y : ℕ → ℂ} {A B : ℕ → ℂ} {e : ℝ}
    (hs : ∀ j, ‖Y j - (cut K A (node (2*K) j) + invcut K B (node (2*K) j))‖ ≤ e)
    {i : ℕ} (hi : i < 2*K) :
    ‖dft K Y i - band K A B i‖ ≤ e := by
  let X (j : ℕ) := cut K A (node (2*K) j) + invcut K B (node (2*K) j)
  have h := invert_poly X (band K A B) (fun j => by
    have : node (2*K) j ≠ 0 := by simp [← norm_ne_zero_iff]
    rw [band_cut _ _ this]) hi
  have p : (0:ℝ) < ↑(2*K) := by exact_mod_cast (show 0 < 2*K by omega)
  rw [← h, dft, dft, ← sub_mul, norm_mul, norm_inv, Complex.norm_natCast,
    ← div_eq_mul_inv, div_le_iff₀ p, mul_comm e, ← Finset.sum_sub_distrib]
  apply (norm_sum_le_of_le _ (n := fun _ => e) _).trans (by simp)
  intro j _
  simp only [← sub_mul, norm_mul, norm_pow, node_norm, one_pow, RCLike.norm_conj, mul_one]
  simpa using hs j

lemma cut_bound {A B : ℕ → ℂ} {e : ℝ} (h : ∀ i < K, ‖A i - B i‖ ≤ e)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖cut K A w - cut K B w‖ ≤ K * e := by
  rw [cut, cut, ← Finset.sum_sub_distrib]
  apply (norm_sum_le_of_le _ (n := fun _ => e) _).trans (by simp)
  intro i hi
  rw [← sub_mul, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hw)).trans
    (h i (Finset.mem_range.mp hi))

variable {R M : ℝ}

lemma disc_series (hR : 1 < R) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hn : ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ M) :
    ∃ A : ℕ → ℂ, (∀ n, ‖A n‖ ≤ M * R⁻¹ ^ n) ∧
      ∀ (k : ℕ) (w : ℂ) (t : ℝ), ‖w‖ ≤ t → t ≤ 1 →
        ‖cut k A w - f w‖ ≤ M * (R⁻¹*t)^k / (1-R⁻¹) := by
  have hp : 0 < R := one_pos.trans hR
  have hd := hf.differentiableOn.diffContOnCl_ball (Set.Subset.refl _)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hn 0 (by simpa using hp.le))
  let A (n : ℕ) := (n.factorial:ℂ)⁻¹ * iteratedDeriv n f 0
  have hc (i) : ‖A i‖ ≤ M * R⁻¹ ^ i := by
    unfold A
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_pow, ← div_eq_mul_inv,
      inv_mul_le_iff₀ (by positivity), ← mul_div_assoc]
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ hp hd
      (fun z hz => hn z (sphere_subset_closedBall hz))
  refine ⟨A,hc,fun k w t hw ht => ?_⟩
  have ht0 := (norm_nonneg _).trans hw
  have hr := inv_lt_one_of_one_lt₀ hR
  have hs := mul_le_of_le_one_right (by positivity : 0 ≤ R⁻¹) ht
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hr)
    (sub_le_sub_left hs 1))
  apply norm_sub_le_of_geometric_bound_of_hasSum (hs.trans_lt hr)
  · intro i
    rw [norm_mul,norm_pow,mul_pow, ← mul_assoc]
    exact mul_le_mul (hc _) (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity)
      (by positivity)
  · simpa only [A,sub_zero, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using
      Complex.hasSum_taylorSeries_on_ball hd.1 (z := w)
        (by simpa using (hw.trans ht).trans_lt hR)

lemma approx_cut (K : ℕ) (hR : 1 < R) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hn : ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ M) :
    ∃ A : ℕ → ℂ, ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖cut K A w - f w‖ ≤ M * R⁻¹ ^ K / (1 - R⁻¹) := by
  obtain ⟨A,_,h⟩ := disc_series hR hf hn
  exact ⟨A,fun w hw => by simpa using h K w 1 hw le_rfl⟩

lemma approx_invcut {ι : Type} [Fintype ι] (K : ℕ) (hR : 1 < R) {l m : ι → ℂ}
    (hl : ∀ i, ‖l i‖ ≤ R⁻¹)
    (hm : ∑ i, ‖m i‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ = 1) :
    ‖invcut K (fun n => ∑ i, m i * l i ^ n) w - ∑ i, m i / (w - l i)‖ ≤
      M * R⁻¹ ^ K / (1 - R⁻¹) := by
  have hw0 : w ≠ 0 := by simp [← norm_ne_zero_iff, hw]
  have hp : 0 < R := one_pos.trans hR
  have hs := inv_lt_one_of_one_lt₀ hR
  apply norm_sub_le_of_geometric_bound_of_hasSum hs
  · intro n
    rw [norm_div, norm_pow, hw, one_pow, div_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
    rw [Finset.sum_mul]
    apply norm_sum_le_of_le
    intro i _
    rw [norm_mul, norm_pow]
    gcongr
    exact hl i
  · simp_rw [Finset.sum_div]
    apply hasSum_sum
    intro i _
    have h : ‖l i / w‖ < 1 := by simpa [hw] using (hl i).trans_lt hs
    convert! (hasSum_geometric_of_norm_lt_one h).mul_left (m i / w) using 1
    · ext n
      rw [pow_succ, div_pow]
      ring
    · rw [one_sub_div hw0]
      field

def primitive (K : ℕ) (A : ℕ → ℂ) (w : ℂ) :=
  ∑ i ∈ Finset.range K, A i / (i+1:ℂ) * w^(i+1)

lemma hasDeriv_primitive (K : ℕ) (A : ℕ → ℂ) (w : ℂ) :
    HasDerivAt (primitive K A) (cut K A w) w := by
  apply HasDerivAt.fun_sum
  intro i _
  convert! (hasDerivAt_pow (i+1) w).const_mul (A i / (i+1:ℂ)) using 1
  push_cast
  field

lemma hasFDeriv_mul {f : ℂ → ℂ} {d w : ℂ} (h : HasDerivAt f d w) :
    HasFDerivAt f (ContinuousLinearMap.mul ℝ ℂ d) w := by
  convert! h.hasFDerivAt.restrictScalars ℝ using 1
  ext x
  exact mul_comm _ _

lemma primitive_bound {A : ℕ → ℂ} {c r : ℂ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℂ → E} {g : ℂ → ℂ}
    (post : ℂ →L[ℝ] E) (hp : ∀ z, ‖post z‖ ≤ ‖z‖)
    (hv : ∀ z, ‖z‖ ≤ 1 →
      HasFDerivAt v (post.comp (ContinuousLinearMap.mul ℝ ℂ (g z))) (c+r*z))
    (hg : ∀ z, ‖z‖ ≤ 1 → ‖cut K A z - g z‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖post (r * primitive K A w) - (v (c+r*w) - v c)‖ ≤ ‖r‖ * M := by
  let f (z) := post (r * primitive K A z) - (v (c+r*z) - v c)
  let d (z) := post.comp (ContinuousLinearMap.mul ℝ ℂ (r * (cut K A z - g z)))
  have hf : ∀ z ∈ closedBall (0:ℂ) 1, HasFDerivAt f (d z) z := by
    intro z hz
    have ha : HasFDerivAt (fun u => c+r*u) (ContinuousLinearMap.mul ℝ ℂ r) z :=
      (ContinuousLinearMap.mul ℝ ℂ r).hasFDerivAt.const_add c
    convert! (post.hasFDerivAt.comp z
      (hasFDeriv_mul ((hasDeriv_primitive _ A z).const_mul r))).sub
        (((hv z (by simpa using hz)).comp z ha).sub_const (v c)) using 1
    ext x
    simp [d, ← map_sub]
    congr 1
    ring
  have hm : 0 ≤ ‖r‖ * M := mul_nonneg (by positivity) ((norm_nonneg _).trans (hg w hw))
  have hd : ∀ z ∈ closedBall (0:ℂ) 1, ‖d z‖ ≤ ‖r‖ * M := by
    intro z hz
    apply ContinuousLinearMap.opNorm_le_bound _ hm
    intro x
    refine (hp (r * (cut K A z - g z) * x)).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
    exact hg z (by simpa using hz)
  have h := (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hf z hz).hasFDerivWithinAt) hd (x := 0) (by simp) (y := w) (by simpa)
  rw [show f 0 = 0 by simp [f,primitive], sub_zero, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right hm hw)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout
