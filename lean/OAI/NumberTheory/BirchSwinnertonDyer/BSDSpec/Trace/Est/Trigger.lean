module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est.Probe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Kick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Basic

/-!
# Normalizing the test rows
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Est

open scoped ContDiff
open Sums Real MeasureTheory Filter

open BSD.P7

lemma test_scale (c : ℕ → ℂ) (X : ℝ) (z : ℂ) (ψ : ℝ → ℂ) :
    test c X (fun t => z * ψ t) = z * test c X ψ := by
  rw [test, test, mul_finsum_mem]
  exact finsum_mem_congr rfl (fun _ _ => mul_left_comm _ _ _)

/-- The cost of turning Hits into Kicks, including the bounds for
the tests and response matrices. -/
def fee (u : ℕ) (C : ℝ) : ℝ := max (max C (C^2)) (2*(u+1))

lemma fee_one_le (u : ℕ) (C : ℝ) : 1 ≤ fee u C :=
  le_max_of_le_right (by linarith [Nat.cast_nonneg (α := ℝ) u])

variable {real : Prop} {u : ℕ} {w s : Fin u → ℝ}
  {C X a b : ℝ} {c : ℕ → ℂ}

/-- A request for precision of the jet approximation, in the unit
interval of shifts, and for reality of jets. -/
def Accurate (c : ℕ → ℂ) (real : Prop) (X a b : ℝ) (w s : Fin u → ℝ) (C : ℝ) :=
  ∀ ψ : ℝ → ℂ, Ready real u C (X ^ b) ψ →
    (real → ∀ j, (jet c X a ψ j).im = 0) ∧
    ∀ i, 0 < w i → ∀ t : ℝ, |t| ≤ 1 →
    ‖test c X (fun r => ψ (r - log (1 + t/X^a))) -
      ∑ j : Fin u, jet c X a ψ j.val * (t : ℂ) ^ j.val‖ ≤ X ^ (s i - 2)

lemma Ready.scale {Y : ℝ} {ψ : ℝ → ℂ} (h : Ready real u C Y ψ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hz' : real → z.im = 0) :
    Ready real u C Y (fun t => z * ψ t) where
  smooth := contDiff_const.mul h.smooth
  supp := fun _ ht => h.supp (right_ne_zero_of_mul ht)
  im := fun r t => by simp [Complex.mul_im, hz' r, h.im r t]
  sup j hj t := by
    rw [iteratedDeriv_const_mul_field, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (h.sup j hj t)
  ltwo := by
    simp_rw [l2, norm_mul, mul_pow, integral_const_mul,
      sqrt_mul (sq_nonneg _), sqrt_sq (norm_nonneg _)]
    exact (mul_le_of_le_one_left (sqrt_nonneg _) hz).trans h.ltwo

private lemma ready_zero (real : Prop) (u : ℕ) (hC : 0 ≤ C) {Y : ℝ} (hY : 0 ≤ Y) :
    Ready real u C Y (fun _ => 0) where
  smooth := contDiff_const
  supp := by simp
  im := by simp
  sup j _ t := by simp; positivity
  ltwo := by simpa [l2]

private structure HitRow (c : ℕ → ℂ) (real : Prop) (X a b : ℝ)
    (w s : Fin u → ℝ) (C : ℝ) (i : Fin u) (p : Fin u → ℂ) (ψ : ℝ → ℂ) : Prop where
  diagonal : p i = 1
  norm : ∀ j, ‖p j‖ ≤ 1
  small : ∀ j, 0 < w j → i ≠ j → ‖p j‖ ≤ tolerance u
  dormant : ¬ 0 < w i → ∀ j, p j = if i = j then 1 else 0
  im : real → ∀ j, (p j).im = 0
  ready : Ready real u C (X ^ b) ψ
  response : 0 < w i → ∀ t : ℝ, |t| ≤ 1 →
    ‖X ^ (-s i) • test c X (fun r => ψ (r - log (1 + t/X^a))) -
      ∑ j, p j * (t : ℂ) ^ j.val‖ ≤ X ^ (-(2:ℝ))

private lemma get_row (hC : 0 ≤ C) (hX : 0 < X)
    (h : Hits c real X a b w s C) (ha : Accurate c real X a b w s C) (i : Fin u) :
    ∃ p ψ, HitRow c real X a b w s C i p ψ := by
  by_cases hi : ¬ 0 < w i
  · refine ⟨fun j => if i = j then 1 else 0, _, by simp,
      fun _ => by split <;> simp, fun j _ hij => by simpa [hij] using (tolerance_pos u).le,
      fun _ _ => rfl, fun _ _ => by split <;> simp, ready_zero _ _ hC (by positivity),
      fun hp => False.elim (hi hp)⟩
  obtain ⟨ψ, hψ, hlo, hmax, hsmall⟩ := h i (not_not.mp hi)
  obtain ⟨hr, hres⟩ := ha ψ hψ
  let z := jet c X a ψ i
  have hz : 0 < ‖z‖ := (rpow_pos_of_pos hX _).trans_le hlo
  let k := ((X ^ s i : ℝ) : ℂ) / z
  have hk : ‖k‖ ≤ 1 := by
    unfold k
    rw [norm_div, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one hz).mpr hlo
  have hk' (r : real) : k.im = 0 := by simp [k, Complex.div_im, z, hr r]
  refine ⟨fun j => jet c X a ψ j.val / z, _,
    div_self (norm_pos_iff.mp hz), fun j => ?_, fun j hj hij => ?_,
    fun hn => False.elim (hi hn),
    fun r j => by simp [Complex.div_im, z, hr r], hψ.scale hk hk',
    fun hp t ht => ?_⟩
  · rw [norm_div]; exact (div_le_one hz).mpr (hmax j)
  · rw [norm_div]; exact (div_le_iff₀ hz).mpr (hsmall j hj hij)
  · have kk : ((X ^ (-s i) : ℝ) : ℂ) * k = z⁻¹ := by
      unfold k
      rw [div_eq_mul_inv, ← mul_assoc, ← Complex.ofReal_mul, ← rpow_add hX]
      simp
    rw [test_scale, Complex.real_smul, ← mul_assoc, kk]
    simp_rw [div_eq_inv_mul _ z, mul_assoc, ← Finset.mul_sum]
    rw [← mul_sub, norm_mul, norm_inv, ← div_eq_inv_mul]
    apply (div_le_iff₀ hz).mpr
    refine (hres i hp t ht).trans ?_
    rw [sub_eq_add_neg, add_comm, rpow_add hX]
    gcongr

lemma trigger (hC : 0 ≤ C) (hX : 1 ≤ X) (hu : 0 < u) (hb : b ≤ a)
    (h : Hits c real X a b w s C) (ha : Accurate c real X a b w s C) :
    Kicks real w s X (X^a) (fee u C) (test c X) := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  choose f ψ hf using get_row hC hX0 h ha
  let P : Matrix (Fin u) (Fin u) ℂ := .of f
  obtain ⟨Q,h1,h2,hq⟩ := pivot P (fun i => 0 < w i)
    (fun i => (hf i).dormant) (fun i => (hf i).norm)
    (fun i => (hf i).diagonal) (fun i j _ => (hf i).small j)
  have hr (r : real) (i j) : (P i j).im = 0 := (hf i).im r j
  have hc : C ≤ fee u C := le_max_of_le_left (le_max_left ..)
  have ready (i) : Ready real u (fee u C) (X ^ a) (ψ i) :=
    (hf i).ready.mono hC hc (by positivity) (by gcongr)
  refine ⟨P, Q, ψ, h1, h2,
    fun i j => ((hf i).norm j).trans (fee_one_le u C),
    fun i j => (hq i j).trans (le_max_right ..), hr,
    fun r => pivot_real h1 h2 (hr r), fun r i => (ready i).im r,
    fun i => (ready i).supp, ?_, ?_, ?_, ?_⟩
  · intro i t
    simpa [sqrt_eq_rpow] using (ready i).sup 0 (Nat.zero_le _) t
  · intro i
    refine le_trans ?_ (le_max_of_le_left (le_max_right ..))
    exact (sqrt_le_iff.mp (hf i).ready.ltwo).2
  · intro i x y
    rw [dist_eq_norm, dist_eq_norm]
    apply convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (ready i).smooth.differentiable (by simp) _)
      _ (Set.mem_univ _) (Set.mem_univ _)
    intro t _
    have hpow : (X ^ a) ^ ((1:ℕ)+1/2 : ℝ) = √(X ^ a) * X ^ a := by
      rw [rpow_add (by positivity), sqrt_eq_rpow, Nat.cast_one, rpow_one, mul_comm]
    simpa [← hpow] using (ready i).sup 1 hu t
  · intro i hi t ht
    exact ((hf i).response hi t ht).trans (le_mul_of_one_le_left (by positivity) (fee_one_le u C))

end BSDSpec.Trace.Est

/-! ## The jet responds to short shifts -/

namespace BSDSpec.Trace.Est

open scoped ContDiff
open Sums Real MeasureTheory Filter

open Finset
open scoped ComplexConjugate

variable {c : ℕ → ℂ} {X a b C : ℝ}
  {ψ : ℝ → ℂ} {K : Set ℝ}

lemma supp_D (hK : IsCompact K) (h : Function.support ψ ⊆ K) (j : ℕ) :
    Function.support (iteratedDeriv j ψ) ⊆ K := by
  refine (subset_tsupport _).trans ?_
  induction j with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hK.isClosed.closure_subset_iff.mpr h
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

section
variable (L : ℂ →L[ℝ] ℂ)

lemma D_map (h : ContDiff ℝ ∞ ψ) (j : ℕ) :
    iteratedDeriv j (L ∘ ψ) = L ∘ iteratedDeriv j ψ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    ext1 y
    exact (L.hasFDerivAt.comp_hasDerivAt y (h.differentiable_iteratedDeriv _
      (WithTop.coe_lt_coe.mpr (_root_.ENat.natCast_lt_top _)) y).hasDerivAt).deriv

lemma supp_map (h : Function.support ψ ⊆ K) : Function.support (L ∘ ψ) ⊆ K :=
  (Function.support_comp_subset (map_zero _) _).trans h

lemma test_map (hc : ∀ n, (c n).im = 0) (hX : 0 < X) (hK : IsCompact K)
    (hs : Function.support ψ ⊆ K) :
    test c X (L ∘ ψ) = L (test c X ψ) := by
  rw [test_sum _ hX hK (supp_map L hs), test_sum _ hX hK hs, map_sum]
  refine sum_congr rfl fun n _ => ?_
  have : c n = ↑(c n).re := Complex.ext rfl (hc n)
  rw [this, ← Complex.ofReal_mul, ← Complex.real_smul, ← Complex.real_smul, map_smul]
  rfl

lemma tilt_map (hc : ∀ n, (c n).im = 0) (hX : 0 < X) (hK : IsCompact K)
    (hs : Function.support ψ ⊆ K) (hψ : ContDiff ℝ ∞ ψ) (j : ℕ) :
    tilt c X (L ∘ ψ) j = L (tilt c X ψ j) := by
  rw [tilt, D_map L hψ, test_map L hc hX hK (supp_D hK hs j)]
  rfl

end

lemma jet_real (hc : ∀ n, (c n).im = 0) (hX : 0 < X) (hK : IsCompact K)
    (hs : Function.support ψ ⊆ K) (hψ : ContDiff ℝ ∞ ψ) (hr : ∀ t, (ψ t).im = 0)
    (j : ℕ) :
    (jet c X a ψ j).im = 0 := by
  have ht (i : ℕ) : conj (tilt c X ψ i) = tilt c X ψ i := by
    let L := Complex.conjCLE.toContinuousLinearMap
    have : L ∘ ψ = ψ := funext fun t => Complex.conj_eq_iff_im.mpr (hr t)
    change L _ = _
    rw [← tilt_map L hc hX hK hs hψ, this]
  rw [← Complex.conj_eq_iff_im]
  simp [jet, ht]

private def outer (C : ℝ) := Set.Icc (-C-1) (C+1)

private lemma supp_shift {x : ℝ} (hs : Function.support ψ ⊆ Set.Icc (-C) C) (hx : |x| ≤ 1/2) :
    Function.support (fun r => ψ (r - log (1+x))) ⊆ outer C := by
  intro y hy
  obtain ⟨lo,hi⟩ := hs (a := y - log (1+x)) hy
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  have hp : 0 < 1+x := by linarith
  have : (1+x)⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ hp]; linarith
  constructor
  · linarith [one_sub_inv_le_log_of_pos hp]
  · linarith [log_le_sub_one_of_pos hp]

private lemma poly_sum (hX : 0 < X) (hK : IsCompact K) (hs : Function.support ψ ⊆ K)
    (u : ℕ) (a t : ℝ) :
    ∑ j : Fin u, jet c X a ψ j.val * (t : ℂ) ^ j.val =
      ∑ n ∈ (finite_points hX hK).toFinset, (weight n : ℂ) * c n *
        logPoly u ψ (logAt X n) (t / X^a) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => jet c X a ψ j * (t : ℂ)^j)]
  unfold logPoly
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [jet, tilt, test_sum _ hX hK (supp_D hK hs _), mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [logCoeff, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, ← rpow_neg hX.le, Complex.ofReal_mul, mul_pow]
  ring

variable {u : ℕ}

private lemma err_sum (hX : 0 < X) (hs : Function.support ψ ⊆ Set.Icc (-C) C)
    {t R : ℝ} (hx : |t / X^a| ≤ 1/2)
    (err : ∀ y, ‖ψ (y - log (1+t/X^a)) - logPoly u ψ y (t/X^a)‖ ≤ R) :
    ‖test c X (fun y => ψ (y - log (1+t/X^a))) -
      ∑ j : Fin u, jet c X a ψ j.val * (t : ℂ) ^ j.val‖ ≤ mass c X (outer C) * R := by
  have hk : IsCompact (outer C) := isCompact_Icc
  have hs' : Function.support ψ ⊆ outer C :=
    hs.trans (Set.Icc_subset_Icc (by linarith) (by linarith))
  rw [test_sum _ hX hk (supp_shift hs hx), poly_sum hX hk hs', mass_eq _ hX hk,
    sum_mul, ← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun n hn => ?_
  have hw := weight_nonneg ((finite_points hX hk).mem_toFinset.mp hn).1
  rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (err _) (by positivity)

lemma accurate {α d Z : ℝ} {w s : Fin u → ℝ} (h : Budget α Z d a b w s)
    (hC : 0 < C) (D : ℝ) (real : Prop) :
    ∀ᶠ X : ℝ in atTop, ∀ c, GrowthAt c α D → (real → ∀ n, (c n).im = 0) →
      Accurate c real X a b w s C := by
  obtain ⟨B,hB,hrem⟩ := logRemainder h.many
  obtain ⟨A,hA,hmass⟩ := mass_local α D
    (show IsCompact (outer C) from isCompact_Icc) (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop h.apos).eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (A*B*C)] with X hX hXa hbig
  have h1 : 1 ≤ X := by linarith
  have h0 : 0 < X := by positivity
  intro c hg hr ψ hp
  refine ⟨fun r => jet_real (hr r) h0 isCompact_Icc hp.supp hp.smooth (hp.im r), ?_⟩
  intro i hi t ht
  have sup (j : ℕ) (hj : j ≤ u) (y) :
      ‖iteratedDeriv j ψ y‖ ≤ C * (X ^ b) ^ ((u:ℝ)+1/2) := by
    refine (hp.sup j hj y).trans ?_
    have : 1 ≤ X ^ b := one_le_rpow h1 h.bpos.le
    gcongr
  have hxe : |t / X^a| ≤ X ^ (-a) := by
    rw [rpow_neg h0.le, abs_div, abs_of_pos (rpow_pos_of_pos h0 a), ← one_div]
    gcongr
  have hx : |t / X^a| ≤ 1/2 := hxe.trans (by rw [rpow_neg h0.le, ← one_div]; gcongr)
  refine (err_sum h0 hp.supp hx (hrem hp.smooth sup hx)).trans ?_
  calc
    _ ≤ (A * X ^ (α+1/2)) * (B * (C * (X ^ b) ^ ((u:ℝ)+1/2)) * (X ^ (-a)) ^ u) := by
      apply mul_le_mul (hmass X hX c hg) _ (by positivity) (by positivity)
      gcongr
    _ = A*B*C * X ^ (α+1/2 + b*(u+1/2) + -a*u) := by
      rw [rpow_add h0 (_ + _) _, rpow_add h0 (α+1/2) (b*_),
        rpow_mul h0.le, rpow_mul_natCast h0.le]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hbig (by positivity)).trans ?_
      nth_rw 1 [← rpow_one X]
      rw [← rpow_add h0]
      exact rpow_le_rpow_of_exponent_le h1 (by linarith [h.target i hi, h.depth, h.gap])

end BSDSpec.Trace.Est

end OAI.NumberTheory.BirchSwinnertonDyer
