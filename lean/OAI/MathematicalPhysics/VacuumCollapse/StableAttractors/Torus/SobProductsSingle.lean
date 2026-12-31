module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsAnalysis
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Stub.SobRKernel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Single-stencil paraproduct

Consider `a.para b f u` from `Basic`: sum of pieces

* analyze `u` at dyadic frequency `p` (`ana`),
* truncate coefficient `f` by low-pass around frequency `max(p, 2^b)^0.8`,
* multiply.

1. Convergence for distributions via the paraproduct Fourier kernel
   (`para_kernel`): bilinear convolution with coefficient `pmSum`. We
   first estimate that coefficient and establish absolute convergence
   (both dyadic sum and Fourier products; output distribution). Also
   pairing with test function (`pair_para`, used for locality in `Patch`).
2. `bd_para`: if coefficient bounded continuous, then bounded on H^s
   for any s. This uses the synthesis bound from `Analysis` (physical
   space multiplication).
3. `bd_para_diff`: directly compare with multiplication. Gain decaying
   in coarse frequency under suitable derivative bounds on `f`. Alternative
   estimates in `Comm` will use kernel comparisons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

/-! ## Fourier kernel estimates -/

theorem paraIdx_high (b n : ℕ) :
    (2:ℝ)^paraIdx b n ≤ 2^b * ((2:ℝ)^n)^(0.8:ℝ) := by
  have h : 5 * paraIdx b n ≤ 5 * b + 4 * n := by unfold paraIdx; omega
  price +logs

theorem paraIdx_low (b n : ℕ) :
    ((2:ℝ)^n)^(0.8:ℝ) ≤ 2 * (2:ℝ)^paraIdx b n := by
  have h : 4 * n ≤ 5 * (paraIdx b n + 1) := by unfold paraIdx; omega
  price +logs

namespace Stub

open DyadicEnvelope Bill

variable {d : ℕ} {f u : D d}

theorem weighted_ana (d : ℕ) (s : ℝ) (w : List (Fin d)) :
    ∃ C : Bill, ∀ (t : Tab) (a : Stub d), a.r⁻¹ ≤ t 0 → ∀ ξ : X d,
      SumBd (fun n => ((2:ℝ)^n)^s * ‖pds w (a.anaSym n) ξ‖)
        (C t * br ξ ^ (s - w.length)) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (|s - w.length| + 1)
  obtain ⟨A, hA, HA⟩ := anaSym_decay d w.length m
  obtain ⟨B, hB, HB⟩ := sum_near (δ := 1) zero_lt_one
  simp only [Real.rpow_one] at HB
  refine ⟨charge hB * (charge hA * fee 0 ^ m), ?_⟩
  intro t a ha ξ
  have hx := br_pos ξ
  have hT : 0 ≤ A * t 0 ^ m := mul_nonneg hA.le (pow_nonneg (t.pos _).le _)
  have hn := SumBd.of_nonneg (fun i => (near_pos hx i).le) (HB _ hx)
  simp only [Bill.mul_apply, charge_apply, Bill.pow_apply, fee_apply]
  rw [mul_assoc B, mul_comm B]
  refine hn.scale (by positivity) fun n => ?_
  have hz := near_pos hx n
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hz.le]
  apply (mul_le_mul_of_nonneg_left (HA a n w le_rfl ξ) (by positivity)).trans
  rw [mul_div_assoc, mul_left_comm, mul_assoc (A * _)]
  have he := weight_analysis (show 0 < (2:ℝ)^n by positivity) hx hz
    (min_le_right ..) (min_le_left ..) (near_le_one hx _) hm
  refine mul_le_mul ?_ (by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), ← Real.rpow_natCast _ w.length]
    exact he) (by positivity) hT
  rw [div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr a.pos.le) ha _) hA.le

private theorem weighted_prod (d : ℕ) (s : ℝ) :
    ∃ C : Bill, ∀ (t : Tab) (a : Stub d), a.r⁻¹ ≤ t 0 →
      ∀ (ξ : X d) {A} {v : ℕ → ℂ}, 0 ≤ A → (∀ n, ‖v n‖ ≤ A * ((2:ℝ)^n)^s) →
      SumBd (fun n => v n * a.anaSym n ξ) (C t * (A * br ξ ^ s)) := by
  obtain ⟨C, H⟩ := weighted_ana d s []
  simp only [List.length_nil, Nat.cast_zero, sub_zero] at H
  refine ⟨C, ?_⟩
  intro t a ha ξ A v hA hv
  rw [mul_left_comm]
  refine (H t a ha ξ).scale hA fun n => ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv n) (norm_nonneg _)

/-- Dyadic coefficient at a pair of input frequencies h, l. -/
def pm (a : Stub d) (b : ℕ) (h l : Z d) (n : ℕ) :=
  a.sym (paraIdx b n) (lat h) * a.anaSym n (lat l)

def pmSum (a : Stub d) (b : ℕ) (h l : Z d) :=
  ∑' n, a.pm b h l n

theorem pm_bound (d : ℕ) :
    ∃ C : Bill, ∀ (t : Tab) (a : Stub d), a.r⁻¹ ≤ t 0 →
      ∀ b h l, SumBd (a.pm b h l) (C t) := by
  obtain ⟨C, H⟩ := weighted_prod d 0
  simp only [Real.rpow_zero, mul_one] at H
  obtain ⟨A, hA, HA⟩ := sym_uniform d
  exact ⟨C * charge hA, fun t a ha b h l => H t a ha _ hA.le fun n => HA a _ _⟩

-- The coefficient filter lives at most at frequency (2^n)^0.8,
-- up to powers of the tab.

private theorem tariff {t : Tab} {a : Stub d} (ha : a.r⁻¹ ≤ t 0)
    {b : ℕ} (hb : 2^b ≤ t 0) (n : ℕ) :
    (2^paraIdx b n / a.r) ≤ (t 0 * t 0) * (((2:ℝ)^n)^(0.8:ℝ)) := by
  rw [mul_right_comm (t 0), div_eq_mul_inv]
  have := a.pos
  have := t.pos 0
  gcongr
  exact (paraIdx_high b n).trans (by gcongr)

theorem sym_para (d m : ℕ) :
    ∃ C : Bill, ∀ (t : Tab) (a : Stub d), a.r⁻¹ ≤ t 0 →
      ∀ (b : ℕ), 2^b ≤ t 0 → ∀ n ξ,
        ‖a.sym (paraIdx b n) ξ‖ ≤ C t * br ξ ^ (-(m:ℝ)) * ((2:ℝ)^n)^(0.8 * (m:ℝ)) := by
  obtain ⟨A, hA, H⟩ := sym_high d 0 m
  refine ⟨charge hA * (fee 0 * fee 0)^m, fun t a ha b hb n ξ => ?_⟩
  have h := H a (paraIdx b n) [] le_rfl ξ
  simp only [List.length_nil, pow_zero, div_one] at h
  apply h.trans
  rw [div_pow, div_mul_div_comm, mul_comm (a.r ^ m), ← div_div, mul_div_right_comm,
    mul_div_assoc, ← div_pow]
  simp only [Bill.mul_apply, charge_apply, Bill.pow_apply, fee_apply]
  rw [Real.rpow_neg (br_pos _).le, Real.rpow_natCast, Real.rpow_mul_natCast (by positivity),
    mul_right_comm A, ← div_eq_mul_inv, mul_assoc]
  rw [← mul_pow]
  have := a.pos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (tariff ha hb n) m)
    (div_nonneg hA.le (pow_nonneg (br_pos _).le _))

private theorem pm_high_price {x y A C : ℝ} (hy : 0 < y) (h : y ≤ 2*x)
    (hA : 0 < A) (hC : 0 < C) (m : ℕ) :
    C * (A * x ^ (-(↑(5*m):ℝ)) * y ^ (0.8 * (↑(5*m):ℝ))) ≤
      (2:ℝ) ^ (4*m) * (C*A) * x ^ (-(m:ℝ)) := by
  price +logs

/-- When coefficient frequency h is high (at least half second frequency),
the kernel is rapidly decreasing. Cost includes coarse frequency. -/
theorem pm_high (d m : ℕ) :
    ∃ C : Bill, ∀ (t : Tab) (a : Stub d), a.r⁻¹ ≤ t 0 →
      ∀ (b : ℕ), 2^b ≤ t 0 →
      ∀ h l, wt l ≤ 2 * wt h → SumBd (a.pm b h l) (C t * wt h ^ (-(m:ℝ))) := by
  obtain ⟨C, H⟩ := weighted_prod d (0.8 * ↑(5*m))
  obtain ⟨A, HA⟩ := sym_para d (5*m)
  refine ⟨charge (pow_pos zero_lt_two (4*m)) * (C * A), fun t a ha b hb h l hl => ?_⟩
  refine SumBd.weaken ?_ (pm_high_price (wt_pos l) hl (A.pos t) (C.pos t) m)
  exact H t a ha _ (mul_nonneg (A.pos t).le (by positivity)) (fun n => HA t a ha b hb n _)

private theorem sym_err (d : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (i : ℕ) (ξ : X d),
      ‖a.sym i ξ - 1‖ ≤ C * (br ξ / 2^i)^r := by
  obtain ⟨m, hm⟩ := exists_nat_ge r
  obtain ⟨A, hA, HA⟩ := sym_error d 0 m
  obtain ⟨B, hB, HB⟩ := sym_error d 0 0
  refine ⟨max A B, lt_max_of_lt_left hA, ?_⟩
  intro a i ξ
  have hp : 0 < br ξ / 2^i := div_pos (br_pos ξ) (by positivity)
  rcases le_total (br ξ / 2^i) 1 with h|h
  · have hv := HA a i [] le_rfl ξ
    simp only [List.length_nil, pow_zero, mul_one, ← Real.rpow_natCast _ m] at hv
    exact hv.trans (mul_le_mul (le_max_left ..)
      (Real.rpow_le_rpow_of_exponent_ge hp h hm) (by positivity) (by positivity))
  · have hv := HB a i [] le_rfl ξ
    simp only [List.length_nil, pow_zero, mul_one] at hv
    exact hv.trans ((le_max_right ..).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h hr)))

private theorem pm_one_price {A x p q r : ℝ} (hA : 0 < A) (hx : 0 < x)
    (hp : 0 < p) (hpq : p^(0.8:ℝ) ≤ 2*q) (hr : 0 ≤ r) :
    A * (x/q)^r ≤ A * 2^r * x^r * p^(-(0.8 * r)) := by
  price +logs

/-- Error from replacing paraproduct with multiplication. Pay order r
on coefficient, gain .8 r on second input. No coarse frequency charge. -/
theorem pm_error (d : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : Bill, ∀ (t : Tab) (a : Stub d), a.r⁻¹ ≤ t 0 →
      ∀ b h l, ‖a.pmSum b h l - 1‖ ≤ C t * (wt h ^ r * wt l ^ (-(0.8*r))) := by
  obtain ⟨C, H⟩ := weighted_prod d (-(0.8*r))
  obtain ⟨A, hA, HA⟩ := sym_err d r hr
  refine ⟨C * charge (mul_pos hA (Real.rpow_pos_of_pos zero_lt_two r)), ?_⟩
  intro t a ha b h l
  have hs := H t a ha (lat l)
    (v := fun n => a.sym (paraIdx b n) (lat h) - 1)
    (A := A * 2^r * wt h ^ r)
    (by positivity) fun n => (HA a _ _).trans (pm_one_price hA (wt_pos h)
      (by positivity) (paraIdx_low b n) hr)
  simp only [Bill.mul_apply, charge_apply]
  rw [mul_assoc (C.val t), ← mul_assoc (A * _)]
  obtain ⟨_, Hb⟩ := pm_bound d
  have he := ((Hb t a ha b h l).summable.hasSum.sub (a.hasSum_anaSym (lat l))).tsum_eq
  unfold pmSum
  rw [← he]
  simpa only [pm, wt, sub_mul, one_mul] using hs.le

/-! ## Convergence -/

def tab (a : Stub d) (b : ℕ) : Tab where
  val _ := max a.r⁻¹ (2^b)
  one_le _ := (one_le_pow₀ one_le_two).trans (le_max_right ..)
  mono := monotone_const

variable (a : Stub d) (b : ℕ)

private theorem pm_row (s t : ℝ) (hs : s ≤ 0) (ht : t ≤ 0) :
    ∃ C > (0 : ℝ), ∀ k h, SumBd (a.pm b h (k-h))
      (C * wt k ^ (-s-t) * (wt h ^ s * wt (k-h) ^ t)) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (-s-t)
  obtain ⟨A, HA⟩ := pm_bound d
  obtain ⟨B, HB⟩ := pm_high d m
  let z := a.tab b
  let C := max (A z * (3:ℝ)^|0-(-s-t)|) (B z * (3:ℝ)^|-(m:ℝ)-s|)
  refine ⟨C, lt_max_of_lt_left (mul_pos (A.pos _) (by positivity)), fun k h => ?_⟩
  have step {K D x} (hK : 0 < K) (hC : K * D ≤ C) (hx : x ≤ D * trefoil 0 (-s-t) s t k h) :
      K * x ≤ C * wt k ^ (-s-t) * (wt h ^ s * wt (k-h) ^ t) := by
    apply (mul_le_mul_of_nonneg_left hx hK.le).trans
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hC (trefoil_pos ..).le).trans
    simp only [trefoil, tri, neg_zero, Real.rpow_zero, one_mul, mul_assoc, le_refl]
  rcases le_total (wt h) (wt (k-h) / 2) with hlo | hhi
  · apply (HA z a (le_max_left ..) b h (k-h)).weaken
    rw [← mul_one (A.val z)]
    apply step (A.pos z) (le_max_left ..)
    refine le_trans ?_ (trefoil_low hlo (j := 0) (l := 0) le_rfl
      (by price only [hm, hs, ht]) (by price only [hm, hs, ht]))
    simp
  · apply (HB z a (le_max_left ..) b (le_max_right ..) h (k-h) (by price only [hhi])).weaken
    apply step (B.pos z) (le_max_right ..)
    refine le_trans ?_ (trefoil_high hhi (i := 0) (l := 0) le_rfl
      (by price only [hm, hs, ht]) (by price only [hm, hs, ht]) (by price only [hm, hs, ht]))
    simp

private theorem nonpos_level (hf : Slow f) : ∃ s ≤ 0, (tor d).Has s f :=
  let ⟨s, hs⟩ := hf.reg
  ⟨min s 0, min_le_right .., hs.lower (min_le_left ..)⟩

def pmTerm (f u : D d) (k h : Z d) (n : ℕ) : ℂ :=
  a.pm b h (k-h) n * f h * u (k-h)

/-- Absolute convergence for fixed output frequency, with polynomial
growth. Estimate directly with trefoil comparisons from `Conv` then
Cauchy–Schwarz in the remaining input frequency. -/
theorem pmTerm_sumBd (hf : Slow f) (hu : Slow u) :
    ∃ (s : ℝ) (C : ℝ), 0 ≤ C ∧ ∀ k, SumBd (Function.uncurry (a.pmTerm b f u k))
      (C * wt k ^ s) := by
  obtain ⟨s, hs, A, hf⟩ := nonpos_level hf
  obtain ⟨t, ht, B, hu⟩ := nonpos_level hu
  obtain ⟨C, hC, H⟩ := pm_row a b s t hs ht
  refine ⟨-s-t, C * (A*B), mul_nonneg hC.le (mul_nonneg hf.nonneg hu.nonneg), fun k => ?_⟩
  have hD : 0 ≤ C * wt k ^ (-s-t) := by positivity
  have h := ((profile_sq hf).const_mul hD).sumBd_mul
    ((profile_sq hu).comp (p := fun h => k-h) (fun _ _ => sub_right_inj.mp))
  rw [mul_right_comm C, ← mul_assoc]
  refine h.bind fun i => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hD (profile_nonneg ..)) (profile_nonneg ..))]
  refine SumBd.weaken ((H k i).scale (mul_nonneg (norm_nonneg (f i)) (norm_nonneg (u (k-i)))) ?_) ?_
  · intro n
    simp only [Function.uncurry_apply_pair, pmTerm, norm_mul]
    exact le_of_eq (by ring)
  · exact le_of_eq (by unfold profile; ring)

def piece (f u : D d) (n : ℕ) : D d :=
  mulD (a.low (paraIdx b n) f) (a.ana n u)

theorem para_apply (f u : D d) (k : Z d) :
    a.para b f u k = ∑' n, a.piece b f u n k := rfl

theorem piece_eq (f u : D d) (k : Z d) (n : ℕ) :
    a.piece b f u n k = ∑' h, a.pmTerm b f u k h n := by
  apply tsum_congr
  intro h
  unfold low ana pmTerm pm
  ring

/-- Kernel representation with absolute convergence. -/
theorem para_kernel (hf : Slow f) (hu : Slow u) (k : Z d) :
    HasSum (fun h => a.pmSum b h (k-h) * f h * u (k-h)) (a.para b f u k) := by
  obtain ⟨_, _, _, H⟩ := a.pmTerm_sumBd b hf hu
  rw [para_apply]
  simp_rw [pmSum, ← tsum_mul_right, piece_eq]
  rw [Summable.tsum_comm (f := a.pmTerm b f u k) (H k).summable]
  exact (H k).tsum.summable.hasSum

theorem piece_sumBd (hf : Slow f) (hu : Slow u) :
    ∃ (s : ℝ) (C : ℝ), 0 ≤ C ∧ ∀ k, SumBd (fun n => a.piece b f u n k)
      (C * wt k ^ s) := by
  obtain ⟨s, C, hC, H⟩ := a.pmTerm_sumBd b hf hu
  refine ⟨s, C, hC, fun k => ?_⟩
  simp_rw [piece_eq]
  exact ((H k).comp Prod.swap_injective).tsum

theorem piece_hasSum (hf : Slow f) (hu : Slow u) (k) :
    HasSum (fun n => a.piece b f u n k) (a.para b f u k) :=
  let ⟨_, _, _, H⟩ := a.piece_sumBd b hf hu
  (H k).summable.hasSum

theorem slow_para (hf : Slow f) (hu : Slow u) : Slow (a.para b f u) :=
  let ⟨s, C, hC, H⟩ := a.piece_sumBd b hf hu
  ⟨s, C, hC, fun k => (H k).le⟩

theorem pair_para (hf : Slow f) (hu : Slow u) {v : D d} (hv : Fast v) :
    pair (a.para b f u) v = ∑' n, pair (a.piece b f u n) v := by
  obtain ⟨s, C, _, H⟩ := a.piece_sumBd b hf hu
  have hs := (hv.reflect.summable_wt s).mul_left C
  unfold pair
  simp_rw [para_apply, ← tsum_mul_right]
  symm
  refine Summable.tsum_comm (f := fun k n => a.piece b f u n k * v (-k))
    (((SumBd.of_abs hs.norm).bind ?_).summable)
  intro k
  apply SumBd.weaken ((H k).scale (norm_nonneg (v (-k))) (fun i => by simp [mul_comm]))
  rw [← mul_assoc C, mul_comm ‖_‖]
  exact le_abs_self _

/-! ## Algebra -/

section algebra

variable {g v : D d}

theorem para_add_right (hf : Slow f) (hu : Slow u) (hv : Slow v) :
    a.para b f (u+v) = a.para b f u + a.para b f v := by
  funext k
  apply (a.para_kernel b hf (hu.add hv) k).unique
  simp only [Pi.add_apply, mul_add]
  exact (a.para_kernel b hf hu k).add (a.para_kernel b hf hv k)

theorem para_add_left (hf : Slow f) (hg : Slow g) (hu : Slow u) :
    a.para b (f+g) u = a.para b f u + a.para b g u := by
  funext k
  apply (a.para_kernel b (hf.add hg) hu k).unique
  simp only [Pi.add_apply, mul_add, add_mul]
  exact (a.para_kernel b hf hu k).add (a.para_kernel b hg hu k)

theorem dp_para (i : Fin d) (hf : Slow f) (hu : Slow u) :
    dp i (a.para b f u) =
      a.para b (dp i f) u + a.para b f (dp i u) := by
  funext k
  rw [dp]
  apply ((a.para_kernel b hf hu k).mul_left _).unique
  refine ((a.para_kernel b (hf.dp i) hu k).add (a.para_kernel b hf (hu.dp i) k)).congr_fun ?_
  intro h
  simp only [dp, Pi.sub_apply]
  push_cast
  ring

theorem para_smul_left (z : ℂ) (f u : D d) :
    a.para b (z • f) u = z • a.para b f u := by
  funext k
  simp only [para, low_smul, smul_mulD, Pi.smul_apply, smul_eq_mul, tsum_mul_left]

theorem para_smul_right (z : ℂ) (f u : D d) :
    a.para b f (z • u) = z • a.para b f u := by
  have h (n) : a.ana n (z • u) = z • a.ana n u := funext fun _ => mul_left_comm ..
  funext k
  simp only [para, h, mulD_smul, Pi.smul_apply, smul_eq_mul, tsum_mul_left]

/- Names prefixed w (wavelet) to not interfere with extension. -/

theorem w_initial (u : D d) : a.ana 0 u = a.low 0 u := by
  funext k
  simp [ana, anaSym, prev, low]

theorem w_next (n : ℕ) (u : D d) :
    a.ana (n+1) u = a.low (n+1) u - a.low n u := funext fun _ => sub_mul ..

theorem w_conj (n : ℕ) (u : D d) :
    conjD (a.ana n u) = a.ana n (conjD u) := by
  cases n
  · rw [w_initial, w_initial, conjD_low]
  · rw [w_next, w_next, conjD_sub, conjD_low, conjD_low]

theorem w_fast (n : ℕ) (hu : Slow u) : Fast (a.ana n u) := by
  cases n
  · rw [w_initial]
    exact a.fast_low 0 hu
  · rw [w_next]
    exact (a.fast_low _ hu).sub (a.fast_low _ hu)

theorem w_hasSum (u : D d) (k) : HasSum (fun n => a.ana n u k) (u k) := by
  simpa only [ana, one_mul] using (a.hasSum_anaSym (lat k)).mul_right (u k)

theorem conj_para (f u : D d) :
    conjD (a.para b f u) = a.para b (conjD f) (conjD u) := by
  funext k
  rw [conjD, para, para, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [← conjD_low, ← w_conj, ← conjD_mulD]
  rfl

end algebra

theorem para_const_single (z : ℂ) (hu : Slow u) :
    a.para b (Pi.single 0 z) u = z • u := by
  funext k
  rw [← (a.para_kernel b (Slow.single _ _) hu k).tsum_eq, tsum_eq_single 0]
  · simp only [pmSum, pm, sub_zero, lat_zero, sym_zero, one_mul,
      (a.hasSum_anaSym _).tsum_eq, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
  · intro h hh
    rw [Pi.single_eq_of_ne hh, mul_zero, zero_mul]

/-! ## Arbitrary Sobolev level -/

/-- Put the dilation cost up to polynomial loss in a parameter T. -/
theorem smooth_cb (d r k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Stub d) (m : ℕ) ⦃T N : ℝ⦄, 1 ≤ T → 0 ≤ N → 2^m / a.r ≤ T*N →
      ∀ ⦃f A⦄, CBdD r f A → ∀ j ≤ k,
        CBdD j (a.low m f) (N^(j-r) * (C*T^k * A)) := by
  obtain ⟨C, hC, H⟩ := uniform_const_le fun j (_ : j ≤ k) => low_cb d r j
  refine ⟨max 1 C, le_max_left .., fun a m T N hT hN hm f A hf j hj => ?_⟩
  obtain ⟨D, hD, hDC, HD⟩ := H j hj
  apply (HD a _ f A hf).mono
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hf.nonneg
  have := a.pos
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) hD.le).trans ?_
  rw [mul_pow, ← mul_assoc, mul_comm (D * _)]
  gcongr
  · exact le_max_of_le_right hDC
  · exact (Nat.sub_le ..).trans hj

theorem para_cb (d r k : ℕ) :
    ∃ C : Bill, ∀ (t : Tab) (a : Stub d), a.r⁻¹ ≤ t 0 →
      ∀ (b : ℕ), 2^b ≤ t 0 → ∀ ⦃f A⦄, CBdD r f A → ∀ n j, j ≤ k →
        CBdD j (a.low (paraIdx b n) f) ((((2:ℝ)^n)^(0.8:ℝ))^(j-r) * (C t * A)) := by
  obtain ⟨C, hC, H⟩ := smooth_cb d r k
  refine ⟨charge (zero_lt_one.trans_le hC) * (fee 0 * fee 0) ^ k,
    fun t a ha b hb f A hf n => ?_⟩
  exact H a _ (one_le_mul_of_one_le_of_one_le (t.one_le _) (t.one_le _))
    (by positivity) (tariff ha hb n) hf

theorem para_cb_error (d r j : ℕ) (hj : j ≤ r) :
    ∃ C > (0:ℝ), ∀ (a : Stub d) (b : ℕ) ⦃f A⦄, CBdD r f A → ∀ n,
      CBdD j (f - a.low (paraIdx b n) f) (C*A * ((2:ℝ)^n)^(0.8 * ((j:ℝ)-r))) := by
  obtain ⟨C, hC, H⟩ := low_cb_error d r j hj
  refine ⟨C*2^(r-j), by positivity, fun a b f A hf n => (H a _ _ _ hf).mono ?_⟩
  rw [show (j:ℝ)-r = -↑(r-j) by rw [Nat.cast_sub hj, neg_sub], mul_right_comm _ A,
    mul_assoc C (2 ^ _), mul_neg, ← neg_mul, Real.rpow_mul_natCast (by positivity),
    ← mul_pow]
  apply mul_le_mul_of_nonneg_right _ hf.nonneg
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact paraIdx_low b n

theorem bd_para (d : ℕ) (s : ℝ) :
    ∃ C : Bill, ∀ (t : Tab) (a : Stub d), a.r⁻¹ ≤ t 0 →
      ∀ (b : ℕ), 2^b ≤ t 0 → ∀ ⦃f u A B⦄,
      CBdD 0 f A → (tor d).Bd s u B →
      (tor d).Bd s (a.para b f u) (C t * A * B) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (5*|s|)
  obtain ⟨C, H⟩ := solid_mul_band d k s s 0.8 (by constructor <;> norm_num)
    (by price only [hk]) (by price only [hk])
  obtain ⟨D, HD⟩ := para_cb d 0 k
  simp only [Nat.sub_zero] at HD
  refine ⟨C * D, ?_⟩
  intro t a ha b hb f u A B hf hu
  rw [Bill.mul_apply, mul_assoc (C.val t) _ A]
  exact (H t a ha (mul_nonneg (D.nonneg t) hf.nonneg)
    (fun n => by rw [sub_self, Real.rpow_zero, one_mul]; exact HD t a ha b hb hf n) hu).bd

/-! ## Direct comparison -/

private theorem mul_ana_sum (h : Compat f u) (k : Z d) :
    HasSum (fun n => mulD f (a.ana n u) k) (mulD f u k) := by
  obtain ⟨C, hC, H⟩ := sum_norm_anaSym d
  have hp : Summable (Function.uncurry fun l n => f l * a.ana n u (k-l)) := by
    have hc : 0 ≤ C / a.r := div_nonneg hC.le a.pos.le
    refine ((SumBd.of_abs ((h k).norm.mul_right (C/a.r)).norm).bind ?_).summable
    intro l
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hc)]
    exact SumBd.scale (H a (lat (k-l))) (norm_nonneg _) fun n => by
      simp only [Function.uncurry_apply_pair, ana, norm_mul]
      exact le_of_eq (by ring)
  apply hp.prod_symm.prod.hasSum_iff.mpr
  exact hp.tsum_comm.trans (tsum_congr fun l => ((a.w_hasSum u _).mul_left _).tsum_eq)

theorem para_diff (hf : Slow f) (hu : Slow u) (h : Compat f u) :
    a.para b f u - mulD f u =
      fun k => ∑' n, mulD (a.low (paraIdx b n) f - f) (a.ana n u) k := by
  funext k
  rw [Pi.sub_apply, ← ((a.piece_hasSum b hf hu k).sub (a.mul_ana_sum h k)).tsum_eq]
  apply tsum_congr
  intro n
  have ha := a.w_fast n hu
  rw [sub_mulD ((a.fast_low _ hf).slow.compat ha) (hf.compat ha)]
  rfl

theorem low_scaled_error (d r : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (m : ℕ) ⦃f A⦄, CBdD r f A →
      ScaledC r (2^m) (a.low m f - f) (((2:ℝ)^m)^(-(r:ℝ)) * (C*A)) := by
  obtain ⟨C, hC, H⟩ := uniform_const_le (low_cb_error d r)
  refine ⟨C, hC, ?_⟩
  intro a m f A hf j hj
  obtain ⟨D, _, hDC, HD⟩ := H j hj
  rw [← neg_sub f]
  apply (HD a m f A hf).neg.mono
  rw [mul_comm D, ← mul_assoc (_ ^ j), ← mul_assoc _ C, Real.rpow_neg (by positivity),
    Real.rpow_natCast, inv_pow, pow_sub₀ _ (by positivity) hj, mul_inv_rev, inv_inv]
  have := hf.nonneg
  gcongr

-- At band frequency p the coefficient truncation is at q. Cost q^(-r) for
-- the error; raising to output level s costs at the larger of p and q.
-- Extract coarse gain b^(-ε); keep all remaining decay at p.

private theorem direct_freq {p q b s r ε : ℝ} (a : ℝ)
    (hp : 1 ≤ p) (hb : 0 < b)
    (hl : p^(0.8:ℝ) ≤ 2*q) (hc : b^(0.8:ℝ) ≤ 2*q)
    (hs : 0 ≤ s) (he : 0 ≤ ε) (h : ε ≤ 0.8 * (r-s)) :
    max p q ^ s * q^(-r) * p^(-a) ≤
      2^r * (p^(-(0.8*r-s+a-ε)) * b^(-ε)) := by
  have hq : 0 < q := by price only [hl, show 0 < p^(0.8:ℝ) by positivity]
  have hmax : max p q ≤ (2*q) * p^(0.2:ℝ) := by
    apply max_le
    · price +logs only [hp, hl]
    · exact (show q ≤ 2*q by price only [hq]).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hp (by norm_num)))
  have hp' : 0 < p := zero_lt_one.trans_le hp
  price +logs only [hp', hb, hq, show 0 < max p q by positivity,
    Real.rpow_le_rpow (by positivity) hmax hs,
    Real.rpow_le_rpow (by positivity) hc (show 0 ≤ 1.25*ε by positivity),
    Real.rpow_le_rpow (by positivity) hl (show 0 ≤ r-s-1.25*ε by price only [h])]

private theorem direct_price (n b : ℕ) {r s a ε A E C D : ℝ}
    (hs : 0 ≤ s) (he : 0 ≤ ε) (h : ε ≤ 0.8 * (r-s))
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    max ((2:ℝ)^n) (2^paraIdx b n) ^ s *
      (C * (((2:ℝ)^paraIdx b n)^(-r) * (D*A)) * (((2:ℝ)^n)^(-a) * E))
    ≤ ((2:ℝ)^n)^(-(0.8*r-s+a-ε)) * (((2^r * C * D) * ((2:ℝ)^b)^(-ε) * A) * E) := by
  let p := (2:ℝ)^n
  let q := (2:ℝ)^paraIdx b n
  have hp : 1 ≤ p := one_le_pow₀ one_le_two
  have hc : ((2:ℝ)^b)^(0.8:ℝ) ≤ 2*q := by
    simpa only [q, paraIdx, max_comm n b] using paraIdx_low n b
  have h₃ := direct_freq a hp (by positivity) (paraIdx_low b n) hc hs he h
  calc
    _ = (max p q ^ s * q^(-r) * p^(-a)) * (C*D*A*E) := by unfold p q; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans_eq (by unfold p; ring)

theorem bd_para_diff (d r : ℕ) (t s ε : ℝ)
    (hs : 0 ≤ s) (hsr : s ≤ r) (he : 0 ≤ ε)
    (h₁ : ε ≤ 0.8 * (r - s)) (h₂ : ε < 0.8 * r - s + t) :
    ∃ C : Bill, ∀ (x : Tab) (a : Stub d), a.r⁻¹ ≤ x 0 →
      ∀ (b : ℕ) ⦃f u A B⦄, CBdD r f A → (tor d).Bd t u B →
        (tor d).Bd s (a.para b f u - mulD f u) (C x * ((2:ℝ)^b)^(-ε) * A * B) := by
  obtain ⟨C, hC, HC⟩ := scaled_pos d r
  obtain ⟨D, hD, HD⟩ := low_scaled_error d r
  obtain ⟨P, HP⟩ := atBand d t r
  obtain ⟨Q, hQ, HQ⟩ := synthesis_geo d s _ (sub_pos.mpr h₂)
  have hl : 0 < (2:ℝ)^(r:ℝ) * C * D := by positivity
  refine ⟨charge hQ * charge hl * P, ?_⟩
  intro x a ha b f u A B hf hu
  obtain ⟨e, hen, hv⟩ := HP x a ha hu
  have hrt : 0 ≤ ↑r + t := by linarith only [h₂, hs, hsr, he]
  rw [a.para_diff b hf.has.slow hu.has.slow (hf.has.compat hu.has hrt)]
  have := hf.nonneg
  refine (Solid.bd (HQ (hen.const_mul (show 0 ≤ 2^(r:ℝ) * C * D * ((2:ℝ)^b)^(-ε) * A
    by positivity)) _ ?_)).mono (le_of_eq (by simp only [Bill.mul_apply, charge_apply]; ring))
  intro n
  have H := HC ((one_le_pow₀ one_le_two).trans (le_max_left ..))
    ((HD a (paraIdx b n) hf).raise (by positivity) (le_max_right ..))
    ((hv n).toScaledH.raise (by positivity) (le_max_left ..)) hs hsr
  exact H.mono (direct_price n b hs he h₁ hC.le hD.le hf.nonneg (hen.ge _))

end Stub

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
