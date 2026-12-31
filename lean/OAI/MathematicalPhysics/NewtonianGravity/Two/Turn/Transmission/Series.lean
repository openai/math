module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.LinearSpec
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Two.Hyp.Hyperbolic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Transmission

open Filter
open scoped Topology

namespace Series

/-! ## Power series with bounded coefficients -/

private def ps (a : ℕ → ℂ) (x : ℝ) : ℂ := ∑' n, a n * (x : ℂ) ^ n

private def Has (a : ℕ → ℂ) (x : ℝ) (u : ℂ) : Prop :=
  HasSum (fun n => a n * (x : ℂ) ^ n) u

private def Bnd (a : ℕ → ℂ) : Prop := atTop.IsBoundedUnder (· ≤ ·) (fun n => ‖a n‖)

private def pad (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => a n

private def diff (a : ℕ → ℂ) : ℕ → ℂ := a - pad a

variable {a b : ℕ → ℂ} {x : ℝ} {u v : ℂ}

private theorem Has.eq (ha : Has a x u) : ps a x = u := HasSum.tsum_eq ha

private theorem Has.sub (ha : Has a x u) (hb : Has b x v) : Has (a - b) x (u - v) :=
  (HasSum.sub ha hb).congr_fun fun _ => sub_mul ..

private theorem Has.scale (ha : Has a x u) (k : ℂ) : Has (k • a) x (k * u) :=
  (HasSum.mul_left k ha).congr_fun fun _ => mul_assoc ..

private theorem Has.pad (ha : Has a x u) : Has (pad a) x (x * u) := by
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one, Series.pad, zero_mul, sub_zero]
  exact (HasSum.mul_left (x:ℂ) ha).congr_fun fun n => by
    rw [pow_succ', mul_left_comm]
    rfl

private theorem Has.diff (ha : Has a x u) : Has (diff a) x ((1-x)*u) := by
  rw [sub_mul, one_mul]
  exact ha.sub ha.pad

private theorem has_zero (a : ℕ → ℂ) : Has a 0 (a 0) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Complex.ofReal_zero, pow_succ, mul_zero, Finset.sum_range_one, pow_zero,
    mul_one, sub_self]
  exact hasSum_zero

private theorem Bnd.bound (ha : Bnd a) : ∃ C, ∀ n, ‖a n‖ ≤ C := by
  obtain ⟨C, hC⟩ := IsBoundedUnder.bddAbove_range ha
  exact ⟨C, fun n => hC ⟨n, rfl⟩⟩

private theorem Bnd.has (ha : Bnd a) (hx : |x| < 1) : Has a x (ps a x) := by
  obtain ⟨C, hC⟩ := ha.bound
  apply Summable.hasSum
  refine ((summable_geometric_of_lt_one (abs_nonneg _) hx).mul_left C).of_norm_bounded fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC _) (pow_nonneg (abs_nonneg _) _)

private theorem hasDeriv_ps {k : ℂ} (hx : |x| < 1) (hb : Bnd b)
    (h : ∀ n : ℕ, (n+1 : ℂ) * a (n+1) = k * b n) :
    HasDerivAt (ps a) (k * ps b x) x := by
  obtain ⟨C, hC⟩ := hb.bound
  obtain ⟨r, hxr, hr⟩ := exists_between hx
  have hr0 : 0 < r := (abs_nonneg _).trans_lt hxr
  let g' (n : ℕ) (y : ℝ) := n * a n * (y : ℂ) ^ (n-1)
  have hd : HasSum (fun n => g' n x) (k * ps b x) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [g', Nat.cast_add, Nat.cast_one, h, Nat.add_sub_cancel, Finset.sum_range_one,
      Nat.cast_zero, zero_mul, sub_zero]
    exact (hb.has hx).scale k
  have hu : Summable (fun n : ℕ => ‖k‖ * C * r ^ (n-1)) := by
    rw [← summable_nat_add_iff 1]
    simp only [Nat.add_sub_cancel]
    exact (summable_geometric_of_lt_one hr0.le hr).mul_left _
  rw [← hd.tsum_eq]
  refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo ?_ ?_
    ⟨neg_lt_zero.mpr hr0, hr0⟩ (HasSum.summable (has_zero a)) (abs_lt.mp hxr)
  · intro n y _
    have hp := (hasDerivAt_id' y).ofReal_comp
    refine ((hp.pow n).const_mul (a n)).congr_deriv ?_
    rw [Complex.ofReal_one, mul_one, ← mul_assoc, mul_comm (a n)]
  · intro n y hy
    unfold g'
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hk : 0 ≤ ‖k‖ * C := mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
    refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le _)
      (pow_nonneg (abs_nonneg _) _) hk
    cases n with
    | zero => rwa [Nat.cast_zero, zero_mul, norm_zero]
    | succ n =>
      rw [Nat.cast_succ, h, norm_mul]
      exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)

private theorem abel
    (ha : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 u)) :
    Tendsto (ps a) (𝓝[<] 1) (𝓝 u) :=
  tendsto_map'_iff.mp (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt ha)

private theorem abel_diff (ha : Tendsto a atTop (𝓝 u)) :
    Tendsto (ps (diff a)) (𝓝[<] 1) (𝓝 u) := by
  apply abel
  rw [← tendsto_add_atTop_iff_nat 1]
  refine ha.congr fun n => ?_
  induction n with
  | zero => rw [Finset.sum_range_one, diff, Pi.sub_apply, pad, sub_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, diff, Pi.sub_apply, pad, add_sub_cancel]

/-! ## The coefficients and the connection datum

Write `q = iw`. We use two sequences:

* reference coefficients `c`, with `n c_n = (n-q) c_{n-1}`,
* hypergeometric coefficients `h`, with `n(n+q) h_n = (n+ℓ)(n-1-ℓ) h_{n-1}`.

With `m_n = - n h_n / q`, we shall prove `m_n - B c_n → 0` with
`B = sin(πℓ)/sin(πq)`.
-/

open scoped Real ComplexConjugate

private structure Good (q : ℂ) : Prop where
  ne : q ≠ 0
  star : conj q = -q
  sin : Complex.sin (π*q) ≠ 0

private def B (q ℓ : ℂ) : ℂ := Complex.sin (π*ℓ) / Complex.sin (π*q)

private def c (q : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => (n+1-q) * c q n / (n+1)

private def h (q ℓ : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => ((n+1+ℓ)*(n-ℓ) * h q ℓ n) / ((n+1)*(n+1+q))

private def m (q ℓ : ℂ) (n : ℕ) : ℂ := -q⁻¹ * n * h q ℓ n

private theorem succ_ne (n : ℕ) : (n+1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero _

private theorem c_rec (q : ℂ) (n : ℕ) : (n+1) * c q (n+1) = (n+1-q) * c q n :=
  mul_div_cancel₀ _ (succ_ne _)

variable {q : ℂ} (hq : Good q) (ℓ : ℂ)
include hq

private theorem h_rec (n : ℕ) :
    ((n+1)*(n+1+q)) * h q ℓ (n+1) = (n+1+ℓ)*(n-ℓ) * h q ℓ n := by
  have hk : (n:ℂ)+1+q ≠ 0 := by
    intro h0
    have hc := congrArg (conj : ℂ → ℂ) h0
    rw [map_add, map_add, map_one, map_natCast, hq.star, map_zero] at hc
    apply hq.ne
    vector [h0, hc]
  exact mul_div_cancel₀ _ (mul_ne_zero (succ_ne _) hk)

/-- Product calculation common to both sequences. -/
private theorem euler (X : ℕ → ℂ) (hx : q * X 0 = ℓ)
    (hr : ∀ n : ℕ, ((n+1)*(n+1+q)) * X (n+1) =
      (((n:ℂ)+1)^2 - ℓ^2) * X n) :
    Tendsto (fun n => π*q * (X n * conj (c q n))) atTop (𝓝 (Complex.sin (π*ℓ))) := by
  refine (Complex.tendsto_euler_sin_prod ℓ).congr fun n => ?_
  induction n with
  | zero =>
    rw [Finset.prod_range_zero, mul_one, c, map_one, mul_one, mul_assoc, hx]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, mul_assoc]
    congr 1
    have hc := congrArg (conj : ℂ → ℂ) (c_rec q n)
    rw [map_mul, map_mul, map_sub, map_add, map_natCast, map_one, hq.star, sub_neg_eq_add] at hc
    have hk := pow_ne_zero 2 (succ_ne n)
    rw [one_sub_div hk, ← mul_div_assoc, div_eq_iff hk]
    -- k(k+q)X'=(k²-ℓ²)X; k c̅'=(k+q)c̅
    vector [hr n, hc]

private theorem euler_c :
    Tendsto (fun n => π*q * (c q n * conj (c q n))) atTop (𝓝 (Complex.sin (π*q))) := by
  apply euler hq q _ (mul_one q)
  intro n
  vector [c_rec q n]

private theorem euler_m :
    Tendsto (fun n => π*q * ((1-ℓ/n) * m q ℓ n * conj (c q n)))
      atTop (𝓝 (Complex.sin (π*ℓ))) := by
  refine (euler hq ℓ (fun n => -q⁻¹ * (n-ℓ) * h q ℓ n) ?_ ?_).congr' ?_
  · rw [Nat.cast_zero, h, mul_one, zero_sub, neg_mul_neg, mul_inv_cancel_left₀ hq.ne]
  · intro n
    rw [Nat.cast_add, Nat.cast_one]
    vector [h_rec hq ℓ n]
  · refine (eventually_gt_atTop 0).mono fun n hn => ?_
    unfold m
    dsimp only
    rw [← mul_assoc (1-ℓ/_), mul_left_comm (1-ℓ/_),
      one_sub_div (Nat.cast_ne_zero.mpr hn.ne'), div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

private theorem comparison :
    Bnd (c q) ∧ Bnd (m q ℓ) ∧ Tendsto (m q ℓ - B q ℓ • c q) atTop (𝓝 0) := by
  have he := euler_c hq
  have hp : π*q ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hq.ne
  have hc : ∀ᶠ n in atTop, c q n ≠ 0 :=
    (he.eventually_ne hq.sin).mono fun _ hn =>
      left_ne_zero_of_mul (right_ne_zero_of_mul hn)
  have ha : Tendsto (fun n : ℕ => 1-ℓ/n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_div_atTop_nhds_zero_nat ℓ).const_sub 1
  have hr : Tendsto (fun n => m q ℓ n / c q n) atTop (𝓝 (B q ℓ)) := by
    have ht := ((euler_m hq ℓ).div he hq.sin).div ha one_ne_zero
    rw [div_one] at ht
    refine ht.congr' ((hc.and (ha.eventually_ne one_ne_zero)).mono fun n ⟨hn, hn'⟩ => ?_)
    dsimp only [Pi.div_apply]
    rw [mul_div_mul_left _ _ hp, mul_div_mul_right _ _ ((map_ne_zero (starRingEnd ℂ)).mpr hn),
      mul_div_assoc, mul_div_cancel_left₀ _ hn']
  obtain ⟨C, hC⟩ : ∃ C, Tendsto (fun n => ‖c q n‖) atTop (𝓝 C) := by
    refine ⟨_, ((he.div_const (π*q)).norm.sqrt).congr fun n => ?_⟩
    rw [mul_div_cancel_left₀ _ hp, norm_mul, Complex.norm_conj,
      ← sq, Real.sqrt_sq (norm_nonneg _)]
  have hm : Tendsto (fun n => ‖m q ℓ n‖) atTop (𝓝 (‖B q ℓ‖*C)) := by
    refine (hr.norm.mul hC).congr' (hc.mono fun n hn => ?_)
    dsimp only
    rw [← norm_mul, div_mul_cancel₀ _ hn]
  refine ⟨hC.isBoundedUnder_le, hm.isBoundedUnder_le,
    tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hl := (hr.sub_const (B q ℓ)).norm.mul hC
  rw [sub_self, norm_zero, zero_mul] at hl
  refine hl.congr' (hc.mono fun n hn => ?_)
  dsimp only
  rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hn]
  rfl

private theorem m_eq (n : ℕ) : (n:ℂ) * h q ℓ n = -q * m q ℓ n := by
  rw [m, mul_assoc _ _ (h ..), ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hq.ne, one_mul]

private theorem bnd_h : Bnd (h q ℓ) := by
  have hm := (comparison hq ℓ).2.1
  have ht : Tendsto (h q ℓ) atTop (𝓝 0) := by
    refine ((tendsto_const_div_atTop_nhds_zero_nat (-q)).zero_mul_isBoundedUnder_le
      (g := m q ℓ) hm).congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    rw [div_mul_eq_mul_div, ← m_eq hq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact ht.norm.isBoundedUnder_le

private def f (q ℓ : ℂ) : ℕ → ℂ := h q ℓ - diff (m q ℓ)

private theorem f_rec (n : ℕ) :
    (n+1) * f q ℓ (n+1) = (-q⁻¹ * (ℓ*(ℓ+1))) * h q ℓ n := by
  rw [f, diff, Pi.sub_apply, Pi.sub_apply, pad, m, m, Nat.cast_add, Nat.cast_one]
  vector [h_rec hq ℓ n, hq.ne]

private theorem summable_f : Summable (f q ℓ) := by
  obtain ⟨C, hC⟩ := (comparison hq ℓ).2.1.bound
  let K := (-q⁻¹ * (ℓ*(ℓ+1))) * (-q)
  have hp := Real.summable_one_div_nat_pow.mpr (show 1 < 2 from Nat.lt_succ_self _)
  rw [← summable_nat_add_iff 1]
  refine (hp.mul_left (‖K‖*C)).of_norm_bounded_eventually_nat
    ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have he : n*((n:ℂ)+1) * f q ℓ (n+1) = K * m q ℓ n := by
    rw [mul_assoc, f_rec hq, mul_left_comm, m_eq hq, ← mul_assoc]
  have hpos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm := congrArg norm he
  rw [norm_mul, norm_mul, norm_mul, ← Nat.cast_add_one (R := ℂ),
    Complex.norm_natCast, Complex.norm_natCast, Nat.cast_add_one] at hnorm
  est [hnorm, hpos, hC n]

/-! ## The reference and hypergeometric series -/

private theorem reference (hx : |x| < 1) :
    (1-x) * ps (c q) x = Complex.exp (q * Real.log (1-x)) := by
  have hc := (comparison hq 0).1
  let r := diff (c q)
  let F (x : ℝ) := ps r x * Complex.exp (-q * Real.log (1-x))
  have hd (z : ℝ) (hz : z ∈ Set.Ioo (-1) 1) : HasDerivAt F 0 z := by
    have hr : HasDerivAt (ps r) (-q * ps (c q) z) z :=
      hasDeriv_ps (abs_lt.mpr hz) hc fun n => by
        unfold r
        rw [diff, Pi.sub_apply, pad, mul_sub, c_rec, sub_mul, sub_right_comm, sub_self,
          zero_sub, neg_mul]
    have hp := sub_ne_zero.mpr hz.2.ne'
    have hl := (((hasDerivAt_id' z).const_sub 1).log hp).ofReal_comp
    refine (hr.mul (hl.const_mul (-q)).cexp).congr_deriv ?_
    rw [(hc.has (abs_lt.mpr hz)).diff.eq]
    vector [hp]
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero (f := F) isPreconnected_Ioo
    (fun _ hz => (hd _ hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (hd _ hz).deriv) (abs_lt.mp hx) ⟨neg_one_lt_zero, zero_lt_one⟩
  unfold F at he
  rw [(hc.has hx).diff.eq, neg_mul, Complex.exp_neg, ← div_eq_mul_inv, (has_zero r).eq] at he
  simp only [r, diff, Pi.sub_apply, pad, c, sub_zero, Real.log_one, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one] at he
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp he

private theorem diff_eq (hx : |x| < 1) :
    ps (h q ℓ) x - ps (f q ℓ) x = (1-x) * ps (m q ℓ) x := by
  have hm := (comparison hq ℓ).2.1.has hx
  have he := (((bnd_h hq ℓ).has hx).sub hm.diff).eq
  rw [f, he, sub_sub_cancel]

private theorem ps_h (hx : |x| < 1) :
    ∃ d, HasDerivAt (ps (h q ℓ)) d x ∧
      x * (1-x) * d = -q * (ps (h q ℓ) x - ps (f q ℓ) x) := by
  let b n := m q ℓ (n+1)
  have hb : Bnd b := by
    obtain ⟨C, hC⟩ := (comparison hq ℓ).2.1.bound
    exact ⟨C, eventually_map.mpr (Eventually.of_forall fun n => hC _)⟩
  have hm : m q ℓ = pad b := by
    funext n
    cases n with
    | zero => rw [m, Nat.cast_zero, mul_zero, zero_mul, pad]
    | succ _ => rfl
  refine ⟨_, hasDeriv_ps (k := -q) hx hb (fun n => ?_), ?_⟩
  · rw [← Nat.cast_add_one, m_eq hq]
  · rw [diff_eq hq ℓ hx, hm, (hb.has hx).pad.eq]
    vector

private theorem ps_f (hx : |x| < 1) :
    HasDerivAt (ps (f q ℓ)) (-q⁻¹ * (ℓ*(ℓ+1)) * ps (h q ℓ) x) x :=
  hasDeriv_ps hx (bnd_h hq ℓ) (f_rec hq ℓ)

private theorem ps_right :
    Tendsto (fun x => ps (h q ℓ) x - ps (f q ℓ) x -
      B q ℓ * Complex.exp (q * Real.log (1-x))) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨hc, hm, he⟩ := comparison hq ℓ
  have hx : ∀ᶠ x : ℝ in 𝓝[<] 1, |x| < 1 :=
    mem_of_superset (Ioo_mem_nhdsLT (neg_one_lt_zero.trans zero_lt_one))
      (fun _ hz => abs_lt.mpr hz)
  refine (abel_diff he).congr' (hx.mono fun x hx => ?_)
  dsimp only
  rw [((hm.has hx).sub ((hc.has hx).scale (B q ℓ))).diff.eq, diff_eq hq ℓ hx,
    mul_sub, mul_left_comm _ (B q ℓ), reference hq hx]

private theorem ps_left :
    Tendsto (ps (h q ℓ)) (𝓝 0) (𝓝 1) ∧ Tendsto (ps (f q ℓ)) (𝓝 0) (𝓝 1) := by
  have hx : |(0 : ℝ)| < 1 := abs_zero.trans_lt zero_lt_one
  obtain ⟨_, hd, -⟩ := ps_h hq ℓ hx
  have hh := hd.continuousAt.tendsto
  rw [(has_zero _).eq, h] at hh
  have hf := (ps_f hq ℓ hx).continuousAt.tendsto
  rw [(has_zero _).eq] at hf
  have he : f q ℓ 0 = 1 := by
    rw [f, diff, Pi.sub_apply, Pi.sub_apply, pad, m, Nat.cast_zero, mul_zero, zero_mul,
      sub_zero, sub_zero, h]
  exact ⟨hh, he ▸ hf⟩

end Series

/-! ## Pöschl–Teller transmission -/

open Real
open scoped ComplexConjugate

variable {ν ℓ : ℝ}

@[expose] public section

def iw (ν : ℝ) : ℂ := freq ν * Complex.I

/-- Unscaled oscillator encoding. -/
def code (ν y v : ℝ) : ℂ := y + (iw ν)⁻¹ * v

/-- Wave amplitude, i.e. the encoding corrected for free oscillation. -/
def signal (ν : ℝ) (y v : ℝ → ℝ) (t : ℝ) : ℂ :=
  conj (wave ν t) * code ν (y t) (v t)

def potential (ℓ t : ℝ) : ℝ := ℓ * (ℓ+1) * (cosh t)⁻¹ ^ 2

/-- The Pöschl–Teller equation. -/
structure PT (ν ℓ : ℝ) (y v : ℝ → ℝ) : Prop where
  dy (t : ℝ) : HasDerivAt y (v t) t
  dv (t : ℝ) : HasDerivAt v (-(freq ν ^ 2 + potential ℓ t) * y t) t

/-- Off-diagonal transmission coefficient. -/
def reflCoeff (ν ℓ : ℝ) : ℂ :=
  -(sin (π * ℓ) / sinh (π * freq ν) : ℝ) * Complex.I

theorem wave_eq (ν t : ℝ) : wave ν t = Complex.exp (iw ν * t) := by
  rw [wave, Complex.ofReal_mul, iw, mul_right_comm]

theorem wave_zero (ν : ℝ) : wave ν 0 = 1 := by
  rw [wave_eq, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

theorem wave_add (ν t u : ℝ) : wave ν (t+u) = wave ν t * wave ν u := by
  rw [wave_eq, wave_eq, wave_eq, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem iw_conj (ν : ℝ) : conj (iw ν) = -iw ν := by
  rw [iw, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

theorem wave_neg (ν t : ℝ) : wave ν (-t) = conj (wave ν t) := by
  rw [wave_eq, wave_eq, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, iw_conj,
    Complex.ofReal_neg, mul_neg, neg_mul]

theorem wave_unit (ν t : ℝ) : wave ν t * conj (wave ν t) = 1 := by
  rw [← wave_neg, ← wave_add, add_neg_cancel, wave_zero]

theorem wave_norm (ν t : ℝ) : ‖wave ν t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_hasDerivAt (ν t : ℝ) :
    HasDerivAt (wave ν) (wave ν t * iw ν) t := by
  rw [funext (wave_eq ν)]
  simpa only [Complex.ofReal_one, mul_one] using
    ((hasDerivAt_id' t).ofReal_comp.const_mul (iw ν)).cexp

end

private def coupling (ν ℓ t : ℝ) : ℂ :=
  -(iw ν)⁻¹ * potential ℓ t / 2

/-- The oscillator equation rewritten for amplitudes of the two free waves. -/
private def Packet (ν ℓ : ℝ) (a b : ℝ → ℂ) : Prop :=
  ∀ t, HasDerivAt a (coupling ν ℓ t * (a t + conj (wave ν t ^ 2) * b t)) t ∧
    HasDerivAt b (-coupling ν ℓ t * (b t + wave ν t ^ 2 * a t)) t

private theorem conj_coupling (ν ℓ t : ℝ) :
    conj (coupling ν ℓ t) = -coupling ν ℓ t := by
  unfold coupling iw
  vector

private theorem deriv_conj {a : ℝ → ℂ} {a' : ℂ} {t : ℝ} (ha : HasDerivAt a a' t) :
    HasDerivAt (fun z => conj (a z)) (conj a') t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t ha

private theorem Packet.pairing {a b x y : ℝ → ℂ} (p : Packet ν ℓ x y) (q : Packet ν ℓ a b)
    (s t : ℝ) :
    x s * conj (a s) - y s * conj (b s) = x t * conj (a t) - y t * conj (b t) := by
  have h (t) : HasDerivAt (fun u => x u * conj (a u) - y u * conj (b u)) 0 t := by
    refine (((p t).1.mul (deriv_conj (q t).1)).sub
      ((p t).2.mul (deriv_conj (q t).2))).congr_deriv ?_
    vector [conj_coupling ν ℓ t]
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s t

private theorem packet_signal (hw : 0 < freq ν) {y v : ℝ → ℝ} (p : PT ν ℓ y v) :
    Packet ν ℓ (signal ν y v) (fun t => conj (signal ν y v t)) := by
  intro t
  refine (fun h => ⟨h, (deriv_conj h).congr_deriv ?_⟩) ?_
  · refine ((deriv_conj (wave_hasDerivAt ν t)).mul
      ((p.dy t).ofReal_comp.add ((p.dv t).ofReal_comp.const_mul (iw ν)⁻¹))).congr_deriv ?_
    dsimp only [coupling, signal, code, iw, Pi.add_apply]
    vector [hw, wave_unit ν t]
  · simp only [map_mul, map_add, conj_coupling, starRingEnd_self_apply]

/-! ## Fundamental packet from the series -/

namespace Series

open OAI.MathematicalPhysics.NewtonianGravity.Two.Hyp

private def z (t : ℝ) : ℝ := (1 + tanh t) / 2

private theorem z_pos (t : ℝ) : 0 < z t := by
  unfold z
  est [neg_one_lt_tanh t]

private theorem z_lt (t : ℝ) : z t < 1 := by
  unfold z
  est [tanh_lt_one t]

private theorem z_left : Tendsto z atBot (𝓝 0) := by
  unfold z
  simpa only [add_neg_cancel, zero_div] using
    (tendsto_tanh_atBot.const_add 1).div_const 2

private theorem z_right : Tendsto z atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall z_lt⟩
  unfold z
  simpa only [one_add_one_eq_two, div_self (two_ne_zero' ℝ)] using
    (tendsto_tanh_atTop.const_add 1).div_const 2

private theorem z_shift (ν t : ℝ) :
    wave ν t ^ 2 * Complex.exp (iw ν * log (1-z t)) =
      Complex.exp (iw ν * log (z t)) := by
  have he : exp (t+t) * (1-z t) = z t := by
    rw [exp_add, z, tanh_eq_sinh_div_cosh]
    est [cosh_pos t, cosh_sq_sub_sinh_sq t, cosh_add_sinh t]
  have hl : t+t + log (1-z t) = log (z t) := by
    simpa only [log_mul (exp_pos _).ne' (sub_pos.mpr (z_lt _)).ne', log_exp] using
      congrArg log he
  rw [sq, ← wave_add, wave_eq, ← Complex.exp_add, ← mul_add,
    ← Complex.ofReal_add, hl]

private def aFun (ν ℓ : ℝ) := ps (f (iw ν) ℓ) ∘ z

private def hFun (ν ℓ : ℝ) := ps (h (iw ν) ℓ) ∘ z

private def bFun (ν ℓ t : ℝ) :=
  wave ν t ^ 2 * (hFun ν ℓ t - aFun ν ℓ t)

private theorem fundamental (hq : Good (iw ν)) (ℓ : ℝ) :
    Packet ν ℓ (aFun ν ℓ) (bFun ν ℓ) := by
  intro t
  have hz : HasDerivAt z ((cosh t)⁻¹ ^ 2 / 2) t :=
    ((hasDerivAt_tanh t).const_add 1).div_const 2
  have hx : |z t| < 1 := by rw [abs_of_pos (z_pos t)]; exact z_lt t
  have hd : HasDerivAt (aFun ν ℓ) (coupling ν ℓ t * hFun ν ℓ t) t := by
    refine ((ps_f hq ℓ hx).scomp t hz).congr_deriv ?_
    dsimp only [coupling, potential, hFun, Function.comp_apply]
    vector
  have hh : HasDerivAt (hFun ν ℓ) (-2 * iw ν * (hFun ν ℓ t - aFun ν ℓ t)) t := by
    have he : (cosh t)⁻¹ ^ 2 / 2 = 2 * (z t * (1-z t)) := by
      unfold z
      est [tanh_sq_add_sech_sq t]
    rw [he] at hz
    obtain ⟨_, hv, hv'⟩ := ps_h hq ℓ hx
    refine (hv.scomp t hz).congr_deriv ?_
    dsimp only [hFun, aFun, Function.comp_apply]
    vector [hv']
  constructor
  · refine hd.congr_deriv ?_
    unfold bFun
    vector [wave_unit ν t]
  · refine (((wave_hasDerivAt ν t).pow 2).mul (hh.sub hd)).congr_deriv ?_
    rw [bFun]
    dsimp only [Pi.sub_apply, Pi.pow_apply]
    vector

private theorem wave_sq_zero_mul {l : Filter ℝ} {r : ℝ → ℂ}
    (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun t => wave ν t ^ 2 * r t) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hr ⊢
  simpa only [norm_mul, norm_pow, wave_norm, one_pow, one_mul] using hr

private theorem b_right (hq : Good (iw ν)) (ℓ : ℝ) :
    Tendsto (bFun ν ℓ) atTop (𝓝 (B (iw ν) ℓ)) := by
  have hz1 := tendsto_nhdsWithin_iff.mp z_right |>.1
  have hr : Tendsto (fun t => Complex.exp (iw ν * log (z t))) atTop (𝓝 1) := by
    simpa only [log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using
      (((hz1.log one_ne_zero).ofReal).const_mul (iw ν)).cexp
  have he := (wave_sq_zero_mul (ν := ν) ((ps_right hq ℓ).comp z_right)).add
    (hr.const_mul (B (iw ν) ℓ))
  rw [mul_one, zero_add] at he
  refine he.congr fun t => ?_
  rw [Function.comp_apply, mul_sub, mul_left_comm _ (B _ _), z_shift, sub_add_cancel]
  rfl

private theorem packets (hw : 0 < freq ν) (ℓ : ℝ) :
    ∃ a b α, Packet ν ℓ a b ∧
      Tendsto a atBot (𝓝 1) ∧ Tendsto b atBot (𝓝 0) ∧
      Tendsto a atTop (𝓝 α) ∧ Tendsto b atTop (𝓝 (reflCoeff ν ℓ)) := by
  have he : Complex.sin (π*iw ν) = sinh (π*freq ν) * Complex.I := by
    rw [iw, ← mul_assoc, Complex.sin_mul_I, Complex.ofReal_sinh, Complex.ofReal_mul]
  have hq : Good (iw ν) :=
    ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne') Complex.I_ne_zero, iw_conj ν,
      he.trans_ne (mul_ne_zero (Complex.ofReal_ne_zero.mpr
        (sinh_pos_iff.mpr (mul_pos Real.pi_pos hw)).ne') Complex.I_ne_zero)⟩
  have hr : reflCoeff ν ℓ = B (iw ν) ℓ := by
    rw [reflCoeff, B, he, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_mul,
      div_mul_eq_div_div, div_eq_mul_inv _ Complex.I, Complex.inv_I, mul_neg, neg_mul]
  rw [hr]
  obtain ⟨hh, hf⟩ := ps_left hq ℓ
  refine ⟨_, _, _, fundamental hq ℓ, hf.comp z_left, wave_sq_zero_mul ?_,
    (abel (summable_f hq ℓ).hasSum.tendsto_sum_nat).comp z_right, b_right hq ℓ⟩
  have ht := (hh.sub hf).comp z_left
  rw [sub_self] at ht
  exact ht

end Series

/-! ## Transmission formula -/

public theorem tendsto_conj {ι : Type*} {l : Filter ι} {f : ι → ℂ} {x : ℂ}
    (h : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => conj (f i)) l (𝓝 (conj x)) :=
  h.star

private theorem signal_zero (hw : 0 < freq ν) {y v : ℝ → ℝ} (t : ℝ)
    (h : signal ν y v t = 0) : y t = 0 ∧ v t = 0 := by
  unfold signal code iw at h
  constructor <;> vector [h, hw, wave_unit ν t]

/-- With free oscillations factored out, solutions are asymptotically constant
at both ends. `α` and `β` encode the real-linear transfer function. -/
public structure Scatters (ν ℓ : ℝ) (α β : ℂ) : Prop where
  det : α * conj α - β * conj β = 1
  limits {y v} (p : PT ν ℓ y v) :
    ∃ ζ, Tendsto (signal ν y v) atBot (𝓝 ζ) ∧
      Tendsto (signal ν y v) atTop (𝓝 (α * ζ + conj β * conj ζ)) ∧
      (ζ = 0 → ∀ t, y t = 0 ∧ v t = 0)

/-- Scalar transmission theorem. -/
public theorem scattering (hw : 0 < freq ν) (ℓ : ℝ) :
    ∃ α, Scatters ν ℓ α (reflCoeff ν ℓ) := by
  obtain ⟨a, b, α, q, ha, hb, ha', hb'⟩ := Series.packets hw ℓ
  -- Conservation of the indefinite Hermitian product gives both the determinant
  -- and the coordinates of any solution in the fundamental system.
  have hd (t : ℝ) : a t * conj (a t) - b t * conj (b t) = 1 := by
    have hl := (ha.mul (tendsto_conj ha)).sub (hb.mul (tendsto_conj hb))
    rw [map_one, mul_one, zero_mul, sub_zero] at hl
    exact tendsto_nhds_unique tendsto_const_nhds (hl.congr fun s => q.pairing q s t)
  refine ⟨α, ?_, ?_⟩
  · exact tendsto_nhds_unique
      ((ha'.mul (tendsto_conj ha')).sub (hb'.mul (tendsto_conj hb')))
      (tendsto_const_nhds.congr fun t => (hd t).symm)
  · intro y v p
    let x := signal ν y v
    let ζ := x 0 * conj (a 0) - conj (x 0) * conj (b 0)
    have he : signal ν y v = fun t => a t * ζ + conj (b t) * conj ζ := by
      funext t
      have hc : ζ = x t * conj (a t) - conj (x t) * conj (b t) :=
        (packet_signal hw p).pairing q 0 t
      change x t = _
      rw [hc]
      vector [hd t]
    refine ⟨ζ, ?_, ?_, fun h t => signal_zero hw t ?_⟩
    · rw [he]
      simpa only [one_mul, map_zero, zero_mul, add_zero] using
        (ha.mul_const ζ).add ((tendsto_conj hb).mul_const (conj ζ))
    · rw [he]
      exact (ha'.mul_const ζ).add ((tendsto_conj hb').mul_const (conj ζ))
    · simp only [he, h, map_zero, mul_zero, add_zero]

/-! ## Transport data

This is the interface between the ODE calculation and the choice of angles.
It records the form of the real-linear transfer matrices for sampled oscillations,
before any choice of phase or frames.
-/

@[expose] public section

def skew (c : ℝ) (F x : ℂ) : ℂ := -c * Complex.I * x + F * conj x

def spin (ν : ℝ) (F : ℂ) (d : ℝ) : ℂ := wave ν d ^ 2 * F

def Mag (c : ℝ) (F : ℂ) : Prop := F * conj F = 1 + (c : ℂ)^2

structure Transport (ν c : ℝ) (H E N : ℂ) : Prop where
  freq_pos : 0 < freq ν
  small : c ∈ Set.Ioo 0 1
  magH : Mag c H
  magE : Mag c E
  magN : Mag c N
  sep : ∃ m : ℂ, 0 < m.re ∧ m.im < 0 ∧ m * E = conj m * N
  east_north_turn (d L : ℝ) {z} (hz : OnTurn ν z) (x : Side → ℂ × ℂ)
      (hs : ∀ s, Sample ν z s s (d-L) L (x s)) :
    (x .future).1 = skew c (spin ν E d) (x .past).1 ∧
    (x .future).2 = skew c (spin ν N d) (x .past).2 ∧
    (x .past = 0 → z = 0)
  recollapse (L : ℝ) {z} (hz : OnRecollapse ν z) (x : Side → ℂ × ℂ)
      (hs : ∀ s, Sample ν z s s.flip L L (x s)) :
    (x .past).1 = skew c H (x .future).1 ∧
    (x .past).2 = skew c H (x .future).2 ∧
    (x .future = 0 → z = 0)

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Transmission
