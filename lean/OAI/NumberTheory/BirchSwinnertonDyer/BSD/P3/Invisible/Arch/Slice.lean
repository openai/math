module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Arch.Tone
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Slice-wise exponential sublevel estimate

Pick a direction separating the exponents; each 1D restriction of a
nonzero integral Laurent polynomial is up to a monomial a polynomial
of fixed degree b with leading coefficient bounded below by 1. Thus
at most b points on each translated 1D grid of size n are bad at level
(2n)⁻ᵇ. By translation invariance, bad-set measure ≤ b/n.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible

namespace Arch

open UnitAddTorus MeasureTheory Filter Polynomial

variable {d : ℕ}

private def slope (v m : Fin d → ℤ) : ℤ := ∑ i, m i * v i

private theorem choose_slope (s : Finset (Fin d → ℤ)) :
    ∃ v : Fin d → ℤ, Set.InjOn (slope v) s := by
  let poly (m : Fin d → ℤ) : ℤ[X] := ∑ i, monomial i.val (m i)
  have coeffs (m : Fin d → ℤ) (i : Fin d) : (poly m).coeff i.val = m i := by
    simp [poly, finsetSum_coeff, coeff_monomial, Fin.val_inj]
  have h : ∀ᶠ t : ℤ in cofinite, ∀ m ∈ s, ∀ l ∈ s,
      (poly m).eval t = (poly l).eval t → m = l := by
    simp only [eventually_all_finset]
    intro m _ l _
    obtain eq | ne := eq_or_ne (poly m) (poly l)
    · filter_upwards with t ht
      funext i
      rw [← coeffs m, ← coeffs l, eq]
    have h : ∀ᶠ t : ℤ in cofinite, ¬ (poly m - poly l).IsRoot t :=
      (_root_.Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr ne)).compl_mem_cofinite
    filter_upwards [h] with t ht he
    exact (ht (by rw [IsRoot, eval_sub, he, sub_self])).elim
  obtain ⟨t, ht⟩ := h.exists
  refine ⟨fun i => t ^ i.val, fun m hm l hl he => ht m hm l hl ?_⟩
  simpa only [slope, poly, eval_finsetSum, eval_monomial] using he

private def ray (v : Fin d → ℤ) (y : UnitAddCircle) : T d := fun i => v i • y

private theorem chord_ray (v m : Fin d → ℤ) (y : UnitAddCircle) :
    mFourier m (ray v y) = fourier (slope v m) y := by
  have eq (s : Finset (Fin d)) :
      (∏ i ∈ s, fourier (m i) (v i • y)) = fourier (∑ i ∈ s, m i * v i) y := by
    induction s using Finset.induction with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, fourier_zero]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, fourier_add]
      congr 1
      rw [fourier_apply, fourier_apply, mul_smul]
  exact eq Finset.univ

private theorem tone_split (a k : ℤ) (hk : k ≤ a) (y : UnitAddCircle) :
    fourier a y = fourier k y * fourier 1 y ^ (a-k).toNat := by
  rw [← tone_nsmul, fourier_one, ← natCast_zsmul, ← fourier_apply,
    ← fourier_add, Int.toNat_of_nonneg (by omega), show k + (a-k) = a by omega]

private theorem slice {p : LP d} (hp : p ≠ 0) :
    ∃ (v : Fin d → ℤ) (b : ℕ), ∀ x : T d, ∃ q : ℂ[X],
      q.natDegree = b ∧ 1 ≤ ‖q.leadingCoeff‖ ∧
      ∀ y, ‖play (x + ray v y) p‖ = ‖q.eval (fourier 1 y)‖ := by
  let s := p.coeff.support
  have sn : s.Nonempty := by
    simpa only [Finset.nonempty_iff_ne_empty, s, ne_eq,
      Finsupp.support_eq_empty, AddMonoidAlgebra.coeff_eq_zero] using hp
  obtain ⟨v, hv⟩ := choose_slope s
  obtain ⟨l, _, hlo⟩ := s.exists_min_image (slope v) sn
  obtain ⟨r, hr, hhi⟩ := s.exists_max_image (slope v) sn
  let k := slope v l
  let i m := (slope v m - k).toNat
  let b := i r
  have ii (m) (h : m ∈ s) : (i m : ℤ) = slope v m - k :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hlo _ h))
  refine ⟨v, b, fun x => ?_⟩
  let a (m : Fin d → ℤ) := (p.coeff m : ℂ) * mFourier m x
  let q : ℂ[X] := ∑ m ∈ s, monomial (i m) (a m)
  have c : q.coeff b = a r := by
    unfold q
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem r hr]
    · rw [coeff_monomial, _root_.ite_eq_left rfl]
    · intro m hm ne
      rw [coeff_monomial, _root_.ite_eq_right]
      intro eq
      refine ne (hv hm hr ?_)
      change i m = i r at eq
      have := ii m hm
      have := ii r hr
      omega
  have hc : 1 ≤ ‖q.coeff b‖ := by
    rw [c]
    unfold a
    rw [norm_mul, chord_norm, mul_one, Complex.norm_intCast]
    have := abs_pos.mpr (Finsupp.mem_support_iff.mp hr)
    exact_mod_cast (show 1 ≤ |p.coeff r| by omega)
  have deg : q.natDegree = b := by
    apply le_antisymm _ (le_natDegree_of_ne_zero (norm_pos_iff.mp (zero_lt_one.trans_le hc)))
    rw [natDegree_le_iff_coeff_eq_zero]
    intro t ht
    unfold q
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    have h : i m ≤ b := Int.toNat_le_toNat (sub_le_sub_right (hhi _ hm) _)
    rw [coeff_monomial, _root_.ite_eq_right (h.trans_lt ht).ne]
  refine ⟨q, deg, by rwa [leadingCoeff, deg], fun y => ?_⟩
  have eq : play (x + ray v y) p = fourier k y * q.eval (fourier 1 y) := by
    unfold q
    rw [play_eq, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [chord_add, chord_ray, tone_split _ k (hlo _ hm), eval_monomial]
    unfold a i
    ring
  rw [eq, norm_mul, tone_norm, one_mul]

private theorem near_root {q : ℂ[X]} (hc : 1 ≤ ‖q.leadingCoeff‖) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : ‖q.eval z‖ < t ^ q.natDegree) :
    ∃ r ∈ q.roots, dist z r < t := by
  by_contra! h
  have hs := IsAlgClosed.splits q
  rw [hs.natDegree_eq_card_roots, hs.eval_eq_prod_roots, norm_mul] at hz
  refine hz.not_ge ?_
  rw [← one_mul (t ^ _)]
  apply mul_le_mul hc _ (pow_nonneg ht _) (norm_nonneg _)
  generalize q.roots = s at h ⊢
  induction s using Multiset.induction with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul,
      ← dist_eq_norm]
    exact mul_le_mul (h _ (by simp)) (ih fun x hx => h x (by simp [hx]))
      (pow_nonneg ht _) dist_nonneg

private theorem count {n : ℕ} {q : ℂ[X]} (hc : 1 ≤ ‖q.leadingCoeff‖)
    (s : Finset (Fin n))
    (h : ∀ k ∈ s, ‖q.eval (fourier 1 (tick k))‖ < ((2 : ℝ) * n)⁻¹ ^ q.natDegree) :
    s.card ≤ q.natDegree := by
  classical
  choose! r hr hdist using fun k hk => near_root hc (by positivity) (h k hk)
  rw [(IsAlgClosed.splits q).natDegree_eq_card_roots]
  refine le_trans ?_ (Multiset.toFinset_card_le _)
  refine Finset.card_le_card_of_injOn r
    (fun k hk => Multiset.mem_toFinset.mpr (hr k hk)) (fun i hi j hj he => ?_)
  by_contra hij
  refine (tick_gap hij).not_gt ?_
  have sum : 1 / (n : ℝ) = (2 * n : ℝ)⁻¹ + (2 * n : ℝ)⁻¹ := by ring
  rw [sum]
  exact (dist_triangle_right _ _ (r i)).trans_lt
    (add_lt_add (hdist i hi) (by rw [he]; exact hdist j hj))

def fail (p : LP d) (t : ℝ) (x : T d) : ℝ := if ‖play x p‖ < t then 1 else 0

theorem fail_nonneg (p : LP d) (t : ℝ) (x : T d) : 0 ≤ fail p t x := by
  unfold fail; split <;> norm_num

theorem integrable_fail (p : LP d) (t : ℝ) : Integrable (fail p t) μ := by
  unfold fail
  exact Integrable.piecewise (s := {x | ‖play x p‖ < t})
    (measurableSet_lt (continuous_play p).norm.measurable measurable_const)
    (μ := μ) (integrable_const (1 : ℝ)) (integrable_const 0)

/-- Weak power law at the origin by moving around a finite orbit. -/
theorem sublevel {p : LP d} (hp : p ≠ 0) :
    ∃ b : ℕ, ∀ (n : ℕ) (t : ℝ), t ≤ ((2 : ℝ) * n)⁻¹ ^ b →
      (n : ℝ) * (∫ x, fail p t x ∂μ) ≤ b := by
  obtain ⟨v, b, hv⟩ := slice hp
  refine ⟨b, fun n t ht => ?_⟩
  let roll (k : Fin n) (x : T d) := fail p t (x + ray v (tick k))
  have ir (k : Fin n) : Integrable (roll k) μ := (integrable_fail ..).comp_add_right _
  have eq (k : Fin n) : (∫ x, roll k x ∂μ) = ∫ x, fail p t x ∂μ :=
    integral_add_right_eq_self (fail p t) (ray v (tick k))
  calc
    _ = (∫ x, ∑ k, roll k x ∂μ) := by
      rw [integral_finsetSum _ (fun k _ => ir k)]
      simp [eq]
    _ ≤ ∫ _x : T d, (b : ℝ) ∂μ := by
      refine integral_mono (integrable_finsetSum _ (fun k _ => ir k))
        (integrable_const _) fun x => ?_
      obtain ⟨q, hb, hc, he⟩ := hv x
      change (∑ k, roll k x) ≤ _
      simp only [roll, fail, he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Nat.cast_le, ← hb]
      exact count hc _ (fun k hk => (Finset.mem_filter.mp hk).2.trans_le (by rwa [hb]))
    _ = _ := by simp

def floorVal (B : ℝ) (j : ℕ) := Real.exp (-(B * (j+1)))

def Rare (p : LP d) (B : ℝ) : Prop :=
  ∀ j : ℕ, ((2:ℝ)^j)^d * (∫ x, fail p (floorVal B j) x ∂μ) ≤ ((2:ℝ)⁻¹)^(j+1)

theorem rare {p : LP d} (hp : p ≠ 0) : ∃ B, 0 ≤ B ∧ Rare p B := by
  obtain ⟨b, hb⟩ := sublevel hp
  let K : ℕ := (b+1)*2^d*2
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K from Nat.succ_le_of_lt (by unfold K; positivity))
  let B := Real.log (2*K) * b
  have lognn : 0 ≤ Real.log (2*K) := Real.log_nonneg (by linarith)
  refine ⟨B, mul_nonneg lognn (by positivity), fun j => ?_⟩
  have level : floorVal B j ≤ ((2:ℝ) * ↑(K ^ (j+1)))⁻¹ ^ b := by
    unfold floorVal B
    rw [show -(Real.log (2*K) * b * (j+1)) =
        b * (-(↑(j+1 : ℕ) * Real.log (2*K))) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by linarith), Nat.cast_pow]
    have kp : (0:ℝ) < K := by linarith
    gcongr
    rw [mul_pow]
    gcongr
    exact le_self_pow₀ (by norm_num) (by omega)
  rw [inv_pow, ← one_div, le_div_iff₀' (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < b+1 by positivity)
  refine le_trans ?_ ((hb _ _ level).trans (by linarith))
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fail_nonneg _ _))
  unfold K
  push_cast
  rw [mul_pow, mul_pow, mul_right_comm ((b:ℝ)+1), ← pow_mul (2:ℝ) d, Nat.mul_comm d, pow_mul]
  gcongr
  · exact le_self_pow₀ (by simp) (by omega)
  · norm_num
  · omega

theorem integrable_logVol {p : LP d} (hp : p ≠ 0) :
    Integrable (logVol p) μ ∧ ∀ᵐ x ∂μ, play x p ≠ 0 := by
  obtain ⟨B, hB, h⟩ := rare hp
  let g j x := ENNReal.ofReal (fail p (floorVal B j) x)
  let countF x := ∑' j, g j x
  have gm j : AEMeasurable (g j) μ := (integrable_fail ..).aemeasurable.ennreal_ofReal
  have cm : AEMeasurable countF μ := .tsum gm
  have ci : (∫⁻ x, countF x ∂μ) ≠ ⊤ := by
    unfold countF
    rw [lintegral_tsum gm]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' j : ℕ, ((2:ℝ)⁻¹)^j))
      ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    refine ENNReal.tsum_le_tsum fun j => ?_
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_fail ..)
      (Eventually.of_forall (fail_nonneg _ _))]
    refine ENNReal.ofReal_le_ofReal ((le_mul_of_one_le_left
      (integral_nonneg (fail_nonneg _ _)) (one_le_pow₀ (one_le_pow₀ (by norm_num)))).trans
      ((h j).trans ?_))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have floor : ∀ᵐ x ∂μ, Real.exp (-(B*((countF x).toReal+1))) ≤ ‖play x p‖ := by
    filter_upwards [ae_lt_top' cm ci] with x hx
    by_contra! hlt
    let n := ⌊(countF x).toReal⌋₊
    have ones j (hj : j ∈ Finset.range (n+1)) : g j x = 1 := by
      have hj' : (j : ℝ) ≤ (countF x).toReal :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
          (Nat.floor_le ENNReal.toReal_nonneg)
      unfold g fail
      rw [_root_.ite_eq_left, ENNReal.ofReal_one]
      refine hlt.trans_le ?_
      unfold floorVal
      gcongr
    have hsum : ∑ j ∈ Finset.range (n+1), g j x ≤ countF x := ENNReal.sum_le_tsum _
    rw [Finset.sum_congr rfl ones, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hsum
    have := ENNReal.toReal_mono hx.ne hsum
    rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at this
    exact (Nat.lt_floor_add_one _).not_ge this
  have maj : Integrable (fun x => ‖play x p‖ + B*((countF x).toReal+1)) μ :=
    ((continuous_play p).norm.integrable_of_hasCompactSupport (.of_compactSpace _)).add
      (((integrable_toReal_of_lintegral_ne_top cm ci).add (integrable_const 1)).const_mul _)
  constructor
  · refine maj.mono' (continuous_play p).norm.measurable.log.aestronglyMeasurable ?_
    filter_upwards [floor] with x hx
    have lo := Real.log_le_log (Real.exp_pos _) hx
    rw [Real.log_exp] at lo
    rw [logVol, Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_add_of_nonneg_left (norm_nonneg _))).trans lo,
      (Real.log_le_self (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))⟩
  · filter_upwards [floor] with x hx
    exact norm_pos_iff.mp ((Real.exp_pos _).trans_le hx)

private theorem select {p : LP d} {B : ℝ} (h : Rare p B) (j : ℕ)
    {f : T d → ℝ} (hf : Integrable f μ) (pos : 0 ≤ f)
    {c : ℝ} (hfc : (∫ x, f x ∂μ) < c / 2) :
    ∃ x : T d, f x < c ∧ ∀ k : GridBox d (2^j), floorVal B j ≤ ‖play (x + grid k) p‖ := by
  let bad x := ∑ k : GridBox d (2^j), fail p (floorVal B j) (x + grid k)
  have ib : Integrable bad μ :=
    integrable_finsetSum _ (fun k _ => (integrable_fail ..).comp_add_right (grid k))
  have hb : (∫ x, bad x ∂μ) ≤ 1 / 2 := by
    unfold bad
    rw [integral_finsetSum _ (fun k _ => (integrable_fail ..).comp_add_right (grid k))]
    simp_rw [integral_add_right_eq_self, Finset.sum_const, Finset.card_univ, card_box,
      nsmul_eq_mul]
    push_cast
    refine (h j).trans ?_
    rw [one_div]
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
      (by omega : 1 ≤ j+1)
  have c0 : 0 ≤ c := by linarith only [hfc, integral_nonneg (μ := μ) pos]
  obtain ⟨x, hx⟩ : ∃ x, f x + c * bad x < c := by
    by_contra! nn
    have := integral_mono (integrable_const c)
      (show Integrable (fun x => f x + c * bad x) μ from hf.add (ib.const_mul c)) nn
    rw [integral_const, probReal_univ, one_smul, integral_add hf (ib.const_mul c),
      integral_const_mul] at this
    linarith only [this, hfc, mul_le_mul_of_nonneg_left hb c0]
  have nn : 0 ≤ bad x := Finset.sum_nonneg (fun _ _ => fail_nonneg ..)
  refine ⟨x, (le_add_of_nonneg_right (mul_nonneg c0 nn)).trans_lt hx, fun k => ?_⟩
  by_contra! lt
  have one : 1 ≤ bad x := by
    have eq : fail p (floorVal B j) (x + grid k) = 1 := _root_.ite_eq_left lt
    rw [← eq]
    exact Finset.single_le_sum (fun l _ => fail_nonneg p (floorVal B j) (x + grid l))
      (Finset.mem_univ k)
  exact hx.not_ge ((le_mul_of_one_le_right c0 one).trans (le_add_of_nonneg_left (pos x)))

open Topology

structure Sample (p : LP d) where
  x : ℕ → T d
  B : ℝ
  nonneg : 0 ≤ B
  floor (j) (k : GridBox d (2^j)) : floorVal B j ≤ ‖play (x j + grid k) p‖
  limit : Tendsto (fun j => avg (2^j) (logVol p) (x j)) atTop (𝓝 (rv p))

theorem sample {p : LP d} (hp : p ≠ 0) : Nonempty (Sample p) := by
  obtain ⟨B, hB, h⟩ := rare hp
  let f (j : ℕ) x := |avg (2^j) (logVol p) x - rv p|
  let c (j : ℕ) := 2 * (∫ x, f j x ∂μ) + ((2:ℝ)⁻¹)^j
  have il := (integrable_logVol hp).1
  have i j : Integrable (f j) μ := ((integrable_avg il).sub (integrable_const _)).abs
  have lt j : (∫ x, f j x ∂μ) < c j / 2 := by
    unfold c
    linarith only [show (0:ℝ) < (2⁻¹)^j by positivity]
  choose x hx hfloor using fun j => select h j (i j) (fun _ => abs_nonneg _) (lt j)
  have hc : Tendsto c atTop (𝓝 0) := by
    have t : Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 0) :=
      (tends_avg il).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
    simpa only [mul_zero, add_zero] using ((t.const_mul 2).add (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)))
  refine ⟨⟨x, B, hB, hfloor, Metric.tendsto_nhds.mpr fun ε he => ?_⟩⟩
  filter_upwards [hc.eventually (gt_mem_nhds he)] with j hj
  rw [Real.dist_eq]
  exact (hx j).trans hj

end Arch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible
