module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Integrals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Loc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Pairings and L² estimates on the cylinder

* Adjunction between `spot` and `putSpot`, and the period pairing as
  a sum of torus pairings. Sobolev dual estimate for period pairing.
* Periodization (`twistSum`) bound for `loc`, uniform in period
  and twist (given fixed annular support).
* Local L² estimates, including for jets from integer Sobolev bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open MeasureTheory Filter Set Micro
open scoped ContDiff Topology FastInstances FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

variable {n : ℕ} {a b : ℝ} {w : Wt (Λ n)}
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f : V n → E} {g : V n → F}

/-! ## Torus duality estimate -/

namespace Micro.TorBall

theorem integral_mul_le {f g : V n → ℝ} (hf : TorBall w f a) (hg : TorBall w⁻¹ g b) :
    ‖∫ x, f x * g x ∂tvol‖ ≤ a * b := by
  have hh := hf.analyze_real.pair_le' hg.analyze_real
  rw [pair_analyze (memLp_tvol (Complex.continuous_ofReal.comp' hf.continuous) 2)
    (memLp_tvol (Complex.continuous_ofReal.comp' hg.continuous) 2)] at hh
  simpa only [Complex.conj_ofReal, ← Complex.ofReal_mul,
    integral_complex_ofReal, Complex.norm_real] using hh

theorem integral_bilin_le [FiniteDimensional ℝ E]
    (hf : TorBall w f a) (hg : TorBall w⁻¹ g b) (B : E →L[ℝ] F →L[ℝ] ℝ) :
    ‖∫ x, B (f x) (g x) ∂tvol‖ ≤ frameCost E * ‖B‖ * (a * b) := by
  let e := Module.finBasis ℝ E
  let L i := (e.coord i).toContinuousLinearMap
  have he (x) : B (f x) (g x) = ∑ i, L i (f x) * B (e i) (g x) := by
    have h := congrArg (fun v => B v (g x)) (e.sum_repr (f x))
    simp only [map_sum, map_smul, sum_apply, smul_apply] at h
    exact h.symm
  simp_rw [he]
  rw [integral_finsetSum]
  swap
  · exact fun i _ => integrable_tvol
      (((L i).continuous.comp hf.continuous).mul ((B (e i)).continuous.comp hg.continuous))
  change _ ≤ (∑ i, ‖e i‖ * ‖L i‖) * ‖B‖ * (a * b)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine ((hf.clm (L i)).integral_mul_le
    ((hg.clm (B (e i))).mono
      (mul_le_mul_of_nonneg_right (B.le_opNorm _) hg.nonneg))).trans ?_
  exact le_of_eq (by ring)

end Micro.TorBall

namespace Cyl
open SmoothBranching.Extensions

/-! ## Adjunction -/

theorem integral_look (j : ℤ) {η : V n → ℝ} (hη : Short η) (f : V n → E)
    {P : V n → E → F} (hp : TPer P) (hz : ∀ x, P x 0 = 0) :
    ∫ x, P x (look j η f x) ∂tvol = ∫ x, P x (η x • f (dy j x)) := by
  have hs : Short (fun x => η x • f (dy j x)) :=
    fun _ hx => hη (fun h => hx (by simp only [h, zero_smul]))
  rw [look_def, ← hs.periodSum_eq]
  exact integral_comp_periodSum (a := 0)
    (fun _ hx => by simpa using (hs hx).trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)) hp hz

theorem spot_adjoint (j : ℤ) (B : E →L[ℝ] F →L[ℝ] G)
    (f : V n → E) (hg : TPer g) :
    ∫ y, B (spot j f y) (g y) ∂tvol = cInt (fun x => B (f x) (putSpot j g x)) := by
  rw [cInt_pair_putSpot]
  exact integral_look _ mask_spotIn.short _ (P := fun y v => B v (g y))
    (fun y k => funext fun v => congrArg (B v) (hg y k)) (fun _ => by rw [map_zero]; rfl)

theorem cInt_spotSq_pair (j : ℤ) (B : E →L[ℝ] F →L[ℝ] G)
    (f : V n → E) (g : V n → F) :
    cInt (spotSq (n := n) j • (fun x => B (f x) (g x))) =
      ∫ y, B (spot j f y) (spot j g y) ∂tvol := by
  rw [pair_spotSq, spot_adjoint _ _ _ (tPer_spot _ _)]

theorem pInt_pair (p : ℕ) (B : E →L[ℝ] F →L[ℝ] G)
    (f : V n → E) (g : V n → F) :
    pInt p (fun x => B (f x) (g x)) =
      ∑ j ∈ Finset.Ico (0 : ℤ) p, ∫ y, B (spot j f y) (spot j g y) ∂tvol := by
  simp only [pInt_def, cInt_spotSq_pair]

theorem pInt_loc_bound [FiniteDimensional ℝ E] (p : ℕ) (B : E →L[ℝ] F →L[ℝ] ℝ)
    (hf : LocBall w f a) (hg : LocBall w⁻¹ g b) :
    ‖pInt p (fun x => B (f x) (g x))‖ ≤ p * (frameCost E * ‖B‖ * (a * b)) := by
  rw [pInt_pair]
  simpa using norm_sum_le_of_le (s := Finset.Ico (0 : ℤ) p)
    (fun j _ => (hf.bound j).integral_bilin_le (hg.bound j) B)

/-! ## Twist bound -/

variable {K : Set (V n)}

theorem locBall_twShift (p : ℕ) (z : Circle) (m : ℤ) {u : Fin 2 → V n → E}
    (hu : ∀ i, LocBall w (u i) a) (i : Fin 2) :
    LocBall w (twShift p z m u i) (2 * a) := by
  rw [twShift_def]
  have h := cscale_ball (loc_valid _) hu (z ^ m : Circle) i
  rw [Circle.norm_coe, mul_one] at h
  exact h.recenter _

theorem twistSum_loc_bound (hK : IsCompact K) (hK₀ : 0 ∉ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ}, 0 < p → ∀ (z : Circle) {w} {u : Fin 2 → V n → E} {r},
      (∀ i, Function.support (u i) ⊆ K) → (∀ i, LocBall w (u i) r) →
        ∀ i, LocBall w (twistSum p z u i) (C * r) := by
  obtain ⟨N, h⟩ := look_twistSum (E := E) hK hK₀ mask_spotIn.annular
  refine ⟨(N + 1) * 2, by positivity, fun {p} hp z {_ _ _} hs hu i =>
    ⟨twistSum_at_zero _ _ (fun j => (hu j).at_zero) _, fun j => ?_⟩⟩
  obtain ⟨t, ht, he⟩ := h p hp j
  rw [spot, he z _ hs, mul_assoc]
  refine (TorBall.sum (fun m _ => (locBall_twShift p z m hu i).bound j)).mono ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr ht).trans (le_add_of_nonneg_right zero_le_one))
    (mul_nonneg zero_le_two (hu i).nonneg)

/-! ## Band estimates -/

private theorem shift_le_iff {i j : ℤ} : shift i ≤ shift j ↔ i ≤ j := by
  rw [shift, shift, mul_le_mul_iff_of_pos_right (Real.log_pos one_lt_two), Int.cast_le]

theorem spot_index {i j k : ℤ} {x : V n} (hx : x ∈ band (shift i) (shift j))
    (hk : spotMask (dy (-k) x) ≠ 0) :
    k ∈ Finset.Icc (i + 3) (j + 6) := by
  simpa only [Finset.mem_Icc, ← shift_le_iff, shift_add, shift_neg, sub_neg_eq_add, mem_Icc]
    using tile_shift_bound hx (support_spotMask hk)

theorem spot_support_band {i j : ℤ} (hs : Function.support f ⊆ band (shift i) (shift j)) :
    Function.support (fun k => spot k f) ⊆ ↑(Finset.Icc (i + 3) (j + 6)) := by
  intro k hk
  by_contra hn
  apply hk
  change spot k f = 0
  funext y
  rw [spot, look_apply, Pi.zero_apply]
  by_cases hf : f (dy k (wrap y)) = 0
  · rw [hf, smul_zero]
  by_cases h : spotIn (wrap y) = 0
  · rw [h, zero_smul]
  exact (hn (spot_index (hs hf) (by rw [dy_neg_dy]; exact spotIn_ne.mp h))).elim

theorem cInt_band {i j : ℤ} (hf : IsCd 0 f)
    (hs : Function.support f ⊆ band (shift i) (shift j)) :
    cInt f = ∑ k ∈ Finset.Icc (i + 3) (j + 6), cInt (spotSq (n := n) k • f) :=
  cInt_sum_spot hf (spot_support_band hs)

private theorem sum_band_bound {i j : ℤ} {u : ℤ → ℝ} {C : ℝ} (h : ∀ k, u k ≤ C) :
    ∑ k ∈ Finset.Icc (i + 3) (j + 6), u k ≤ (j - i + 4).toNat * C := by
  refine (Finset.sum_le_sum (fun k _ => h k)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
  have : j + 6 + 1 - (i + 3) = j - i + 4 := by omega
  rw [this]

theorem cInt_loc_band_bound [FiniteDimensional ℝ E] {i j : ℤ}
    (B : E →L[ℝ] F →L[ℝ] ℝ) (hf : LocBall w f a) (hg : LocBall w⁻¹ g b)
    (hs : Function.support (fun x => B (f x) (g x)) ⊆ band (shift i) (shift j)) :
    ‖cInt (fun x => B (f x) (g x))‖ ≤
      (j - i + 4).toNat * (frameCost E * ‖B‖ * (a * b)) := by
  rw [cInt_band (hf.isCd.bilinear B hg.isCd) hs]
  refine (norm_sum_le _ _).trans (sum_band_bound fun k => ?_)
  rw [cInt_spotSq_pair]
  exact (hf.bound k).integral_bilin_le (hg.bound k) B

theorem integral_spot_l2 (k : ℤ) (f : V n → E) :
    (∫ x, ‖spot k f x‖ ^ 2 ∂tvol) = ∫ x, spotIn x ^ 2 * ‖f (dy k x)‖ ^ 2 := by
  exact (integral_look k mask_spotIn.short f (P := fun _ v => ‖v‖ ^ 2)
    (fun _ _ => rfl) (by simp)).trans (integral_congr_ae (.of_forall (by
      intro x
      change ‖spotIn x • f (dy k x)‖ ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs])))

theorem cInt_spotSq_l2 (k : ℤ) (f : V n → E) :
    cInt (spotSq (n := n) k • (fun x => ‖f x‖ ^ 2)) = ∫ x, ‖spot k f x‖ ^ 2 ∂tvol := by
  rw [integral_spot_l2, ← cInt_recenter k]
  simp only [cInt, recenter_apply, Pi.mul_apply, smul_eq_mul, spotSq, dy_neg_dy,
    spotIn, mul_pow, Real.sq_sqrt (cylDens_nonneg _)]
  exact integral_congr_ae (.of_forall (fun _ => by ring))

theorem loc_of_cInt_l2 (hf : IsCd 0 f) (ha : 0 ≤ a)
    (h : ∀ k, cInt (spotSq (n := n) k • (fun x => ‖f x‖ ^ 2)) ≤ a ^ 2) :
    LocBall 1 f a := by
  refine ⟨hf.at_zero, fun k => torBall_of_integral (tPer_spot k f)
    (hf.contDiff_spot zero_le k).continuous ha ?_⟩
  rw [← cInt_spotSq_l2]
  exact h _

theorem LocBall.cInt_l2 [FiniteDimensional ℝ E] (hf : LocBall 1 f a) (k : ℤ) :
    cInt (spotSq (n := n) k • (fun x => ‖f x‖ ^ 2)) ≤ (frameCost E * a) ^ 2 := by
  rw [cInt_spotSq_l2]
  exact (hf.bound k).l2

theorem IsCd.norm_sq (hf : IsCd 0 f) : IsCd 0 (fun x => ‖f x‖ ^ 2) :=
  ⟨by simp [hf.at_zero], fun hx =>
    (show ContDiff ℝ 0 (fun v : E => ‖v‖ ^ 2) from
      contDiff_zero.mpr (continuous_norm.pow 2)).contDiffAt.comp _ (hf.contDiffAt hx)⟩

/-- L² estimate over a band of dyadic scales, allowing cutoff in the integrand. -/
theorem cInt_l2_band [FiniteDimensional ℝ E] {i j : ℤ}
    (hf : LocBall 1 f a) {u : V n → ℝ} (hu : IsCd 0 u)
    (hs : Function.support u ⊆ band (shift i) (shift j))
    (h : ∀ x, u x ≤ ‖f x‖ ^ 2) :
    cInt u ≤ (j - i + 4).toNat * (frameCost E * a) ^ 2 := by
  rw [cInt_band hu hs]
  exact sum_band_bound fun k => le_trans
    (cInt_mono ((ccpt_spotSq k).smul hu) ((ccpt_spotSq k).smul hf.isCd.norm_sq)
      (fun x => mul_le_mul_of_nonneg_left (h x) (sq_nonneg _))) (hf.cInt_l2 k)

/-! ## Local L² estimates on jets -/

variable {k : ℕ}

theorem IsCd.continuousOn_cnorm (hf : IsCd k f) (h₀ : 0 ∉ K) :
    ContinuousOn (cnorm k f) K := fun x hx =>
  have hx₀ : x ≠ 0 := by rintro rfl; exact h₀ hx
  (continuousAt_cnorm hx₀ (hf.contDiffAt hx₀)).continuousWithinAt

theorem exists_dy_small (hK : IsCompact K) (h₀ : 0 ∉ K) :
    ∃ j, dy j '' K ⊆ {x | x ≠ 0 ∧ rad x < 1 / 4} := by
  obtain ⟨C, hC⟩ := (hK.image continuous_rad).bddAbove
  have hp : 0 < max C 1 := by positivity
  obtain ⟨j, hj, -⟩ := exists_mem_Ioc_zpow
    (show 0 < 1 / 4 / max C 1 by positivity) one_lt_two
  refine ⟨j, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(dy_eq_zero j).not.mpr (by rintro rfl; exact h₀ hx), ?_⟩
  rw [rad_dy]
  refine lt_of_le_of_lt ?_ ((lt_div_iff₀ hp).mp hj)
  exact mul_le_mul_of_nonneg_left
    ((hC (mem_image_of_mem _ hx)).trans (le_max_left ..)) (by positivity)

theorem integral_cnorm_dy (j : ℤ) (k : ℕ) (f : V n → E) (K : Set (V n)) :
    (∫ x in K, cnorm k f x ^ 2) =
      (((2 : ℝ) ^ j) ^ n)⁻¹ * ∫ x in dy j '' K, cnorm k (recenter (-j) f) x ^ 2 := by
  have hn : Module.finrank ℝ (V n) = n := by simp [V]
  calc
    _ = ∫ x in K, cnorm k (recenter (-j) f) (dy j x) ^ 2 := by
      simp only [cnorm_recenter, dy_neg_dy]
    _ = _ := by
      simpa only [hn] using! Measure.setIntegral_comp_smul_of_pos volume
        (fun x => cnorm k (recenter (-j) f) x ^ 2) K (R := 2 ^ j) (by positivity)

private theorem integral_cnorm_le (hK : IsCompact K)
    (hs : K ⊆ {x | x ≠ 0 ∧ rad x < 1 / 4})
    {η : V n → ℝ} (hm : Mask η) (he : ∀ᶠ x in 𝓝ˢ K, η x = 1)
    (j : ℤ) (hf : IsCd k f) :
    ∫ x in K, cnorm k (recenter j f) x ^ 2 ≤
      ∫ x, jnorm k (look j η f) x ^ 2 ∂tvol := by
  have hn {x} (hx : x ∈ K) : ‖x‖ < 1 / 2 :=
    lt_trans ((norm_le_rad x).trans_lt (hs hx).2) (by norm_num)
  have hc := hf.recenter j
  have hl := (contDiff_look hm (WithTop.coe_le_coe.mpr le_top) j hf).continuous_jnorm.pow 2
  calc
    _ ≤ ∫ x in K, jnorm k (look j η f) x ^ 2 := by
      refine setIntegral_mono_on
        (((hc.continuousOn_cnorm (fun h => (hs h).1 rfl)).pow 2).integrableOn_compact hK)
        (hl.continuousOn.integrableOn_compact hK) hK.measurableSet (fun x hx => ?_)
      refine pow_le_pow_left₀ (cnorm_nonneg ..)
        ((cnorm_le_jnorm (hc.contDiffAt (hs hx).1)).trans ?_) 2
      rw [max_eq_left ((hs hx).2.le.trans (by norm_num)), one_pow, one_mul]
      apply le_of_eq
      apply jnorm_congr
      filter_upwards [he.filter_mono (nhds_le_nhdsSet hx),
        continuous_norm.continuousAt.eventually (gt_mem_nhds (hn hx))] with y hy hn'
      rw [look_eq _ _ _ hn', hy, one_smul, recenter_apply]
    _ ≤ ∫ x in Metric.closedBall 0 (1 / 2), jnorm k (look j η f) x ^ 2 :=
      setIntegral_mono_set (hl.continuousOn.integrableOn_compact (isCompact_closedBall ..))
        (.of_forall fun _ => sq_nonneg _)
        (.of_forall fun x hx => Metric.mem_closedBall.mpr (by simpa using (hn hx).le))
    _ = _ := ((tper_jnorm (tPer_look _ _ _) k).map (· ^ 2)).integral_closedBall _

theorem cnorm_loc_bound [DilationAPI] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hK : IsCompact K) (h₀ : 0 ∉ K) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {f : V n → E}, IsCd k f → LocBall (sob k) f r →
      ∫ x in K, cnorm k f x ^ 2 ≤ (C * r) ^ 2 := by
  obtain ⟨j, hs⟩ := exists_dy_small hK h₀
  have hc := hK.image (show Continuous (dy j) from continuous_id.const_smul ((2 : ℝ) ^ j))
  obtain ⟨η, hm, he, -⟩ := exists_mask hc
    (fun x hx => ⟨(hs hx).1, (norm_le_rad x).trans_lt (hs hx).2⟩)
  obtain ⟨A, hA, ha⟩ := look_loc_bound (E := E) hm k
  obtain ⟨B, hB, hb⟩ := torBall_jnorm_l2 n k E
  have hp : 0 ≤ (((2 : ℝ) ^ j) ^ n)⁻¹ := by positivity
  refine ⟨√((((2 : ℝ) ^ j) ^ n)⁻¹) * (B * A) + 1, by positivity, fun {r f} hf hl => ?_⟩
  rw [integral_cnorm_dy j]
  refine (mul_le_mul_of_nonneg_left ((integral_cnorm_le hc hs hm he (-j) hf).trans
    (hb (ha hl _) (contDiff_look hm (WithTop.coe_le_coe.mpr le_top) _ hf))) hp).trans ?_
  nth_rw 1 [← Real.sq_sqrt hp]
  rw [← mul_pow, ← mul_assoc B, ← mul_assoc]
  have := hl.nonneg
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) this) _

/-- Conversely for weight one, it suffices to check unweighted L² on a particular band
after recentering. -/
theorem loc_of_l2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ {r} {f : V n → E}, 0 ≤ r → IsCd 0 f →
      (∀ j, ∫ x in spotBand, ‖f (dy j x)‖ ^ 2 ≤ r ^ 2) → LocBall 1 f (C * r) := by
  have hc := isCompact_spotBand (n := n)
  have hd := (mask_spotIn (n := n)).smooth.continuous
  obtain ⟨M, hm⟩ := (hc.image hd.abs).bddAbove
  let C := max M 1
  have hp : 0 < C := lt_max_of_lt_right zero_lt_one
  refine ⟨C, hp, fun {r f} hr hf hb => loc_of_cInt_l2 hf (mul_nonneg hp.le hr) (fun j => ?_)⟩
  have hh : ContinuousOn (fun x => ‖f (dy j x)‖ ^ 2) spotBand := fun x hx =>
    ((hf.recenter j).norm_sq.contDiffAt hx.1).continuousAt.continuousWithinAt
  rw [cInt_spotSq_l2, integral_spot_l2, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := spotBand)]
  swap
  · intro x hx
    rw [show spotIn x = 0 from of_not_not fun h => hx (support_spotIn h)]
    simp
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb j) (sq_nonneg C))
  rw [← integral_const_mul]
  refine setIntegral_mono_on (((hd.pow 2).continuousOn.mul hh).integrableOn_compact hc)
    ((continuousOn_const.mul hh).integrableOn_compact hc) hc.measurableSet ?_
  exact fun x hx => mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (((hm (mem_image_of_mem _ hx)).trans (le_max_left ..)).trans (le_abs_self C)))
    (sq_nonneg _)

end Cyl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
