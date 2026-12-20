module

public import OAI.Analysis.Nonarchimedean.BoundedSeries.Perturbation
import OAI.RingTheory.Frobenius.AlmostOrthogonal
import OAI.RingTheory.Frobenius.Perturbation
import OAI.RingTheory.Frobenius.PowerSeries

/-!
# Maximal contractive radius of a formal motion

Let `σ` be a power series motion of a complete ultrametric field, based at the identity
and polynomial on a finite p-basis. Contractivity holds on a closed set of radii.
If it fails at `r > 0`, `ContractiveRadius.exists_greatest` gives a largest
contractive radius below `r`.
When the value group contains all positive real numbers, rescaling to this radius
gives a motion on the unit disc. Either some image fails to be a Tate series or
the operator distance from the constant motion is at least one.

The key step is to extend a strictly contractive perturbation with Tate images to
a larger disc. We approximate the images of a nearly orthogonal p-basis by
polynomials, enlarge the radius, and correct the images of the original p-basis.
The resulting contradiction yields `ContractiveRadius.exists_boundary_rescaling` and
`ContractiveRadius.exists_maximal_shift`.
-/

public section

namespace OAI.Analysis.Nonarchimedean

open OAI.RingTheory OAI.RingTheory.Frobenius Filter Topology

/-- For nonnegative `r`, the formal motion `σ` does not increase norms when each
coefficient of degree `n` is weighted by `r ^ n`. -/
@[expose] def ContractiveRadius {F : Type*} [NormedField F]
    (r : ℝ) (σ : F →+* PowerSeries F) : Prop :=
  ∀ x n, ‖PowerSeries.coeff n (σ x)‖ * r ^ n ≤ ‖x‖

namespace ContractiveRadius

section Radius

open _root_.PowerSeries OAI.RingTheory.PowerSeries

variable {F : Type*} [NormedField F]

section Weights

variable {r s : ℝ} {σ : F →+* PowerSeries F}

theorem mono (h : ContractiveRadius s σ) (hr₀ : 0 ≤ r) (hr : r ≤ s) : ContractiveRadius r σ :=
  fun x n => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀ hr n) (norm_nonneg _)).trans (h x n)

theorem isClosed (σ : F →+* PowerSeries F) :
    IsClosed {r | ContractiveRadius r σ} := by
  simp only [ContractiveRadius, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun n =>
    isClosed_le (by fun_prop) continuous_const

/-- A strict bound on all weighted coefficients persists near `r` if the
weighted coefficients are eventually bounded at a larger radius `s`. -/
theorem eventually_norm_coeff_mul_pow_lt (hr₀ : 0 ≤ r) (hrs : r < s)
    (f : PowerSeries F) {d b : ℝ} (hd : 0 < d)
    (hr : ∀ n, ‖coeff n f‖ * r ^ n < d)
    (hs : ∀ᶠ n in atTop, ‖coeff n f‖ * s ^ n ≤ b) :
    ∀ᶠ t in 𝓝 r, 0 ≤ t → ∀ n, ‖coeff n f‖ * t ^ n < d := by
  obtain ⟨c, hc, hcs⟩ := exists_between hrs
  have hc₀ := hr₀.trans_lt hc
  have hs₀ := hr₀.trans_lt hrs
  have htail : ∀ᶠ n in atTop, ‖coeff n f‖ * c ^ n < d := by
    have hdec := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hc₀.le hs₀.le) ((div_lt_one hs₀).mpr hcs)).const_mul b
    filter_upwards [hs, hdec.eventually_lt_const (by simpa using hd)] with n hn he
    have h := (mul_le_mul_of_nonneg_right hn (pow_nonneg (div_nonneg hc₀.le hs₀.le) n)).trans_lt he
    rwa [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hs₀.ne'] at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  have hhead : ∀ᶠ t in 𝓝 r, ∀ n : Fin N, ‖coeff n f‖ * t ^ (n : ℕ) < d :=
    eventually_all.mpr fun n =>
      (continuous_const.mul (continuous_id'.pow _)).continuousAt.eventually_lt_const (hr n)
  filter_upwards [hhead, gt_mem_nhds hc] with t ht htc
  intro ht₀ n
  rcases lt_or_ge n N with hn' | hn'
  · exact ht ⟨n, hn'⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ htc.le n)
      (norm_nonneg _)).trans_lt (hN n hn')

end Weights

private theorem of_constant (r : ℝ) : ContractiveRadius r (C : F →+* PowerSeries F) := by
  intro z n
  cases n <;> simp [coeff_C]

variable {ι : Type*} [Finite ι] [IsUltrametricDist F] [CompleteSpace F]
variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : ι → F} {r : ℝ}
variable {σ τ : F →+* PowerSeries F}

omit [CompleteSpace F] in
/-- Contractivity beyond `r` persists under a small change of the p-basis images
to polynomials, with the constant term fixed. -/
private theorem extend_of_coeff_lt (hr₀ : 0 ≤ r)
    (hc : ∀ z, constantCoeff (σ z) = constantCoeff (τ z))
    (hτ : ∃ R, r < R ∧ ContractiveRadius R τ)
    (hx : IsPBasis p x) {a : ℝ} (ha : PMonomialBound p x a)
    (hxσ : ∀ i, PowerSeries.IsPolynomial (σ (x i)))
    (hr : ∀ i n, ‖coeff n (σ (x i) - τ (x i))‖ * r ^ n < (a ^ 2)⁻¹ * ‖x i‖) :
    ∃ R, r < R ∧ ContractiveRadius R σ := by
  obtain ⟨R, hR, hb⟩ := hτ
  have hd : 0 < (a ^ 2)⁻¹ := inv_pos.mpr (pow_pos ha.pos _)
  have : ∀ᶠ t in 𝓝 r, ∀ i, 0 ≤ t → ∀ n,
      ‖coeff n (σ (x i) - τ (x i))‖ * t ^ n < (a ^ 2)⁻¹ * ‖x i‖ := by
    refine eventually_all.mpr fun i => eventually_norm_coeff_mul_pow_lt hr₀ hR _
      (mul_pos hd (norm_pos_iff.mpr (hx.ne_zero i))) (hr i) (b := ‖x i‖) ?_
    filter_upwards [isPolynomial_iff_eventually.mp (hxσ i)] with n hn
    rw [map_sub, hn, zero_sub, norm_neg]
    exact hb (x i) n
  obtain ⟨t, ht, he, htR⟩ := (this.and (gt_mem_nhds hR)).exists_gt
  have ht₀ := hr₀.trans ht.le
  have hb' := hb.mono ht₀ htR.le
  have ha₁ := mul_inv_cancel₀ (pow_ne_zero 2 ha.pos.ne')
  have ha₂ : a * (a ^ 2)⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ ha.one_le (by decide)) hd.le).trans_eq ha₁
  refine ⟨t, ht, fun z n => ?_⟩
  have hh := hx.norm_coeff_sub_le ha ht₀ hd.le ha₁.le hb' (fun y => by
    simp only [map_sub, hc, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg ha.pos.le hd.le) (norm_nonneg _))
    (fun i j => (he i ht₀ j).le) z n
  rw [← sub_add_cancel (σ z) (τ z), map_add]
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
    (pow_nonneg ht₀ n)).trans ?_
  rw [max_mul_of_nonneg _ _ (pow_nonneg ht₀ n)]
  exact max_le (hh.trans (mul_le_of_le_one_left (norm_nonneg _) ha₂)) (hb' z n)

/-- A motion based at the identity and polynomial on a finite p-basis is
contractive at some positive radius. -/
theorem exists_pos (hc : ∀ z, constantCoeff (σ z) = z)
    (hx : IsPBasis p x) (hxσ : ∀ i, PowerSeries.IsPolynomial (σ (x i))) :
    ∃ R, 0 < R ∧ ContractiveRadius R σ := by
  obtain ⟨a, ha⟩ := hx.independent.exists_pMonomialBound
  refine extend_of_coeff_lt le_rfl (τ := C) (fun z => by simp [hc])
    ⟨_, zero_lt_one, of_constant _⟩ hx ha hxσ ?_
  intro i n
  have : 0 < (a ^ 2)⁻¹ * ‖x i‖ :=
    mul_pos (inv_pos.mpr (pow_pos ha.pos _)) (norm_pos_iff.mpr (hx.ne_zero i))
  cases n <;> simpa [hc] using this

/-- If contractivity fails at a positive radius `r`, there is a largest
contractive radius, positive and strictly smaller than `r`. -/
theorem exists_greatest (hc : ∀ z, constantCoeff (σ z) = z) (hx : IsPBasis p x)
    (hxσ : ∀ i, PowerSeries.IsPolynomial (σ (x i)))
    (hr : 0 < r) (h : ¬ ContractiveRadius r σ) :
    ∃ s, 0 < s ∧ s < r ∧ IsGreatest {t | ContractiveRadius t σ} s := by
  have hlt {s} (hs : ContractiveRadius s σ) : s < r :=
    lt_of_not_ge fun he => h (hs.mono hr.le he)
  obtain ⟨t, ht, htb⟩ := exists_pos hc hx hxσ
  obtain ⟨s, hs, hsm⟩ : ∃ s, IsGreatest {s | ContractiveRadius s σ} s :=
    ⟨_, (isClosed σ).isGreatest_csSup ⟨t, htb⟩ ⟨r, fun _ hx => (hlt hx).le⟩⟩
  exact ⟨s, ht.trans_le (hsm htb), hlt hs, hs, hsm⟩

section UnitRadius

local notation "form" f:max => BoundedSeries.toPowerSeries.comp (ContractiveHom.toRingHom f)

variable {f g : F →+*₁ BoundedSeries F}

omit [CompleteSpace F] in
private theorem extend_of_dist_lt
    (hc : ∀ z, BoundedSeries.constantCoeff (f z) = BoundedSeries.constantCoeff (g z))
    (hg : ∃ R, 1 < R ∧ ContractiveRadius R (form g))
    (hx : IsPBasis p x) {a : ℝ} (ha : PMonomialBound p x a)
    (hf : ∀ i, (f (x i)).IsPolynomial)
    (hd : dist f g < (a ^ 2)⁻¹) :
    ∃ R, 1 < R ∧ ContractiveRadius R (form f) := by
  refine extend_of_coeff_lt zero_le_one (τ := form g) hc hg hx ha
    (fun i => BoundedSeries.isPolynomial_toPowerSeries.mpr (hf i)) fun i n => ?_
  rw [one_pow, mul_one]
  exact (BoundedSeries.norm_coeff_le (f (x i) - g (x i)) n).trans_lt
    ((f.norm_sub_le g (x i)).trans_lt
      (mul_lt_mul_of_pos_right hd (norm_pos_iff.mpr (hx.ne_zero i))))

/-- A Tate motion at distance strictly below one from the constant motion extends
contractively beyond the unit disc if its p-basis images are polynomial. -/
private theorem extend_of_isTate
    (hc : ∀ z, BoundedSeries.constantCoeff (f z) = z)
    (hx : IsPBasis p x)
    (hf : ∀ i, (f (x i)).IsPolynomial)
    (hd : dist f BoundedSeries.C < 1)
    (ht : ∀ z, (f z).IsTate) :
    ∃ R, 1 < R ∧ ContractiveRadius R (form f) := by
  obtain ⟨a, ha⟩ := hx.independent.exists_pMonomialBound
  obtain ⟨b, hb, hb'⟩ : ∃ b, 1 < b ∧ dist f BoundedSeries.C < (b ^ 2)⁻¹ := by
    have : ContinuousAt (fun b : ℝ => (b ^ 2)⁻¹) 1 :=
      (continuousAt_id.pow 2).inv₀ (by simp)
    exact (this.eventually_const_lt (by simpa using hd)).exists_gt
  obtain ⟨y, hy, hyb⟩ := exists_isPBasis_pMonomialBound hx.pRank_eq hb
  have : ∀ᶠ d in 𝓝 (0 : ℝ), b ^ 2 * d < 1 ∧ b * d < min (a ^ 2)⁻¹ (b ^ 2)⁻¹ := by
    have ha₀ := ha.pos
    have hb₀ := hyb.pos
    exact ((continuous_const.mul continuous_id').continuousAt.eventually_lt_const
      (by simp)).and ((continuous_const.mul continuous_id').continuousAt.eventually_lt_const
      (by simp only [Pi.mul_apply, mul_zero]; positivity))
  obtain ⟨d, hd₀, hd₁, hd₂⟩ := this.exists_gt
  obtain ⟨g, α, hgc, -, -, hα, hg, hgf, -⟩ :=
    BoundedSeries.exists_polynomial_tate_lift (RingHom.id F) (RingHom.id F) ht hc hy hyb hd₀ hd₁
      (fun i n => ⟨BoundedSeries.coeff n (f (y i)), by
        simp only [RingHom.id_apply, sub_self, norm_zero]; positivity⟩)
  simp only [RingHom.id_apply] at hgc
  obtain ⟨hgfa, hgfb⟩ := lt_min_iff.mp (hgf.trans_lt hd₂)
  refine extend_of_dist_lt (fun z => by rw [hc, hgc]) ?_ hx ha hf hgfa
  refine extend_of_dist_lt (g := BoundedSeries.C) (fun z => by simp [hgc]) ?_ hy hyb ?_ ?_
  · obtain ⟨R, hR⟩ := exists_gt (1 : ℝ)
    exact ⟨R, hR, fun z n => by simpa using of_constant (F := F) R z n⟩
  · intro i
    rw [← BoundedSeries.isPolynomial_toPowerSeries, ← hα]
    exact (hg i).map _
  · rw [dist_comm] at hgfb
    exact (IsUltrametricDist.dist_triangle_max g f _).trans_lt (max_lt hgfb hb')

end UnitRadius

/-- Rescale `σ` to the unit disc by a scalar whose norm is the largest
contractive radius. We may impose a condition `P` on the scalar if every positive
norm is attained by an element satisfying `P`. At the boundary, some image lies
outside the Tate algebra or the distance from the constant motion is at least one. -/
theorem exists_boundary_rescaling (hc : ∀ z, constantCoeff (σ z) = z) (hx : IsPBasis p x)
    (hxσ : ∀ i, PowerSeries.IsPolynomial (σ (x i)))
    (P : F → Prop) (hP : ∀ s : ℝ, 0 < s → ∃ c, P c ∧ ‖c‖ = s)
    (hr : 0 < r) (h : ¬ ContractiveRadius r σ) :
    ∃ (c : F) (g : F →+*₁ BoundedSeries F), P c ∧ c ≠ 0 ∧ ‖c‖ < r ∧
      IsGreatest {t | ContractiveRadius t σ} ‖c‖ ∧
      (∀ z, BoundedSeries.constantCoeff (g z) = z) ∧
      (∀ z, BoundedSeries.toPowerSeries (g z) = rescale c (σ z)) ∧
      (∀ i, (g (x i)).IsPolynomial) ∧
      (dist g BoundedSeries.C < 1 → (∀ z, (g z).IsTate) → False) := by
  obtain ⟨s, hs₀, hsr, hs, hsm⟩ := exists_greatest hc hx hxσ hr h
  obtain ⟨c, hcP, rfl⟩ := hP s hs₀
  change ContractiveRadius ‖c‖ σ at hs
  let g := BoundedSeries.mkHom ((rescale c).comp σ) (by
    intro z n
    rw [RingHom.comp_apply, coeff_rescale, norm_mul, norm_pow, mul_comm]
    exact hs z n)
  have hge (z : F) : BoundedSeries.toPowerSeries (g z) = rescale c (σ z) := rfl
  have hgc (z : F) : BoundedSeries.constantCoeff (g z) = z := by
    change constantCoeff (BoundedSeries.toPowerSeries (g z)) = z
    rw [← coeff_zero_eq_constantCoeff, hge, coeff_rescale]
    simp [hc]
  have hgpoly (i) : (g (x i)).IsPolynomial := by
    rw [BoundedSeries.isPolynomial_iff_eventually]
    filter_upwards [isPolynomial_iff_eventually.mp (hxσ i)] with n hn
    rw [← BoundedSeries.coeff_toPowerSeries, hge, coeff_rescale, hn, mul_zero]
  refine ⟨c, g, hcP, norm_pos_iff.mp hs₀, hsr, ⟨hs, hsm⟩, hgc, hge, hgpoly, ?_⟩
  intro hd hT
  obtain ⟨R, hR, hb⟩ := extend_of_isTate hgc hx hgpoly hd hT
  have hb' : ContractiveRadius (‖c‖ * R) σ := by
    intro z n
    specialize hb z n
    change ‖coeff n (rescale c (σ z))‖ * R ^ n ≤ ‖z‖ at hb
    rw [coeff_rescale, norm_mul, norm_pow, mul_comm _ ‖_‖, mul_assoc] at hb
    simpa only [mul_pow] using hb
  exact (hsm hb').not_gt (lt_mul_of_one_lt_right hs₀ hR)

end Radius

section Shift

open BoundedSeries

variable {ι F : Type*} [Finite ι] [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : ι → F}

/-- Scale a nonzero direction `y` on the p-basis to obtain a contractive line
shift. Either its operator distance from the constant motion is at least one
or some image lies outside the Tate algebra. -/
theorem exists_maximal_shift
    (hx : IsPBasis p x) (y : ι → F) (hy : ∃ i, y i ≠ 0)
    (P : F → Prop) (hP : ∀ s : ℝ, 0 < s → ∃ c, P c ∧ ‖c‖ = s) :
    ∃ (c : F) (τ : F →+*₁ BoundedSeries F), P c ∧ c ≠ 0 ∧
      (∀ z, constantCoeff (τ z) = z) ∧
      (∀ i, τ (x i) = C (x i) + C (c * y i) * X) ∧
      (dist τ C < 1 → (∀ z, (τ z).IsTate) → False) := by
  obtain ⟨σ, hc, he⟩ := (hx.existsUnique_powerSeriesLift (RingHom.id F)
    (fun i => PowerSeries.C (x i) + PowerSeries.C (y i) * PowerSeries.X)
    (fun i => by simp)).exists
  have hpoly (i) : PowerSeries.IsPolynomial (σ (x i)) := by
    rw [PowerSeries.isPolynomial_iff_eventually]
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp [he, PowerSeries.coeff_X, PowerSeries.coeff_C, hn.ne', (Nat.zero_lt_of_lt hn).ne']
  obtain ⟨i, hi⟩ := hy
  obtain ⟨r, hri⟩ := exists_gt (‖x i‖ / ‖y i‖)
  have hr := (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans_lt hri
  have h : ¬ ContractiveRadius r σ := by
    intro hb
    apply ((div_lt_iff₀' (norm_pos_iff.mpr hi)).mp hri).not_ge
    simpa [he] using hb (x i) 1
  obtain ⟨c, τ, hcP, hc₀, -, -, hτ, hτ', -, hstrict⟩ :=
    exists_boundary_rescaling hc hx hpoly P hP hr h
  refine ⟨c, τ, hcP, hc₀, hτ, fun i => toPowerSeries_injective ?_, hstrict⟩
  rw [hτ', he]
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_rescale]
  match n with
  | 0 => simp
  | 1 => simp
  | n+2 => simp

end Shift

end ContractiveRadius

end OAI.Analysis.Nonarchimedean
