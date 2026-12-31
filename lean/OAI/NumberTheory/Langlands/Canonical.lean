module

public import OAI.NumberTheory.Langlands.MerUnits.CanonicalAPI
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Canonical products for sequences with multiplicity

Genus-one products, including a weighted summability API also for zeta regularization.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology

namespace OAI.NumberTheory.Langlands.Canonical

variable {ι : Type*}

/-- Counting hypothesis for exponent `a`. -/
def Count (m : ι → ℕ) (r : ι → ℂ) (a : ℝ) : Prop :=
  Summable fun i ↦ (m i : ℝ) * (1 + ‖r i‖) ^ (-a)

variable {m : ι → ℕ} {r : ι → ℂ} {a : ℝ}

lemma Count.summable (h : Count m r a) :
    Summable fun i ↦ (m i : ℝ) * (1 + ‖r i‖) ^ (-a) := h

lemma Count.mono_exponent (h : Count m r a) {b : ℝ} (hab : a ≤ b) : Count m r b := by
  apply h.summable.of_nonneg_of_le (fun _ ↦ by positivity)
  intro i
  gcongr
  simp

lemma Count.eventually (h : Count m r a) (R : ℝ) :
    ∀ᶠ i in cofinite, m i ≠ 0 → R < ‖r i‖ := by
  by_cases hR : R < 0
  · exact .of_forall fun _ _ ↦ hR.trans_le (norm_nonneg _)
  obtain ⟨b, hab, hb⟩ : ∃ b, a ≤ b ∧ 0 ≤ b := ⟨_, le_max_left .., le_max_right ..⟩
  filter_upwards [(h.mono_exponent hab).summable.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (show 0 < (1+R) ^ (-b) by
      have := le_of_not_gt hR; positivity))] with i hi hmi
  by_contra! hiR
  exact (hi.not_ge) (calc
    (1+R) ^ (-b) ≤ (1 + ‖r i‖) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by simpa)
    _ ≤ _ := le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hmi))

lemma Count.mono (h : Count m r a) {m' : ι → ℕ} (hle : ∀ i, m' i ≤ m i) :
    Count m' r a := by
  apply h.summable.of_nonneg_of_le (fun _ ↦ by positivity)
  intro i
  gcongr
  exact hle i

/-- Main comparison test. -/
lemma Count.summable_of_le (h : Count m r a) (ha : 0 ≤ a) {f : ι → ℝ} {K : ℝ}
    (hK : 0 < K)
    (hf : ∀ᶠ i in cofinite, m i ≠ 0 → 1 + ‖r i‖ ≤ K * f i) :
    Summable fun i ↦ (m i : ℝ) * f i ^ (-a) := by
  apply (h.summable.mul_right (K ^ a)).of_norm_bounded_eventually
  filter_upwards [hf] with i hi
  by_cases hmi : m i = 0
  · simp [hmi]
  have hfi : 0 < f i :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (hi hmi)) hK.le
  rw [Real.norm_of_nonneg (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← inv_inv (K ^ a), ← Real.rpow_neg hK.le, ← div_eq_mul_inv,
    ← Real.div_rpow (by positivity : 0 ≤ 1 + ‖r i‖) hK.le (-a)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) ((div_le_iff₀' hK).mpr (hi hmi)) (by simpa)

lemma Count.summable_norm (h : Count m r a) (ha : 0 ≤ a) :
    Summable fun i ↦ (m i : ℝ) * ‖r i‖ ^ (-a) := by
  apply h.summable_of_le ha (K := 2) (by norm_num)
  filter_upwards [h.eventually 1] with i hi hmi
  linarith [hi hmi]

/-- Scale, with the origin treated separately. -/
def radius (w : ℂ) : ℝ := if w = 0 then 1 else ‖w‖

lemma radius_pos (w : ℂ) : 0 < radius w := by
  unfold radius
  split <;> positivity

lemma Count.summable_radius (h : Count m r a) (ha : 0 ≤ a) :
    Summable fun i ↦ (m i : ℝ) * radius (r i) ^ (-a) := by
  apply h.summable_of_le ha (K := 2) (by norm_num)
  filter_upwards [h.eventually 1] with i hi hmi
  unfold radius
  split
  · next e => rw [e]; norm_num
  · linarith [hi hmi]

/-- Genus-one factor with zero at `w`. -/
def factor (w z : ℂ) : ℂ :=
  if w = 0 then z else (1 - z / w) * exp (z / w)

lemma differentiable_factor (w : ℂ) : Differentiable ℂ (factor w) := by
  unfold factor
  split <;> fun_prop

lemma factor_ne_zero {w z : ℂ} (h : z ≠ w) : factor w z ≠ 0 := by
  by_cases hw : w = 0
  · simpa [factor, hw] using h
  simp [factor, hw, sub_eq_zero, eq_div_iff hw, Ne.symm h]

private lemma log_bound {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖log (1-z) + z‖ ≤ ‖z‖^2 := by
  have h := norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
  have hi : (1-‖z‖)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  exact h.trans (by nlinarith [sq_nonneg ‖z‖])

private lemma exp_factor {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    (1 - z) * exp z = exp (log (1-z) + z) := by
  rw [exp_add, exp_log]
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hz
  norm_num at hz

private lemma factor_bound {a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 2) (w z : ℂ) :
    ‖factor w z‖ ≤ Real.exp ((2*(1+‖z‖)) ^ a * radius w ^ (-a)) := by
  rw [Real.rpow_neg (radius_pos _).le, ← div_eq_mul_inv,
    ← Real.div_rpow (by positivity) (radius_pos _).le]
  unfold factor radius
  by_cases hw : w = 0
  · rw [ite_eq_left hw, ite_eq_left hw, div_one]
    have : 2 * (1 + ‖z‖) ≤ _ :=
      Real.self_le_rpow_of_one_le (by linarith [norm_nonneg z]) ha
    exact (by linarith [norm_nonneg z] : ‖z‖ ≤ _).trans (Real.add_one_le_exp _)
  rw [ite_eq_right hw, ite_eq_right hw]
  let u := z / w
  have hu : 2*‖u‖ ≤ 2*(1+‖z‖)/‖w‖ := by
    rw [show ‖u‖ = _ from norm_div z w, ← mul_div_assoc]
    gcongr
    linarith
  change ‖(1-u)*exp u‖ ≤ _
  by_cases h : ‖u‖ ≤ 1/2
  · rw [exp_factor h, norm_exp, Real.exp_le_exp]
    refine (re_le_norm _).trans ((log_bound h).trans ?_)
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg u)
      (by linarith) ha' (by intros; linarith)).trans
      (Real.rpow_le_rpow (norm_nonneg u) (by linarith [norm_nonneg u]) (by linarith))
  calc
    _ ≤ Real.exp ‖u‖ * Real.exp ‖u‖ := by
      rw [norm_mul, norm_exp]
      gcongr
      · exact (norm_sub_le ..).trans (by rw [norm_one, add_comm]; exact Real.add_one_le_exp _)
      · exact re_le_norm _
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp, ← two_mul]
      exact hu.trans (Real.self_le_rpow_of_one_le (by linarith) ha)

/-- Genus-one product. -/
def canon (m : ι → ℕ) (r : ι → ℂ) (z : ℂ) : ℂ :=
  ∏' i, factor (r i) z ^ m i

private lemma majorant (h : Count m r 2) {K : Set ℂ} (hK : IsCompact K) :
    ∃ u : ι → ℝ, Summable u ∧
      ∀ᶠ i in cofinite, ∀ z ∈ K, ‖factor (r i) z ^ m i - 1‖ ≤ u i := by
  obtain ⟨R, hR, hb⟩ := hK.isBounded.exists_pos_norm_le
  let v i := (m i : ℝ) * (R / ‖r i‖)^2
  have hv : Summable v := by
    refine ((h.summable_norm (by norm_num)).mul_left (R^2)).congr fun i ↦ ?_
    dsimp only [v]
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, div_pow, div_eq_mul_inv]
    exact mul_left_comm _ _ _
  refine ⟨_, hv.mul_left 2, ?_⟩
  filter_upwards [h.eventually (2*R), hv.tendsto_cofinite_zero.eventually
    (ge_mem_nhds zero_lt_one)] with i hi hvi z hz
  by_cases hm : m i = 0
  · simp [hm, v]
  have hr := hi hm
  have hr' : 0 < ‖r i‖ := by linarith
  have hz' : ‖z / r i‖ ≤ 1/2 := by
    rw [norm_div, div_le_iff₀ hr']; linarith [hb z hz]
  have hl : ‖(m i : ℂ) * (log (1-z/r i) + z/r i)‖ ≤ v i := by
    rw [norm_mul, norm_natCast]
    refine mul_le_mul_of_nonneg_left ((log_bound hz').trans ?_) (by positivity)
    rw [norm_div]
    gcongr
    exact hb z hz
  rw [factor, ite_eq_right (norm_pos_iff.mp hr'), exp_factor hz', ← exp_nat_mul]
  exact (norm_exp_sub_one_le (hl.trans hvi)).trans (by gcongr)

lemma Count.hasProdUniformlyOn (h : Count m r 2) {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun i z ↦ factor (r i) z ^ m i) (canon m r) K := by
  obtain ⟨u, hu, hb⟩ := majorant h hK
  have := hu.hasProdUniformlyOn_one_add hK (f := fun i z ↦ factor (r i) z ^ m i - 1) hb
    (fun i ↦ ((((differentiable_factor _).pow _).continuous).sub continuous_const).continuousOn)
  simpa only [add_sub_cancel] using! this

lemma Count.hasProd (h : Count m r 2) (z : ℂ) :
    HasProd (fun i ↦ factor (r i) z ^ m i) (canon m r z) :=
  (h.hasProdUniformlyOn isCompact_singleton).hasProd (Set.mem_singleton z)

lemma Count.tendsto (h : Count m r 2) :
    TendstoLocallyUniformlyOn (fun (S : Finset ι) z ↦ ∏ i ∈ S, factor (r i) z ^ m i)
      (canon m r) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  exact fun K _ hK ↦ hasProdUniformlyOn_iff_tendstoUniformlyOn.mp (h.hasProdUniformlyOn hK)

private lemma diff_fin (S : Finset ι) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ S, factor (r i) z ^ m i) Set.univ :=
  (Differentiable.fun_finsetProd (fun _ _ ↦ (differentiable_factor _).pow _)).differentiableOn

lemma Count.differentiable (h : Count m r 2) : Differentiable ℂ (canon m r) :=
  differentiableOn_univ.mp (h.tendsto.differentiableOn (.of_forall diff_fin) isOpen_univ)

lemma Count.ne_zero (h : Count m r 2) {z : ℂ} (hz : ∀ i, m i ≠ 0 → z ≠ r i) :
    canon m r z ≠ 0 := by
  obtain ⟨u, hu, hb⟩ := majorant h (K := {z}) isCompact_singleton
  have hs : Summable (fun i ↦ factor (r i) z ^ m i - 1) :=
    hu.of_norm_bounded_eventually (hb.mono fun _ hi ↦ hi z rfl)
  have hn i : 1 + (factor (r i) z ^ m i - 1) ≠ 0 := by
    rw [add_sub_cancel]
    by_cases hm : m i = 0
    · simp [hm]
    exact pow_ne_zero _ (factor_ne_zero (hz i hm))
  simpa only [add_sub_cancel] using! tprod_one_add_ne_zero_of_summable hn hs.norm

lemma Count.growth (h : Count m r a) (ha : 1 ≤ a) (ha' : a ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖canon m r z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ a) := by
  let u i := (m i : ℝ) * radius (r i) ^ (-a)
  have hu : Summable u := h.summable_radius (by linarith)
  have hu' i : 0 ≤ u i := by dsimp [u]; have := radius_pos (r i); positivity
  have : 0 ≤ ∑' i, u i := tsum_nonneg hu'
  refine ⟨(1 + ∑' i, u i) * 2 ^ a, by positivity, fun z ↦ ?_⟩
  apply le_of_tendsto' ((h.mono_exponent ha').hasProd z).norm
  intro S
  let R := (2 * (1+‖z‖)) ^ a
  calc
    _ ≤ ∏ i ∈ S, Real.exp (u i * R) := by
      refine Finset.prod_le_prod₀ (by intros; positivity) (fun i _ ↦ ?_)
      rw [norm_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) (factor_bound ha ha' _ _) _).trans ?_
      rw [← Real.exp_nat_mul]
      exact le_of_eq (congrArg Real.exp (by dsimp [u,R]; ring))
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.sum_mul,
        mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right ((hu.sum_le_tsum S (fun i _ ↦ hu' i)).trans
        (le_add_of_nonneg_left zero_le_one)) (by positivity)

lemma logDeriv_factor {w z : ℂ} (h : z ≠ w) :
    logDeriv (factor w) z = (z-w)⁻¹ + w⁻¹ := by
  unfold factor
  by_cases hw : w = 0
  · subst w; simp
  simp only [ite_eq_right hw]
  have hd := (hasDerivAt_id' z).div_const w
  rw [logDeriv_apply, ((hd.const_sub 1).fun_mul hd.cexp).deriv]
  have := sub_ne_zero.mpr h
  field_simp
  ring

lemma Count.logDeriv (h : Count m r 2) {z : ℂ} (hz : ∀ i, m i ≠ 0 → z ≠ r i) :
    HasSum (fun i ↦ (m i : ℂ) * ((z - r i)⁻¹ + (r i)⁻¹)) (logDeriv (canon m r) z) := by
  refine (logDeriv_tendsto isOpen_univ (Set.mem_univ z) h.tendsto
    (.of_forall diff_fin) (h.ne_zero hz)).congr (fun S ↦ ?_)
  rw [logDeriv_fun_prod]
  · refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [logDeriv_fun_pow (differentiable_factor _ z)]
    by_cases hm : m i = 0
    · simp [hm]
    rw [logDeriv_factor (hz i hm)]
  · intro i _
    by_cases hm : m i = 0
    · simp [hm]
    exact pow_ne_zero _ (factor_ne_zero (hz i hm))
  · exact fun _ _ ↦ (differentiable_factor _ z).pow _

lemma Count.add_product {n : ι → ℕ} (h : Count m r 2) (h' : Count n r 2) (z : ℂ) :
    canon (m+n) r z = canon m r z * canon n r z := by
  simpa only [canon, Pi.add_apply, pow_add] using ((h.hasProd z).mul (h'.hasProd z)).tprod_eq

lemma Count.factorization {m : ℂ → ℕ} (h : Count m id 2) (w : ℂ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f w ≠ 0 ∧
      ∀ z, canon m id z = (z-w) ^ m w * f z := by
  let m₁ z := if z = w then m z else 0
  let m₂ z := if z = w then 0 else m z
  have e : m₁ + m₂ = m := by ext z; by_cases hz : z = w <;> simp [m₁, m₂, hz]
  have h₁ : Count m₁ id 2 := h.mono (by intro; unfold m₁; split <;> simp)
  have h₂ : Count m₂ id 2 := h.mono (by intro; unfold m₂; split <;> simp)
  obtain ⟨g, hd, hg, he⟩ : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g w ≠ 0 ∧
      ∀ z, factor w z = (z-w) * g z := by
    by_cases hw : w = 0
    · exact ⟨fun _ ↦ 1, by fun_prop, one_ne_zero, by simp [factor, hw]⟩
    refine ⟨fun z ↦ -w⁻¹ * exp (z/w), by fun_prop, by simp [hw], fun z ↦ ?_⟩
    rw [factor, ite_eq_right hw]; field_simp; ring
  refine ⟨fun z ↦ g z ^ m w * canon m₂ id z,
    (hd.pow _).mul h₂.differentiable, mul_ne_zero (pow_ne_zero _ hg) (h₂.ne_zero ?_),
    fun z ↦ ?_⟩
  · intro i hi he'
    exact hi (by simp [m₂, show i = w from he'.symm])
  · have hmul := h₁.add_product h₂ z
    have he₁ : canon m₁ id z = factor w z ^ m w := by simp [canon, m₁, apply_ite]
    rw [e, he₁, he, mul_pow, mul_assoc] at hmul
    exact hmul

end OAI.NumberTheory.Langlands.Canonical

namespace OAI.NumberTheory.Langlands.MerUnits

open Canonical

private lemma canon_aux (m : ℂ → ℕ) (h : ∀ a : ℝ, 1 < a → Count m id a) :
    ∃ f : MerUnits, (⇑f) = canon m id ∧ f.EntireOrderOne ∧ ∀ z, f.ord z = m z := by
  have h₂ := h 2 (by norm_num)
  have hd z := h₂.differentiable.analyticAt z
  have ho z : meromorphicOrderAt (canon m id) z = ((m z : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (hd z).meromorphicAt]
    obtain ⟨g, hg, hn, he⟩ := h₂.factorization z
    exact ⟨g, hg.analyticAt z, hn, .of_forall (fun w ↦ by simp [he w])⟩
  let f := of _ (fun z ↦ (hd z).meromorphicAt) ⟨0, by rw [ho]; exact WithTop.coe_ne_top⟩
  have e : (⇑f) = canon m id := funext (fun z ↦ of_apply _ _ (hd z).meromorphicNFAt)
  have hf z : f.ord z = m z := by rw [ord_eq_iff, e, ho]
  refine ⟨f, e, ⟨fun z ↦ by rw [hf]; simp, ?_⟩, hf⟩
  intro a ha
  have hb : 1 < min a 2 := lt_min ha (by norm_num)
  obtain ⟨C, hC, hg⟩ := (h _ hb).growth hb.le (min_le_right ..)
  refine ⟨C, hC, fun z ↦ ?_⟩
  rw [e]
  refine (hg z).trans ?_
  gcongr
  · simp
  · exact min_le_left ..

private lemma canon_ld_div {f g : MerUnits} {z : ℂ} (hf : f z ≠ 0) (hg : g z ≠ 0) :
    logDeriv (f/g : MerUnits) z = logDeriv f z - logDeriv g z := by
  have hfd : AnalyticAt ℂ f z := Mer.analyticAt_of_ne_zero (f := val f) hf
  have hgd : AnalyticAt ℂ g z := Mer.analyticAt_of_ne_zero (f := val g) hg
  rw [← logDeriv_div z hf hg hfd.differentiableAt hgd.differentiableAt,
    logDeriv_apply, logDeriv_apply]
  have e : (⇑(f/g : MerUnits)) =ᶠ[𝓝 z] fun w ↦ f w / g w :=
    (hgd.continuousAt.eventually_ne hg).mono fun _ h ↦ div_apply f h
  rw [e.deriv_eq, e.eq_of_nhds]
  rfl

lemma GoodCount.count_of_le {m : ℂ → ℤ} (h : GoodCount m) {n : ℂ → ℕ}
    (hn : ∀ z, (n z : ℤ) ≤ |m z|) (a : ℝ) (ha : 1 < a) : Count n id a := by
  apply (h a ha).of_nonneg_of_le (by intro; positivity)
  intro z
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn z) (by positivity)

theorem canonicalProductTheorem : CanonicalProductTheorem := by
  intro m h
  let p z := (m z).toNat
  let n z := (-m z).toNat
  have e z : m z = (p z : ℤ) - n z := by dsimp [p,n]; omega
  have hp := h.count_of_le (n := p) (by intro; dsimp [p]; rw [abs_eq_max_neg]; omega)
  have hn := h.count_of_le (n := n) (by intro; dsimp [n]; rw [abs_eq_max_neg]; omega)
  obtain ⟨f, ef, gf, of'⟩ := canon_aux p hp
  obtain ⟨g, eg, gg, og⟩ := canon_aux n hn
  refine ⟨f/g, ⟨f, g, gf, gg, rfl⟩, funext (fun z ↦ by rw [ord_div, of', og, ← e]), ?_⟩
  have hs (s : ℂ) (hm : m s = 0) :
      HasSum (fun z ↦ (m z : ℂ) * ((s-z)⁻¹ + z⁻¹)) (logDeriv (f/g : MerUnits) s) := by
    have hp' : p s = 0 := by simp [p, hm]
    have hn' : n s = 0 := by simp [n, hm]
    rw [canon_ld_div, ef, eg]
    · have h₁ := (hp 2 (by norm_num)).logDeriv (z := s) (by rintro i hi rfl; exact hi hp')
      have h₂ := (hn 2 (by norm_num)).logDeriv (z := s) (by rintro i hi rfl; exact hi hn')
      refine (h₁.sub h₂).congr_fun (fun z ↦ ?_)
      rw [e z]; simp [sub_mul]
    · rw [← ord_eq_zero_iff, of', hp']; simp
    · rw [← ord_eq_zero_iff, og, hn']; simp
  intro s t h₁ h₂
  refine ((hs s h₁).sub (hs t h₂)).congr_fun (fun z ↦ ?_)
  ring

end OAI.NumberTheory.Langlands.MerUnits
