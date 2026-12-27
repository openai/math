module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Stock.Digit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.InvertP

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

namespace Stock

open Filter
open scoped Topology


/-!
# Algebra of fractions common to all annuli
-/

variable (p)

def den : Submonoid (AInf p) where
  carrier := {x | ∃ (n : ℕ) (a : TiltInt p), a ≠ 0 ∧ x = (p : AInf p)^n * AInf.teich a}
  one_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨n,a,ha,rfl⟩ ⟨m,b,hb,rfl⟩
    exact ⟨n+m, a*b, mul_ne_zero ha hb, by rw [pow_add, map_mul, mul_mul_mul_comm]⟩

structure RawData where
  R : Type
  [ring : CommRing R]
  [alg : Algebra (AInf p) R]
  [loc : IsLocalization (den p) R]

noncomputable opaque rawData : RawData p := { R := Localization (den p) }

attribute [instance] RawData.ring RawData.alg RawData.loc

/-- A_inf with p and nonzero Teichmüllers inverted. -/
abbrev Raw := (rawData p).R

variable {p}

/-- Input A_inf. -/
def witt : AInf p →+* Raw p := algebraMap _ _

lemma unit_p (p : Nat.Primes) : IsUnit (p : Raw p) := by
  rw [← map_natCast (algebraMap (AInf p) (Raw p))]
  exact IsLocalization.map_units (M := den p) _ ⟨_, 1, 1, one_ne_zero, by simp⟩

private lemma teich_exists (p : Nat.Primes) :
    ∃ τ : Tilt p →*₀ Raw p, ∀ a : TiltInt p, τ a.val = witt (AInf.teich a) := by
  let f := IsLocalization.toLocalizationMap (nonZeroDivisors (TiltInt p)) (Tilt p)
  let g := witt.toMonoidHom.comp (AInf.teich (p:=p)).toMonoidHom
  have h (a : nonZeroDivisors (TiltInt p)) : IsUnit (g a) :=
    IsLocalization.map_units (M := den p) _
      ⟨_, 0, a.val, nonZeroDivisors.ne_zero a.property, by simp⟩
  have he (a : TiltInt p) : f.lift h a.val = witt (AInf.teich a) := f.lift_eq h a
  exact ⟨{ f.lift h with map_zero' := by simpa using he 0 }, he⟩

/-- Teichmüller on the whole field. -/
@[no_expose] def τ : Tilt p →*₀ Raw p := (teich_exists p).choose

lemma τ_int (a : TiltInt p) : τ a.val = witt (AInf.teich a) :=
  (teich_exists p).choose_spec a

lemma tilt_clear (a : Tilt p) :
    ∃ b c : TiltInt p, c.val ≠ 0 ∧ a * c.val = b.val := by
  obtain ⟨⟨b,c⟩,e⟩ := IsLocalization.surj (nonZeroDivisors (TiltInt p)) a
  exact ⟨b,c.val,fun h => nonZeroDivisors.ne_zero c.property (Subtype.ext h),e⟩

lemma tilt_induction {P : Tilt p → Prop} (a : Tilt p)
    (int : ∀ x : TiltInt p, P x.val)
    (div : ∀ a b, b ≠ 0 → P b → P (a*b) → P a) : P a := by
  obtain ⟨b,c,hc,e⟩ := tilt_clear a
  exact div a _ hc (int c) (e.symm ▸ int b)

instance : Algebra ℤ_[p] (Raw p) :=
  Algebra.compHom _ (algebraMap _ (AInf p))

@[no_expose] instance : Algebra ℚ_[p] (Raw p) :=
  (IsLocalization.Away.lift (S:=ℚ_[p]) (p:ℤ_[p])
    (g:=algebraMap _ (Raw p)) (by rw [map_natCast]; exact unit_p p)).toAlgebra

instance : IsScalarTower ℤ_[p] ℚ_[p] (Raw p) :=
  .of_algebraMap_eq (fun _ => (IsLocalization.Away.lift_eq _ _ _).symm)

lemma raw_shape (x : Raw p) : ∃ (c : ℚ_[p]) (a : Tilt p) (z : AInf p),
    x = c • (τ a * witt z) := by
  obtain ⟨⟨z,d,hd⟩,e⟩ := IsLocalization.surj (den p) x
  change x * witt d = witt z at e
  obtain ⟨n,a,ha,rfl⟩ := hd
  have ha' : a.val ≠ 0 := fun h => ha (Subtype.ext h)
  refine ⟨((p:ℚ_[p])^n)⁻¹, a.val⁻¹, z, ?_⟩
  rw [← e, map_mul, map_pow, map_natCast, ← τ_int]
  rw [show τ (a.val⁻¹) * (x * ((p:Raw p)^n * τ a.val)) =
    ((p:ℚ_[p])^n) • (x * (τ (a.val⁻¹) * τ a.val)) by
      rw [Algebra.smul_def, map_pow, map_natCast]; ring]
  rw [← map_mul, inv_mul_cancel₀ ha', map_one, mul_one,
    inv_smul_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))]

variable {R : Type*} [CommRing R] [Algebra ℚ_[p] R]

lemma lift_aux {f : AInf p →+* R} (h : ∀ a, a ≠ 0 → IsUnit (f (AInf.teich a)))
    (x : den p) : IsUnit (f x.val) := by
  obtain ⟨_,n,a,ha,rfl⟩ := x
  rw [map_mul, map_pow, map_natCast, ← map_natCast (algebraMap ℚ_[p] R)]
  exact (((Nat.cast_ne_zero.mpr p.2.ne_zero).isUnit.map _).pow _).mul (h a ha)

def lift (f : AInf p →+* R) (h : ∀ a, a ≠ 0 → IsUnit (f (AInf.teich a))) :
    Raw p →+* R :=
  IsLocalization.lift (lift_aux h)

lemma lift_witt (f : AInf p →+* R) (h : ∀ a, a ≠ 0 → IsUnit (f (AInf.teich a)))
    (x : AInf p) : lift f h (witt x) = f x :=
  IsLocalization.lift_eq ..

lemma lift_commutes (F : Raw p →+* R)
    (h : ∀ c : ℤ_[p], F (witt (algebraMap _ _ c)) = algebraMap ℚ_[p] R c.val)
    (c : ℚ_[p]) : F (algebraMap _ _ c) = algebraMap _ _ c := by
  apply DFunLike.congr_fun (f := F.comp (algebraMap _ _)) (g := algebraMap _ _) _ c
  refine qp_ext _ _ _ fun z => ?_
  rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  exact h z

open scoped NNReal

lemma support (p : Nat.Primes) (s : Rad) : den p ≤ (gv p s).supp.primeCompl := by
  rintro _ ⟨n,a,ha,rfl⟩ h
  replace h := ((gv p s).mem_supp_iff _).mp h
  rw [map_mul, map_pow, ← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_zero,
    coe_gv, coe_gv, g_teich, g_p] at h
  exact (mul_pos (pow_pos (q_pos p) n) (w_pos s a.val (fun t => ha (Subtype.ext t)))).ne' h

def v (p : Nat.Primes) (s : Rad) : Valuation (Raw p) ℝ≥0 :=
  (gv p s).extendToLocalization (support p s) _

def cost (s : Rad) (x : Raw p) : ℝ := v p s x

lemma cost_witt (s : Rad) (x : AInf p) : cost s (witt x) = g s x := by
  rw [cost, v, witt, Valuation.extendToLocalization_apply_map_apply, coe_gv]

lemma cost_nonneg (s : Rad) (x : Raw p) : 0 ≤ cost s x := (v p s x).2

@[simp] lemma cost_zero (p : Nat.Primes) (s : Rad) : cost s (0 : Raw p) = 0 := by simp [cost]

@[simp] lemma cost_one (p : Nat.Primes) (s : Rad) : cost s (1 : Raw p) = 1 := by simp [cost]

lemma cost_mul (s : Rad) (x y : Raw p) : cost s (x*y) = cost s x * cost s y := by simp [cost]

lemma cost_add (s : Rad) (x y : Raw p) :
    cost s (x+y) ≤ max (cost s x) (cost s y) := by
  simp only [cost, ← NNReal.coe_max, NNReal.coe_le_coe]
  exact (v p s).map_add _ _

@[simp] lemma cost_neg (s : Rad) (x : Raw p) : cost s (-x) = cost s x := by simp [cost]

lemma cost_τ (s : Rad) (x : Tilt p) : cost s (τ x) = w s x := by
  induction x using tilt_induction with
  | int => rw [τ_int, cost_witt, g_teich]
  | div a b hb eb e =>
    rw [map_mul, cost_mul, w_mul, eb] at e
    exact mul_right_cancel₀ (w_pos _ _ hb).ne' e

lemma cost_const (s : Rad) (c : ℚ_[p]) :
    cost s (algebraMap _ (Raw p) c) = ‖c‖ := by
  by_cases hc : c = 0
  · simp [hc]
  let f := (v p s).comap (algebraMap ℚ_[p] _)
  have hp : (f p : ℝ) = q p := by
    change cost s (algebraMap ℚ_[p] _ p) = _
    rw [map_natCast, ← map_natCast witt, cost_witt, g_p]
  let d : ℚ_[p] := (p:ℚ_[p]) ^ c.valuation
  have de : ‖c‖ = ‖d‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hc, norm_zpow, Padic.norm_p, inv_zpow, zpow_neg]
  have dle (x y : ℚ_[p]) (h : ‖x‖ = ‖y‖) (hy : y ≠ 0) : f x ≤ f y := by
    rw [← div_mul_cancel₀ x hy, map_mul]
    apply mul_le_of_le_one_left'
    let z : ℤ_[p] := ⟨x/y, by rw [norm_div, h]; exact div_self_le_one _⟩
    rw [← NNReal.coe_le_coe]
    change cost s (algebraMap _ (Raw p) (algebraMap ℤ_[p] ℚ_[p] z)) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact (cost_witt s (algebraMap _ _ z)).trans_le (g_bound ..)
  change (f c : ℝ) = _
  rw [(dle c d de (norm_pos_iff.mp (de ▸ norm_pos_iff.mpr hc))).antisymm
    (dle _ _ de.symm hc), de]
  rw [map_zpow₀, norm_zpow, NNReal.coe_zpow, hp, Padic.norm_p]
  rfl

lemma cost_smul (s : Rad) (c : ℚ_[p]) (x : Raw p) :
    cost s (c • x) = ‖c‖ * cost s x := by
  rw [Algebra.smul_def, cost_mul, cost_const]

@[fun_prop] lemma cost_continuous (x : Raw p) : Continuous fun s => cost s x := by
  obtain ⟨c,a,z,rfl⟩ := raw_shape x
  simp only [cost_smul, cost_mul, cost_τ, cost_witt]
  fun_prop

/-- Cost inequalities in a normalized digit expansion. -/
lemma cost_digit_iff (s : Rad) (c : ℚ_[p]) (a : Tilt p) (z : AInf p) (b : ℝ) :
    cost s (c • (τ a * witt z)) ≤ b ↔
      ∀ i : ℕ, ‖c‖ * q p ^ i * w s (a * (AInf.red (tail^[i] z)).val) ≤ b := by
  simp only [cost_smul, cost_mul, cost_τ, cost_witt, w_mul, ← mul_assoc,
    mul_right_comm ‖c‖ _ (w s a)]
  rcases (mul_nonneg (norm_nonneg c) (w_nonneg s a)).eq_or_lt with e | h
  · simp [← e]
  simp only [mul_assoc (‖c‖ * w s a), ← le_div_iff₀' h]
  exact ⟨fun k i => (g_digit s z i).trans k, fun k => ciSup_le k⟩

lemma w_between {r s t : Rad} (rs : r ≤ s) (st : s ≤ t) (a : Tilt p) :
    w s a ≤ max (w r a) (w t a) := by
  by_cases ha : a = 0
  · simp [ha]
  rcases le_total ‖a‖ 1 with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr ha) h rs)
  · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le h st)

lemma cost_between {r s t : Rad} (rs : r ≤ s) (st : s ≤ t) (x : Raw p) :
    cost s x ≤ max (cost r x) (cost t x) := by
  obtain ⟨c,a,z,rfl⟩ := raw_shape x
  refine (cost_digit_iff ..).mpr fun i => ?_
  rcases le_max_iff.mp (w_between rs st (a * (AInf.red (tail^[i] z)).val)) with h|h <;>
    apply le_trans (mul_le_mul_of_nonneg_left h
      (mul_nonneg (norm_nonneg _) (pow_nonneg (q_pos p).le _)))
  · exact (cost_digit_iff ..).mp (le_max_left ..) i
  · exact (cost_digit_iff ..).mp (le_max_right ..) i

lemma w_mid {r s t : Rad} (h : s.val + s.val = r.val + t.val) (a : Tilt p) :
    w s a * w s a = w r a * w t a := by
  by_cases ha : a = 0
  · simp [ha]
  unfold w
  rw [← Real.rpow_add (norm_pos_iff.mpr ha), h, Real.rpow_add (norm_pos_iff.mpr ha)]

lemma cost_mid {r s t : Rad} (h : s.val + s.val = r.val + t.val) (x : Raw p) :
    cost s x ^ 2 ≤ cost r x * cost t x := by
  rw [← Real.le_sqrt (cost_nonneg s x) (mul_nonneg (cost_nonneg ..) (cost_nonneg ..))]
  obtain ⟨c,a,z,rfl⟩ := raw_shape x
  refine (cost_digit_iff ..).mpr fun i => Real.le_sqrt_of_sq_le ?_
  rw [sq, mul_mul_mul_comm, w_mid h, mul_mul_mul_comm]
  exact mul_le_mul ((cost_digit_iff ..).mp le_rfl i) ((cost_digit_iff ..).mp le_rfl i)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (q_pos p).le _)) (w_nonneg ..))
    (cost_nonneg ..)

private def inc (s : Rad) (n : ℕ) : Rad :=
  ⟨s.val + 1 / (n + 1), add_pos s.2 (by positivity)⟩

private lemma cost_inc (s : Rad) (x : Raw p) :
    Tendsto (fun n => cost (inc s n) x) atTop (𝓝 (cost s x)) := by
  refine (cost_continuous x).continuousAt.tendsto.comp ?_
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n : ℕ => s.val + 1 / (n + 1)) atTop (𝓝 s.val)
  simpa using tendsto_const_nhds (x:=s.val) |>.add tendsto_one_div_add_atTop_nhds_zero_nat

private lemma cost_inc_mono (s : Rad) (a : Tilt p) (c : ℚ_[p]) (n : ℕ) :
    cost (inc s n) (c • τ a) = cost s (c • τ a) * ‖a‖ ^ (1 / ((n:ℝ) + 1)) := by
  rw [cost_smul, cost_smul, cost_τ, cost_τ]
  by_cases ha : a = 0
  · simp [ha]
  rw [mul_assoc, w, w, ← Real.rpow_add (norm_pos_iff.mpr ha)]
  rfl

private lemma cost_inc_collide (s : Rad) (a b : Tilt p) (c d : ℚ_[p]) :
    ∀ᶠ n in atTop, cost (inc s n) (c • τ a) ≠ 0 →
      cost (inc s n) (c • τ a) = cost (inc s n) (d • τ b) →
      ‖c‖ = ‖d‖ ∧ ‖a‖ = ‖b‖ := by
  by_cases h : cost s (c • τ a) = cost s (d • τ b)
  · refine Eventually.of_forall fun n hn eq => ?_
    rw [cost_inc_mono] at hn eq
    rw [cost_inc_mono, ← h] at eq
    have ca := left_ne_zero_of_mul hn
    replace eq := (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) (by positivity)).mp
      (mul_left_cancel₀ ca eq)
    rw [cost_smul, cost_τ] at ca h
    rw [cost_smul, cost_τ, w, w, ← eq] at h
    exact ⟨mul_right_cancel₀ (right_ne_zero_of_mul ca) h, eq⟩
  · filter_upwards [((cost_inc s _).sub (cost_inc s _)).eventually_ne (sub_ne_zero.mpr h)] with n hn
    exact fun _ e => (sub_ne_zero.mp hn e).elim

/-- Monomials with distinct signatures have no cancellation at any radius.
At slightly larger radii the nonzero costs are all distinct; now use continuity.
-/
lemma cost_le_sum {ι : Type*} (s : Rad) (S : Finset ι) (c : ι → ℚ_[p]) (a : ι → Tilt p)
    (inj : ∀ i ∈ S, ∀ j ∈ S, ‖c i‖ = ‖c j‖ → ‖a i‖ = ‖a j‖ → i = j)
    (i : ι) (hi : i ∈ S) :
    cost s (c i • τ (a i)) ≤ cost s (∑ j ∈ S, c j • τ (a j)) := by
  classical
  have h := (eventually_all_finset S).mpr fun i _ =>
    (eventually_all_finset S).mpr fun j _ => cost_inc_collide s (a i) (a j) (c i) (c j)
  refine le_of_tendsto_of_tendsto (cost_inc s _) (cost_inc s _) ?_
  filter_upwards [h] with n hn
  obtain ⟨j,hj,mx⟩ := S.exists_max_image (fun j => cost (inc s n) (c j • τ (a j))) ⟨i,hi⟩
  refine (mx i hi).trans ?_
  by_cases z : cost (inc s n) (c j • τ (a j)) = 0
  · exact z.trans_le (cost_nonneg ..)
  rw [cost, cost, (v ..).map_sum_eq_of_lt hj]
  intro k hk
  obtain ⟨hk,hne⟩ := Finset.mem_sdiff.mp hk
  rw [← NNReal.coe_lt_coe]
  refine lt_of_le_of_ne (mx k hk) fun e => ?_
  obtain ⟨cc,aa⟩ := hn j hj k hk z e.symm
  exact hne (Finset.mem_singleton.mpr (inj _ hj _ hk cc aa).symm)

def digit (z : AInf p) (i : ℕ) : Tilt p :=
  (AInf.red (tail^[i] z)).val

lemma sum_digit (z : AInf p) (n : ℕ) :
    witt z - ∑ i ∈ Finset.range n, ((p:ℚ_[p])^i) • τ (digit z i) =
      ((p:ℚ_[p])^n) • witt (tail^[n] z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, ← smul_sub, pow_succ, mul_smul,
      Function.iterate_succ_apply', digit, τ_int, ← map_sub]
    simp only [show ∀ y : AInf p, y - AInf.teich (AInf.red y) = p * tail y from
      fun y => (eq_sub_iff_add_eq'.mpr (tail_spec y)).symm,
      map_mul, map_natCast, Algebra.smul_def]

variable {F : Type*} [NormedCommRing F] [NormedAlgebra ℚ_[p] F]

lemma digit_limit (f : Raw p →ₐ[ℚ_[p]] F)
    (h : ∀ z, ‖f (witt z)‖ ≤ 1) (z : AInf p) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, ((p:ℚ_[p])^i) • f (τ (digit z i)))
      atTop (𝓝 (f (witt z))) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (q_limit p))
  rw [norm_sub_rev]
  simp only [← map_smul f, ← map_sum, ← map_sub, sum_digit]
  rw [map_smul, norm_smul, norm_pow, Padic.norm_p]
  exact mul_le_of_le_one_right (pow_nonneg (q_pos p).le _) (h _)

lemma raw_limit (f : Raw p →ₐ[ℚ_[p]] F)
    (h : ∀ z, ‖f (witt z)‖ ≤ 1) (c : ℚ_[p]) (a : Tilt p) (z : AInf p) :
    Tendsto (fun n => ∑ i ∈ Finset.range n,
      (c * (p:ℚ_[p])^i) • f (τ (a * digit z i)))
      atTop (𝓝 (f (c • (τ a * witt z)))) := by
  simp only [map_mul, mul_smul, map_smul, ← mul_smul_comm _ _ (f (τ _)), ← Finset.mul_sum,
    ← Finset.smul_sum]
  rw [← mul_smul_comm]
  exact ((digit_limit f h z).const_smul c).const_mul (f (τ a))

lemma lift_commutes_of_bound (f : Raw p →+* F) (h : ∀ z, ‖f (witt z)‖ ≤ 1)
    (x : ℚ_[p]) : f (algebraMap _ _ x) = algebraMap _ _ x := by
  apply lift_commutes
  let g := f.comp (witt.comp (algebraMap ℤ_[p] _))
  have hc : Continuous g := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero]
    refine Metric.tendsto_nhds_nhds.mpr fun ε he => ?_
    obtain ⟨n,hn⟩ := ((q_limit p).eventually (gt_mem_nhds he)).exists
    refine ⟨_, pow_pos (q_pos p) n, fun {x} hx => ?_⟩
    rw [dist_zero_right, q, inv_pow, ← zpow_natCast, ← zpow_neg] at hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow x n).mp hx.le)
    rw [dist_zero_right, map_mul, map_pow, map_natCast, ← map_natCast (algebraMap ℚ_[p] F),
      ← map_pow, ← Algebra.smul_def, norm_smul, norm_pow, Padic.norm_p]
    exact (mul_le_of_le_one_right (pow_nonneg (q_pos p).le n) (h _)).trans_lt hn
  intro c
  change g c = _
  induction c using PadicInt.denseRange_natCast.induction_on with
  | hp => exact isClosed_eq hc ((continuous_algebraMap ..).comp continuous_subtype_val)
  | ih => simp

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
