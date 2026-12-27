module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Norms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Lattice lemmas for adelic extraction

A fixed set of finite places introduces only bounded logarithmic
rounding loss to find a multiplier with prescribed absolute value
bounds. We combine principal-power generators at the finite primes
with the ordinary Minkowski archimedean box in the integral lattice.

Also the additive local-global patch of an array mod algebraic
integers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open Filter

open NumberField H

variable {K : Type} [Field K] [NumberField K] [Places K]

open IsDedekindDomain

lemma integral_finite (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FPlace K, v.abs x ≤ 1 := by
  constructor
  · exact fun h v ↦ (v.norm_le_one_iff _).mpr (v.toPrime.valuation_le_one ⟨x,h⟩)
  intro h
  obtain ⟨y,rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x
    (FPlace.equivPrime.surjective.forall.mpr (fun v ↦ (v.norm_le_one_iff x).mp (h v)))
  exact y.property

lemma local_denom {I : Type} [Finite I] (x : I → K) (v : FPlace K)
    (h : ∀ i, v.abs (x i) ≤ 1) :
    ∃ d : 𝓞 K, d ∉ v.toPrime.asIdeal ∧ ∀ i, IsIntegral ℤ ((d:K) * x i) := by
  classical
  let := Fintype.ofFinite I
  choose a b e using fun i ↦ v.toPrime.exists_primeCompl_mul_eq_of_integer (x i)
    ((v.norm_le_one_iff _).mp (h i))
  refine ⟨(∏ i, b i).val, (∏ i, b i).property, fun i ↦ ?_⟩
  obtain ⟨c,f⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
  rw [f]
  change IsIntegral ℤ (algebraMap (𝓞 K) K ((b i).val * c.val) * x i)
  rw [mul_comm _ (x i), map_mul, ← mul_assoc, e i, ← map_mul]
  exact (a i * c.val).property

lemma patch_lattice {I J : Type} [Finite I] [Fintype J] (x : I → K) (y : J → I → K)
    (h : ∀ v : FPlace K, ∃ f : J → K, ∀ i, v.abs (x i - ∑ j, f j * y j i) ≤ 1) :
    ∃ f : J → K, ∀ i, IsIntegral ℤ (x i - ∑ j, f j * y j i) := by
  let P : Ideal (𝓞 K) := {
    carrier := {d | ∃ f : J → K, ∀ i, IsIntegral ℤ ((d:K)*x i - ∑ j, f j * y j i)}
    zero_mem' := ⟨0,fun i ↦ by simpa using (isIntegral_zero (R := ℤ) (B := K))⟩
    add_mem' := by
      rintro a b ⟨f,h⟩ ⟨g,k⟩
      refine ⟨f+g,fun i ↦ ?_⟩
      simpa [add_mul, Finset.sum_add_distrib, add_sub_add_comm] using (h i).add (k i)
    smul_mem' := by
      rintro a b ⟨f,h⟩
      refine ⟨fun j ↦ a * f j, fun i ↦ ?_⟩
      simpa [mul_assoc, ← Finset.mul_sum, ← mul_sub] using! a.property.mul (h i)
  }
  suffices (1 : 𝓞 K) ∈ P from let ⟨_,g⟩ := this; ⟨_,by simpa using g⟩
  by_contra e
  obtain ⟨M,m,l⟩ := P.exists_le_maximal (fun f ↦ e (by rw [f]; trivial))
  obtain ⟨v,hv⟩ := FPlace.equivPrime.surjective
    ⟨M,m.isPrime,Ring.ne_bot_of_isMaximal_of_not_isField m (RingOfIntegers.not_isField K)⟩
  have eq : v.toPrime.asIdeal = M := congrArg HeightOneSpectrum.asIdeal hv
  obtain ⟨f,hf⟩ := h v
  obtain ⟨d,hd,g⟩ := local_denom _ v hf
  rw [eq] at hd
  exact hd (l ⟨fun j ↦ d*f j, fun i ↦ by simpa [mul_assoc, ← Finset.mul_sum, ← mul_sub] using g i⟩)

lemma abs_lt_iff (v : FPlace K) (a : 𝓞 K) :
    v.abs a < 1 ↔ a ∈ v.toPrime.asIdeal := by
  refine Iff.trans ?_ (v.toPrime.valuation_lt_one_iff_mem (K := K) a)
  change _ ↔ v.toPrime.valuation K (a:K) < 1
  generalize (a : K) = x
  by_cases hx : x = 0
  · simp [hx]
  have e : v.abs (x⁻¹) ≤ 1 ↔ v.toPrime.valuation K (x⁻¹) ≤ 1 := v.norm_le_one_iff _
  rw [map_inv₀, map_inv₀, inv_le_one₀ (v.abs.pos hx), inv_le_one₀ (bot_lt_iff_ne_bot.mpr ((map_ne_zero _).mpr hx))] at e
  exact not_le.symm.trans ((not_congr e).trans not_le)

open scoped nonZeroDivisors

lemma prime_generator (v : FPlace K) :
    ∃ x : K, x ≠ 0 ∧ v.abs x < 1 ∧ ∀ w : FPlace K, w ≠ v → w.abs x = 1 := by
  let I := v.toPrime.asIdeal
  have hi : I ≠ 0 := v.toPrime.ne_bot
  let i : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hi⟩
  let n := orderOf (ClassGroup.mk0 i)
  have hn : 0 < n := orderOf_pos _
  have h : (I^n).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff (i^n).property).mp
      (show ClassGroup.mk0 (i^n) = 1 by rw [map_pow]; exact pow_orderOf_eq_one _)
  obtain ⟨⟨a,ha⟩⟩ := h
  change I^n = Ideal.span {a} at ha
  have an : a ≠ 0 := by
    intro h
    exact pow_ne_zero n hi (by rw [ha,h]; simp)
  refine ⟨a, by simpa, (abs_lt_iff _ _).mpr ?_, fun w hw ↦ ?_⟩
  · refine Ideal.pow_le_self hn.ne' (I := I) ?_
    rw [ha]; exact Ideal.subset_span rfl
  · refine le_antisymm ((integral_finite _).mp a.property w) (le_of_not_gt fun g ↦ hw ?_)
    have l : I^n ≤ w.toPrime.asIdeal := by
      rw [ha]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((abs_lt_iff _ _).mp g))
    refine FPlace.equivPrime.injective (HeightOneSpectrum.ext
      (v.toPrime.isMaximal.eq_of_le w.toPrime.isPrime.ne_top ?_).symm)
    exact fun x hx ↦ w.toPrime.isPrime.mem_of_pow_mem n (l (Ideal.pow_mem_pow hx n))

def logs (x : K) : IPlace K → ℝ := fun v ↦ Real.log (v.abs x)

lemma logs_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : logs (x*y) = logs x + logs y :=
  funext fun v ↦ by
    simp [logs, Real.log_mul (v.abs.pos hx).ne' (v.abs.pos hy).ne']

lemma pf (x : K) :
    (∑ᶠ v : FPlace K, wf v * Real.log (v.abs x)) + arch (logs x) = 0 := by
  let := Fintype.ofFinite (IPlace K)
  let f (v : Place K) := (v.localDegree : ℝ) * Real.log (v.abs x)
  have hf : Function.HasFiniteSupport f :=
    (Place.hasFiniteSupport_log_norm x).subset (Function.support_mul_subset_right _ _)
  have h : ∑ᶠ v, f v = 0 := Place.product_formula_log x
  rw [Place.finsum_split f hf, finsum_eq_sum_of_fintype (α := IPlace K)] at h
  rw [arch_eq]
  simp only [wi, wf, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← finsum_mul, ← Finset.sum_mul, ← add_mul]
  exact mul_eq_zero_of_left h _

lemma logs_nonneg {x : K} (hx : IsIntegral ℤ x) : 0 ≤ arch (logs x) := by
  rw [← pf x]
  apply add_le_of_nonpos_left
  rw [← neg_nonneg, ← finsum_neg_distrib]
  exact finsum_nonneg fun v ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (wf_pos v).le (Real.log_nonpos (v.abs.nonneg x) ((integral_finite x).mp hx v)))

lemma logs_pure {x : K} {v : FPlace K} (h : ∀ w : FPlace K, w ≠ v → w.abs x = 1) :
    arch (logs x) = -(wf v * Real.log (v.abs x)) := by
  have p := pf x
  rw [finsum_eq_single _ v (fun w hw ↦ by simp [h w hw])] at p
  linarith

lemma round_finite (v : FPlace K) :
    ∃ C : ℝ, ∀ a : ℝ, ∃ x : K, x ≠ 0 ∧
      (∀ w : FPlace K, w ≠ v → w.abs x = 1) ∧ Real.log (v.abs x) ≤ a ∧
      arch (logs x) ≤ C - wf v * a := by
  obtain ⟨y,h,hy,g⟩ := prime_generator v
  let b := -Real.log (v.abs y)
  have hb : 0 < b := neg_pos.mpr (Real.log_neg (v.abs.pos h) hy)
  refine ⟨wf v * b, fun a ↦ ?_⟩
  let n := ⌊a/b⌋
  have e : Real.log (v.abs (y^(-n))) = n*b := by simp [b]
  have gv (w : FPlace K) (hw : w ≠ v) : w.abs (y^(-n)) = 1 := by simp [g w hw]
  refine ⟨_, zpow_ne_zero (-n) h, gv, e.le.trans ((le_div_iff₀ hb).mp (Int.floor_le _)), ?_⟩
  rw [logs_pure gv, e]
  have : a < (n+1:ℝ) * b := (div_lt_iff₀ hb).mp (Int.lt_floor_add_one _)
  linarith only [mul_le_mul_of_nonneg_left this.le (wf_pos v).le]

open scoped NNReal ENNReal
open mixedEmbedding

variable (K) in
lemma round_arch :
    ∃ C : ℝ, ∀ b : IPlace K → ℝ, C < arch b →
      ∃ x : K, x ≠ 0 ∧ IsIntegral ℤ x ∧ logs x ≤ b := by
  classical
  let d := (Module.finrank ℚ K : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  let M := minkowskiBound K 1
  refine ⟨M.toReal / d, fun b hb ↦ ?_⟩
  let := Fintype.ofFinite (IPlace K)
  let e := IPlace.equivInfinite (K := K)
  let f (w : InfinitePlace K) : ℝ≥0 := ⟨Real.exp (b (e.symm w)), (Real.exp_pos _).le⟩
  have p : ((∏ w, f w ^ w.mult : ℝ≥0) : ℝ) = Real.exp (arch b * d) := by
    rw [NNReal.coe_prod, ← Equiv.prod_comp e, arch_eq, Finset.sum_mul, Real.exp_sum]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [NNReal.coe_pow]
    change Real.exp (b (e.symm (e v))) ^ v.toInfinite.mult =
      Real.exp (v.localDegree/d * b v * d)
    rw [← v.localDegree_eq_mult, ← Real.exp_nat_mul, Equiv.symm_apply_apply, div_mul_eq_mul_div,
      div_mul_cancel₀ _ hd.ne']
  have lt : M < MeasureTheory.volume (convexBodyLT K f) := by
    rw [convexBodyLT_volume]
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left' (by exact_mod_cast
      (one_le_convexBodyLTFactor K)))
    rw [← ENNReal.toReal_lt_toReal (minkowskiBound_lt_top K 1).ne ENNReal.coe_ne_top, ENNReal.coe_toReal, p]
    exact ((div_lt_iff₀ hd).mp hb).trans (Real.add_one_le_exp _ |>.trans_lt' (lt_add_one _))
  obtain ⟨x,hx,h⟩ := exists_ne_zero_mem_ringOfIntegers_lt K lt
  have xn : (x:K) ≠ 0 := by simpa
  refine ⟨x, xn, x.property, fun v ↦ (Real.log_le_iff_le_exp (v.abs.pos xn)).mpr ?_⟩
  change ‖algebraMap K v.Completion (x:K)‖ ≤ _
  rw [v.norm_eq]
  simpa only [f, Equiv.symm_apply_apply] using! (h (e v)).le

lemma multiplier (s : Finset (FPlace K)) :
    ∃ C : ℝ, ∀ (a : FPlace K → ℝ) (b : IPlace K → ℝ),
      C < (∑ v ∈ s, wf v * a v) + arch b →
      ∃ x : K, x ≠ 0 ∧ (∀ v ∈ s, v.abs x ≤ Real.exp (a v)) ∧
        (∀ v ∉ s, v.abs x ≤ 1) ∧ logs x ≤ b := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨C,h⟩ := round_arch K
    refine ⟨C,fun _ b hb ↦ ?_⟩
    obtain ⟨x,hx,xi,g⟩ := h b (by simpa using hb)
    exact ⟨x,hx,by simp,fun v _ ↦ (integral_finite _).mp xi v,g⟩
  | @insert v s hv ih =>
    obtain ⟨C,h⟩ := ih
    obtain ⟨D,g⟩ := round_finite v
    refine ⟨C+D,fun a b hb ↦ ?_⟩
    rw [Finset.sum_insert hv] at hb
    obtain ⟨x,hx,p,ex,gx⟩ := g (a v)
    obtain ⟨y,hy,ey,fy,gy⟩ := h a (b-logs x) (by rw [map_sub]; linarith)
    refine ⟨x*y,mul_ne_zero hx hy,fun w hw ↦ ?_, fun w hw ↦ ?_, ?_⟩
    · rw [map_mul]
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact (mul_le_of_le_one_right (w.abs.nonneg _) (fy w hv)).trans
          ((Real.log_le_iff_le_exp (w.abs.pos hx)).mp ex)
      · rw [p w (ne_of_mem_of_not_mem hw hv), one_mul]
        exact ey w hw
    · simp only [Finset.mem_insert, not_or] at hw
      rw [map_mul, p w hw.1, one_mul]
      exact fy w hw.2
    · rw [logs_mul hx hy, add_comm]
      exact le_sub_iff_add_le.mp gy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
