module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Spindle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim

/-!
# Gauss and Manin

Nonvanishing of a twisted central value is Galois-stable:
after projection to the appropriate sign line,
all Manin symbols are rational multiples of a common period;
on Fourier coefficients Galois acts compatibly up to unit scalar.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Filter Modular Modular.Auto UpperHalfPlane
open scoped Topology Real ComplexConjugate MatrixGroups OnePoint

variable (E : EC ℚ)

/-- Sign projection, doubled. -/
def lace (ε : ℤ) (u : ℚ) : ℂ :=
  E.bob u + ε * E.bob (-u : ℚ)

theorem lace_conj {ε : ℤ} (h : ε^2 = 1) (u : ℚ) :
    conj (E.lace ε u) = ε * E.lace ε u := by
  rw [lace, bob_reflect, map_add, map_mul, map_intCast, starRingEnd_self_apply]
  have h' : (ε:ℂ)^2 = 1 := by exact_mod_cast h
  linear_combination -conj (E.bob u) * h'

private theorem lattice_rat {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (x y : L) (hy : (y:V) ≠ 0) (r : ℝ) (hr : r • (y:V) = x) :
    ∃ q : ℚ, (q:ℝ) = r := by
  let b := Module.Free.chooseBasis ℤ L
  obtain ⟨i,hi⟩ : ∃ i, b.coord i y ≠ 0 := by
    by_contra! h
    have : y = 0 := b.repr.injective (by ext i; simpa using h i)
    exact hy (by rw [this]; rfl)
  let f := (Algebra.linearMap ℤ ℝ).comp (b.coord i)
  let g := (Arch.lattice_isBaseChange L).lift f
  have e (v:L) : g (v:V) = b.coord i v :=
    LinearMap.congr_fun ((Arch.lattice_isBaseChange L).lift_comp f) v
  refine ⟨b.coord i x / (b.coord i y : ℚ), ?_⟩
  push_cast
  rw [div_eq_iff (by exact_mod_cast hi), ← e, ← e, ← hr, map_smul, smul_eq_mul]

/-- Two periods of the same sign are rational multiples. -/
theorem bob_period_ratio {a b : ℂ} {v : E.LieOver ℂ} {ε : ℂ} (he : ε ≠ 0)
    (ha : a • v ∈ E.betti) (hb : b • v ∈ E.betti)
    (sa : conj a = ε * a) (sb : conj b = ε * b)
    (hv : v ≠ 0) (h : b ≠ 0) :
    ∃ q : ℚ, a = q * b := by
  have hr : ((a/b).re:ℂ) = a/b :=
    Complex.conj_eq_iff_re.mp (by rw [map_div₀, sa, sb, mul_div_mul_left _ _ he])
  have e : (a/b).re • (b • v) = a • v := by
    rw [←Complex.coe_smul, hr, smul_smul, div_mul_cancel₀ _ h]
  obtain ⟨q,hq⟩ := lattice_rat E.betti ⟨_,ha⟩ ⟨_,hb⟩ (smul_ne_zero h hv) _ e
  refine ⟨q, ?_⟩
  rw [←hq, Complex.ofReal_ratCast] at hr
  rw [hr, div_mul_cancel₀ _ h]

theorem lace_period {ε : ℤ} (h : ε^2 = 1) :
    ∃ Ω : ℂ, Ω ≠ 0 ∧ ∀ u, ∃ q : ℚ, E.lace ε u = q * Ω := by
  by_cases hu : ∃ u, E.lace ε u ≠ 0
  · obtain ⟨u,hu⟩ := hu
    obtain ⟨v,hv,hper⟩ := E.spindle
    have hper' (x : ℚ) : E.lace ε x • E.lieExtend ℂ v ∈ E.betti := by
      rw [lace, add_smul, mul_smul, Int.cast_smul_eq_zsmul]
      exact E.betti.add_mem (hper _) (E.betti.smul_mem _ (hper _))
    have he : (ε:ℂ) ≠ 0 := by
      exact_mod_cast show ε ≠ 0 by rintro rfl; simp at h
    refine ⟨_,hu,fun x => E.bob_period_ratio he (hper' x) (hper' u)
      (E.lace_conj h _) (E.lace_conj h _) ?_ hu⟩
    exact fun hh => hv (E.lieExtend_injective ℂ (hh.trans (map_zero _).symm))
  · push Not at hu
    exact ⟨1, one_ne_zero, fun x => ⟨0, by simp [hu]⟩⟩

variable {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)

theorem swipe_mul (u : (ZMod d)ˣ) (x : ZMod d) :
    χ u * swipe χ (u.val * x) = swipe χ x := by
  rw [swipe, swipe, ← mul_div_assoc, ZMod.dft_apply, ZMod.dft_apply, Finset.mul_sum]
  refine congrArg (· / (d:ℂ))
    (Fintype.sum_equiv u.mulLeft _ _ fun y => ?_)
  simp only [Units.mulLeft_apply, map_mul, smul_eq_mul]
  ring_nf

theorem bob_val (z : ℤ) (x : ZMod d) (h : (z : ZMod d) = x) :
    E.bob (x.val/d : ℚ) = E.bob (z/d : ℚ) := by
  have hd := NeZero.ne d
  obtain ⟨k,hk⟩ : (d : ℤ) ∣ x.val - z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [h])
  rw [show (x.val/d : ℚ) = z/d + k by
    rw [←sub_eq_iff_eq_add', ←sub_div, div_eq_iff (by exact_mod_cast hd), mul_comm]
    exact_mod_cast hk, E.bob_period]

theorem hue_lace {ε : ℤ} (h : χ (-1) = ε) :
    2 * E.hue χ 1 = ∑ x : ZMod d, swipe χ x * E.lace ε (x.val/d) := by
  rw [two_mul, hue_one_formula]
  simp only [lace, mul_add, Finset.sum_add_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
  have hsw := swipe_mul χ (-1) x
  simp [h] at hsw
  have hb := E.bob_val (-((-x).val : ℤ)) x (by simp)
  rw [Equiv.neg_apply, ←hsw, hb]
  push_cast
  ring_nf

variable {χ}

theorem gal_swipe (σ : ℂ →+* ℂ) {χ' : DirichletCharacter ℂ d}
    (h : ∀ x, σ (χ x) = χ' x) :
    ∃ c : ℂ, ∀ x, c * σ (swipe χ x) = swipe χ' x := by
  have ee : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod d)) d := by
    rw [←Int.cast_one, ZMod.stdAddChar_coe]
    simpa using Complex.isPrimitiveRoot_exp d (NeZero.ne d)
  obtain ⟨i,-,hi,he⟩ := ee.isPrimitiveRoot_iff.mp (ee.map_of_injective σ.injective)
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime i d).mpr hi
  have hσ (x : ZMod d) : σ (ZMod.stdAddChar x) = ZMod.stdAddChar (u.val * x) := by
    rw [show x = x.val • 1 by simp, AddChar.map_nsmul_eq_pow, map_pow, ←he]
    rw [←pow_mul, ←AddChar.map_nsmul_eq_pow, hu]
    simp
  refine ⟨χ' u, fun x => ?_⟩
  have eq : σ (swipe χ x) = swipe χ' (u.val * x) := by
    simp [swipe, ZMod.dft_apply, h, hσ, mul_left_comm]
  rw [eq, swipe_mul]

theorem hue_eq_zero (σ : ℂ →+* ℂ) {χ χ' : DirichletCharacter ℂ d}
    (h : ∀ x, σ (χ x) = χ' x) (h0 : E.hue χ 1 = 0) :
    E.hue χ' 1 = 0 := by
  obtain ⟨c,hc⟩ := gal_swipe σ h
  obtain ⟨ε,he,heχ⟩ : ∃ ε : ℤ, ε^2 = 1 ∧ χ (-1) = ε := by
    rcases sq_eq_one_iff.mp (show (χ (-1))^2 = 1 by rw [←map_pow]; simp) with t | t
    · exact ⟨1, by norm_num, by simp [t]⟩
    · exact ⟨-1, by norm_num, by simp [t]⟩
  have heχ' : χ' (-1) = ε := by rw [←h, heχ, map_intCast]
  obtain ⟨Ω,hΩ,hper⟩ := E.lace_period he
  choose q hq using hper
  rw [←mul_right_inj' (show (2:ℂ) ≠ 0 by norm_num), E.hue_lace χ heχ] at h0
  simp only [hq, ←mul_assoc, ←Finset.sum_mul, mul_zero] at h0
  have hσ := congrArg (fun x => c * σ x) ((mul_eq_zero.mp h0).resolve_right hΩ)
  simp only [map_sum, map_mul, map_ratCast, map_zero, mul_zero, Finset.mul_sum,
    ←mul_assoc, hc] at hσ
  rw [←mul_right_inj' (show (2:ℂ) ≠ 0 by norm_num), E.hue_lace χ' heχ']
  simp only [hq, ←mul_assoc, ←Finset.sum_mul, mul_zero, hσ, zero_mul]

theorem swipe_nonunit (h : χ.IsPrimitive) (x : ZMod d) (hx : ¬IsUnit x) :
    swipe χ x = 0 := by
  rw [swipe, h.fourierTransform_eq_inv_mul_gaussSum, MulChar.map_nonunit _ (by simpa)]
  simp

/-- Nontriviality along a fiber. -/
theorem lace_jump (h : χ.IsPrimitive) (hne : E.hue χ 1 ≠ 0)
    {ε : ℤ} (he : χ (-1) = ε) {m : ℕ} (hm : m ∣ d) (hlt : m < d) :
    ∃ x k : ZMod d, IsUnit x ∧ E.lace ε ((x + k * m).val/d) ≠ E.lace ε (x.val/d) := by
  by_contra! bad
  have : χ.FactorsThrough m := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hm]
    intro u hu
    rw [MonoidHom.mem_ker] at *
    ext
    change χ u = 1
    have hu' : ZMod.castHom hm (ZMod m) u.val = 1 := congrArg Units.val hu
    obtain ⟨k,hk⟩ : (m:ZMod d) ∣ u.val - 1 := by
      have ee : ZMod.castHom hm (ZMod m) (u.val - 1) = 0 := by rw [map_sub, map_one, hu', sub_self]
      generalize u.val - 1 = y at *
      obtain ⟨y,rfl⟩ := ZMod.intCast_surjective y
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at ee
      obtain ⟨k,rfl⟩ := ee
      exact ⟨k, by simp⟩
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hne)
    rw [one_mul, E.hue_lace χ he, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv u.mulLeft _ _ fun x => ?_
    rw [Units.mulLeft_apply, ← mul_assoc, swipe_mul]
    by_cases hx : IsUnit x
    · dsimp only
      rw [show u.val*x = x + (k*x)*m by rw [sub_eq_iff_eq_add.mp hk]; ring, bad _ _ hx]
    · rw [swipe_nonunit h _ hx, zero_mul, zero_mul]
  have : χ.conductor ≤ m := Nat.sInf_le (show m ∈ χ.conductorSet from this)
  change χ.conductor = d at h
  exact hlt.not_ge (h ▸ this)

open Nat (Primes)

theorem twS_eq_hue {S : Finset Primes} {u : Primes → ℂ}
    (χ : DirichletCharacter ℂ d)
    (hm : ∀ q : Primes, χ q.val = if q ∈ S then 0 else u q) :
    E.twS S u = E.hue χ 1 :=
  E.twS_eq χ hm _ (fun _ _ => (E.differentiable_hue χ).analyticAt _) (fun _ => E.hasSum_hue χ)

theorem twS_empty_bob : E.twS ∅ (fun _ => 1) = E.bob (0:ℚ) := by
  have e (x : ZMod 1) : (1 : DirichletCharacter ℂ 1) x = 1 := by
    rw [show x = 1 from Subsingleton.elim .., map_one]
  rw [E.twS_eq_hue (d:=1) 1 (by simp [e]), hue_one_formula]
  rw [Fintype.sum_subsingleton _ 0, swipe, ZMod.dft_apply, Fintype.sum_subsingleton _ 0]
  simp [e]

theorem twS_period (f : E.Lie →ₗ[ℚ] ℚ) (y : E.LieOver ℂ)
    (hy : y ∈ E.betti) (Ω : ℂ) (hp : E.lieDualOver ℂ f y = Ω)
    (hr : conj Ω = Ω) (hn : Ω ≠ 0) :
    ∃ q : ℚ, E.twS ∅ (fun _ => 1) = q * Ω := by
  obtain ⟨v,hv,h⟩ := E.spindle
  have hv' : E.lieExtend ℂ v ≠ 0 := fun e => hv (E.lieExtend_injective ℂ
    (e.trans (map_zero _).symm))
  have hd : Module.finrank ℂ (E.LieOver ℂ) = 1 := by
    rw [GS.finrank_lieOver_eq]
    exact E.dim_eq_one
  obtain ⟨b,rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hv').mp hd y
  rw [map_smul, E.lieDualOver_lieExtend, smul_eq_mul, eq_ratCast] at hp
  subst Ω
  have ⟨hb,hf⟩ := mul_ne_zero_iff.mp hn
  rw [map_mul, map_ratCast] at hr
  obtain ⟨q,hq⟩ := E.bob_period_ratio (ε:=1) one_ne_zero (h (0:ℚ)) hy
    (by rw [one_mul]; simpa using (E.bob_reflect 0).symm)
    (by rw [one_mul]; exact mul_right_cancel₀ hf hr) hv' hb
  refine ⟨q / f v, ?_⟩
  rw [E.twS_empty_bob, hq, Rat.cast_div]
  field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
