module

public import OAI.ArithmeticGeometry.Langlands.FF.Witt
import OAI.ArithmeticGeometry.Langlands.FF.Build.Xi
public import OAI.ArithmeticGeometry.Langlands.FF.Scalar
import OAI.ArithmeticGeometry.Langlands.FF.B.WittMaps
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.Witt.Adic
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Eigenfunction of degree 1/n at θ

We seek a nonzero y with φⁿ(y) = p y and θ y = 0. First solve φⁿ(x) = ξx
directly in the Witt ring, by solving modulo p. Then correct by an infinite
product starting with the factor ξ/p, so y vanishes at θ.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Build

open NumberTheory.Langlands

open Filter Topology
open B


variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private lemma surjective_mod_p {R : Type} [CommRing R]
    [IsAdicComplete (Ideal.span {(p : R)}) R]
    (f : R →+ R) (h : ∀ b, ∃ x, (p : R) ∣ f x - b) : Function.Surjective f := by
  have : IsAdicComplete (Ideal.span {(p : ℤ)}) R := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := R), Ideal.map_span,
      Set.image_singleton, map_natCast]
    infer_instance
  apply surjective_of_mkQ_comp_surjective (I := Ideal.span {(p : ℤ)})
    (f := f.toIntLinearMap)
  intro b
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨x, y, e⟩ := h b
  refine ⟨x, (Submodule.Quotient.eq _).mpr ?_⟩
  change f x - b ∈ _
  rw [e, show (p:R)*y = (p:ℤ) • y by simp]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial

variable {F : Type} [NormedField F] [IsUltrametricDist F]

private lemma integral_of_eq (a b : unitBall F) {q : ℕ} (hq : 1 < q)
    (x : F) (h : x^q = a.val*x + b.val) : ‖x‖ ≤ 1 := by
  by_contra! hx
  have lt : ‖x‖ < ‖x^q‖ := by
    rw [norm_pow]
    simpa using pow_lt_pow_right₀ hx hq
  rw [h] at lt
  exact lt.not_ge ((IsUltrametricDist.norm_add_le_max ..).trans <| max_le
    (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) a.property)
    (le_trans b.property hx.le))

variable [IsAlgClosed F]

open Polynomial in
private lemma root_ball (a b : unitBall F) {q : ℕ} (hq : 1 < q) :
    ∃ x, x^q - a*x = b := by
  obtain ⟨x,h⟩ := IsAlgClosed.exists_root (X^q - (C a.val * X + C b.val)) (by
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    · exact_mod_cast show q ≠ 0 by omega
    · rw [degree_X_pow]
      exact lt_of_le_of_lt (degree_add_le ..) <| max_lt
        (lt_of_le_of_lt (degree_C_mul_X_le _) (by exact_mod_cast hq))
        (degree_C_le.trans_lt (by exact_mod_cast show 0 < q by omega)))
  simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_add, eval_mul, eval_C,
    sub_eq_zero] at h
  refine ⟨⟨x, integral_of_eq a b hq x h⟩, Subtype.ext ?_⟩
  change x^q - a.val*x = b.val
  rw [h]
  abel

private lemma root_ball_ne (a : unitBall F) (ha : a ≠ 0) {q : ℕ} (hq : 1 < q) :
    ∃ x, x ≠ 0 ∧ x^q = a*x := by
  obtain ⟨x,h⟩ := IsAlgClosed.exists_pow_nat_eq a.val (show 0 < q-1 by omega)
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h
    exact ha (Subtype.ext h.symm)
  have h' : x^q = a.val*x := by rw [← h, ← pow_succ]; congr 1; omega
  exact ⟨⟨x, integral_of_eq a 0 hq x (by simpa)⟩,
    fun e => hx (congrArg Subtype.val e), Subtype.ext h'⟩

open _root_.WittVector


private lemma fractional_aux [CharP F p] [PerfectRing F p]
    (ξ : WittVector p (unitBall F)) (hξ : constantCoeff ξ ≠ 0)
    (n : ℕ) (hn : 0 < n) :
    ∃ x, x ≠ 0 ∧ (Witt.frob ^ n) x = ξ * x := by
  have cc (y : WittVector p (unitBall F)) (k : ℕ) :
      constantCoeff ((Witt.frob ^ k) y) = constantCoeff y ^ (p ^ k) := by
    induction k with
    | zero => rw [pow_zero, pow_zero, pow_one]; rfl
    | succ k ih =>
      rw [pow_succ', pow_succ, pow_mul, ← ih]
      exact Witt.coeff_frob _ _
  have ct (x : unitBall F) : constantCoeff (teichmuller p x) = x := rfl
  have hq : 1 < p ^ n := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'
  let f : WittVector p (unitBall F) →+ WittVector p (unitBall F) :=
    { toFun := fun x => (Witt.frob ^ n) x - ξ*x
      map_zero' := by simp
      map_add' := by intros; rw [map_add, mul_add]; abel }
  have eq x : constantCoeff (f (teichmuller p x)) = x ^ (p ^ n) - constantCoeff ξ * x := by
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [map_sub, map_mul, cc, ct]
  have surj : Function.Surjective f := by
    apply surjective_mod_p (p := p)
    intro b
    obtain ⟨x,h⟩ := root_ball (constantCoeff ξ) (constantCoeff b) hq
    exact ⟨teichmuller p x, by rw [Witt.p_dvd, map_sub, eq, h, sub_self]⟩

  obtain ⟨x,hx,h⟩ := root_ball_ne (constantCoeff ξ) hξ hq
  have : (p : WittVector p (unitBall F)) ∣ f (teichmuller p x) := by
    rw [Witt.p_dvd, eq, h, sub_self]
  obtain ⟨b,hb⟩ := this
  obtain ⟨y,rfl⟩ := surj b
  refine ⟨teichmuller p x - p • y, ?_, sub_eq_zero.mp ?_⟩
  · intro e
    have := congrArg constantCoeff e
    rw [nsmul_eq_mul, map_sub, map_mul, map_natCast, map_zero, ct, CharP.cast_eq_zero,
      zero_mul, sub_zero] at this
    contradiction
  · change f _ = 0
    rw [map_sub, map_nsmul, nsmul_eq_mul, hb, sub_self]


variable [Theory]

omit [IsAlgClosed F] in
private lemma product_limit [CharP F p] [PerfectRing F p]
    (u a : ℕ → B p F .allPlus) (hu : ∀ k, u k ≠ 0)
    (e : ∀ k, u (k+1) = a k * u k) (h : Tendsto a atTop (𝓝 1)) :
    ∃ y, y ≠ 0 ∧ Tendsto u atTop (𝓝 y) := by
  have g (s : ℝ) (hs : s ∈ Region.allPlus) :
      ∃ c > 0, Tendsto (fun k => gauss s (u k)) atTop (𝓝 c) := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp
      (((B.tendsto_iff _).mp h s hs).eventually (gt_mem_nhds zero_lt_one))
    refine ⟨gauss s (u m), gauss_pos _ (hu m), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop m] with k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [e, gauss_mul, gauss_eq_of_sub_lt (a k) 1 (by rw [gauss_one]; exact hm k hk),
        gauss_one, one_mul]
      exact ih
  have hz : Summable (fun k => u (k+1) - u k) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      Nat.cofinite_eq_atTop, B.tendsto_zero_iff]
    intro s hs
    obtain ⟨c, -, hc⟩ := g s hs
    simpa only [e, ← sub_one_mul, gauss_mul, zero_mul] using
      (((B.tendsto_iff _).mp h s hs).mul hc)

  obtain ⟨y,hy⟩ := hz
  have ht : Tendsto u atTop (𝓝 (y + u 0)) := by
    simpa only [Finset.sum_range_sub, sub_add_cancel] using hy.tendsto_sum_nat.add_const (u 0)
  refine ⟨_, fun h0 => ?_, ht⟩
  obtain ⟨c,hc,hc'⟩ := g 1 (Region.mem_allPlus.mpr one_pos)
  have := tendsto_nhds_unique hc' (((continuous_gauss 1).tendsto _).comp ht)
  rw [h0, gauss_zero] at this
  exact hc.ne' this


variable {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedAlgebra (Cp p) C] [Perfectoid p C]

local notation "B'" => Bt p C Region.allPlus
local notation "φ" => frob p (Tilt p C)
local notation "ξ'" => (-xiP p C Region.allPlus)

omit [Perfectoid p C] in
private lemma exists_pre [WittData] (n : ℕ) (hn : 0 < n) :
    ∃ x : B', x ≠ 0 ∧ (φ ^ n) x = ξ' * x := by
  let a : unitBall (Tilt p C) := ⟨pFlat p C, pFlat_le⟩
  let ξ : Ainf p C := p - teichmuller p a
  have hξ : constantCoeff ξ ≠ 0 := by
    unfold ξ
    rw [map_sub, map_natCast, CharP.cast_eq_zero, sub_ne_zero]
    change 0 ≠ a
    have : 0 < ‖a.val‖ := (norm_pFlat (p := p) (A := C)).symm ▸ inv_pos_p p
    exact fun e => (norm_pos_iff.mp this) (congrArg Subtype.val e.symm)
  obtain ⟨x,hx,h⟩ := fractional_aux ξ hξ n hn
  refine ⟨ofWitt p _ _ x, (map_ne_zero_iff _ ofWitt_injective).mpr hx, ?_⟩
  rw [← zpow_natCast, frob_zpow_apply, phi_ofWitt, zpow_natCast, h, map_mul, xiP,
    neg_sub]
  unfold ξ
  rw [map_sub, map_natCast, ofWitt_teichmuller]

omit [Perfectoid p C] [IsAlgClosed C] in
private lemma xi_limit (n : ℕ) (hn : 0 < n) :
    Tendsto (fun k : ℕ => (φ ^ (n*k)) ξ') atTop (𝓝 (p : B')) := by
  simp only [xiP, neg_sub, map_sub, map_natCast]
  nth_rw 2 [← sub_zero (p : B')]
  refine tendsto_const_nhds.sub (B.tendsto_zero_iff.mpr fun s hs => ?_)
  have hs' := Region.mem_allPlus.mp hs
  have eq (k : ℕ) :
      gauss s ((φ ^ (n*k)) (teich p .allPlus (pFlat p C))) =
        (p : ℝ)⁻¹ ^ (s * ((p : ℝ)^n)^k) := by
    rw [← zpow_natCast, gauss_frob_zpow hs', zpow_natCast, gauss_pFlat, pow_mul]
    exact Region.mem_allPlus.mpr (mul_pos hs' (pow_pos (p_pos p) _))
  simp_rw [eq]
  exact (tendsto_rpow_atTop_of_base_lt_one _
    (lt_trans (by norm_num) (inv_pos_p p)) (inv_lt_one_p p)).comp
    (Tendsto.const_mul_atTop hs' (tendsto_pow_atTop_atTop_of_one_lt
      (one_lt_pow₀ (one_lt_p p) hn.ne')))

theorem fraction [Theta] [WittData] (n : ℕ) (hn : 0 < n) :
    ∃ x : B', x ≠ 0 ∧ (φ ^ n) x = p * x ∧
      theta p C (res p _ (Region.le_allPlus _) x) = 0 := by
  obtain ⟨x,hx,h⟩ := exists_pre (p := p) (C := C) n hn
  let q := algebraMap ℚ_[p] B' (p : ℚ_[p])⁻¹

  have pq : q * p = 1 := by
    unfold q
    rw [← map_natCast (algebraMap ℚ_[p] B'), ← map_mul, inv_mul_cancel₀, map_one]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hq : q ≠ 0 := left_ne_zero_of_mul (pq.symm ▸ one_ne_zero)
  let u (k : ℕ) := q^k * (φ ^ (n*k)) x
  let a (k : ℕ) := q * (φ ^ (n*k)) ξ'
  have hu k : u k ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) ((map_ne_zero_iff _ (φ ^ (n*k)).injective).mpr hx)
  have e k : u (k+1) = a k * u k := by
    unfold u a
    rw [pow_succ, mul_add, mul_one, pow_add, AlgEquiv.mul_apply, h, map_mul]
    ring
  obtain ⟨y,hy,hlim⟩ := product_limit u a hu e
    (pq ▸ tendsto_const_nhds.mul (xi_limit n hn))
  refine ⟨y,hy,?_,?_⟩
  · have hc : Continuous ⇑(φ ^ n) := by
      rw [← zpow_natCast, show ⇑(φ ^ (n : ℤ)) = _ from funext (frob_zpow_apply _)]
      exact continuous_phi
    apply tendsto_nhds_unique_of_eventuallyEq
      (((hc.tendsto y).comp hlim))
      (tendsto_const_nhds.mul (hlim.comp (tendsto_add_atTop_nat 1)))
    refine Eventually.of_forall fun k => ?_
    change (φ ^ n) (u k) = p * u (k+1)
    have fq : (φ ^ n) q = q := AlgEquiv.commutes _ _
    unfold u

    rw [map_mul, map_pow, fq, ← AlgEquiv.mul_apply, ← pow_add, pow_succ',
      add_comm n, mul_add, mul_one, ← mul_assoc, ← mul_assoc,
      mul_comm (p : B') q, pq, one_mul]
  · let f := (theta p C).comp (res p _ (Region.le_allPlus _))
    have hc : Continuous f := continuous_theta.comp continuous_res
    change f y = 0
    refine tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto _).comp hlim)
      tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    change f (u k) = 0
    induction k, hk using Nat.le_induction with
    | base =>
      have hf : f ξ' = 0 := by
        change theta p C (res p _ _ ξ') = _
        rw [map_neg, res_xiP, map_neg]
        simp [xiP]
      unfold u
      rw [mul_one, h, map_mul, map_mul, hf, zero_mul, mul_zero]
    | succ k _ ih => rw [e, map_mul, ih, mul_zero]

end OAI.ArithmeticGeometry.Langlands.FF.Build
