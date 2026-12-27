module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Minimal equations

* Variable-change criterion for local minimality, transport through
  ring isomorphisms.
* Elementary global existence by fixing one prime at a time.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open WeierstrassCurve
open IsDiscreteValuationRing
open IsDedekindDomain.HeightOneSpectrum

section Local
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve K)

/-- A minimal equation among the integral ones is characterized by
integrality of 1/u(c) for each variable change c still giving an
integral equation. -/
lemma minimal_iff [W.IsElliptic] : W.IsMinimal R ↔
    W.IsIntegral R ∧
      ∀ c : VariableChange K, (c • W).IsIntegral R →
        (↑c.u : K)⁻¹ ∈ (algebraMap R K).range := by
  rw [isMinimal_iff, MaximalFor]
  simp only [one_smul]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hc
  rw [show ∀ {α : Type} [LinearOrder α] (x y : α), (x ≤ y → y ≤ x) ↔ y ≤ x from
    fun x y => ⟨fun h => (le_total x y).elim h id, fun h _ => h⟩]
  change (valuation_Δ_aux R (c • W)).val ≤ (valuation_Δ_aux R W).val ↔ _
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ]
  rw [map_mul, map_pow, Units.val_inv_eq_inv_val]
  have hv : 0 < valuation K (maximalIdeal R) W.Δ :=
    pos_iff_ne_zero.mpr <| (map_ne_zero _).mpr W.isUnit_Δ.ne_zero
  rw [show ∀ x, x * valuation K (maximalIdeal R) W.Δ ≤ valuation K (maximalIdeal R) W.Δ ↔
      x ≤ 1 from fun x => by simpa using mul_le_mul_iff_of_pos_right hv (b := x) (c := 1),
    pow_le_one_iff_of_nonneg zero_le (by decide)]
  exact ⟨fun h => exists_lift_of_le_one h, fun ⟨r,e⟩ => e ▸ valuation_le_one _ _⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma integral_change
    (h : W.IsIntegral R) (d : VariableChange R) :
    ((d.map (algebraMap R K)) • W).IsIntegral R := by
  obtain ⟨V,rfl⟩ := h.integral
  exact ⟨d • V, V.map_variableChange ..⟩

lemma minimal_change [W.IsElliptic]
    (h : W.IsMinimal R)
    {d : VariableChange K} (hd : ∃ c : VariableChange R, c.map (algebraMap R K) = d) :
    (d • W).IsMinimal R := by
  obtain ⟨c,rfl⟩ := hd
  rw [minimal_iff] at *
  refine ⟨integral_change R W h.1 _, ?_⟩
  intro z hz
  let i := algebraMap R K
  let u : K := i c.u
  have hz' : ((z.u:K)*u)⁻¹ ∈ i.range := h.2 (z * c.map i) (by rwa [mul_smul])
  have e : (z.u:K)⁻¹ = ((z.u:K)*u)⁻¹ * u := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ ((c.u.isUnit.map i).ne_zero), mul_one]
  rw [e]
  exact i.range.mul_mem hz' ⟨_,rfl⟩

variable {R}
variable {R' : Type} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
variable {K' : Type} [Field K'] [Algebra R' K'] [IsFractionRing R' K']
variable (i : R ≃+* R') (j : K ≃+* K')
    (hij : ∀ x, j (algebraMap R K x) = algebraMap R' K' (i x))
include hij

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]
  [IsDomain R'] [IsDiscreteValuationRing R'] [IsFractionRing R' K'] in
lemma integral_map (h : W.IsIntegral R) :
    (W.map (j : K →+* K')).IsIntegral R' := by
  obtain ⟨V, rfl⟩ := h.integral
  have hh : (j : K →+* K').comp (algebraMap R K) = (algebraMap R' K').comp i :=
    RingHom.ext hij
  exact ⟨V.map i, congrArg V.map hh⟩

lemma minimal_map [W.IsElliptic] (h : W.IsMinimal R) :
    (W.map (j : K →+* K')).IsMinimal R' := by
  rw [minimal_iff] at h ⊢
  refine ⟨integral_map W i j hij h.1, ?_⟩
  intro c hc
  have hi (x : R') :
      j.symm (algebraMap R' K' x) = algebraMap R K (i.symm x) := by
    apply j.injective
    rw [j.apply_symm_apply, hij, i.apply_symm_apply]
  have hc' := integral_map _ i.symm j.symm hi hc
  have e : (W.map j).map (j.symm : K' →+* K) = W :=
    congrArg W.map (show (j.symm : K' →+* K).comp j = RingHom.id _ from
      RingHom.ext j.symm_apply_apply)
  rw [← map_variableChange, e] at hc'
  obtain ⟨d,hd⟩ := h.2 _ hc'
  refine ⟨i d, ?_⟩
  rw [← hij, hd, map_inv₀]
  exact congrArg Inv.inv (j.apply_symm_apply c.u)

end Local

/-! ## Global -/

open Filter
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

variable (p : Nat.Primes)

private lemma away {p q : Nat.Primes} (h : q ≠ p) : ‖(p.val : ℚ_[q])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes q.prop p.prop).mpr
    (fun e => h (Subtype.ext e)))

/-- Right-translate any invertible affine function to an integral value,
using an input integral at the other primes. -/
private lemma approx (a b : ℚ_[p]) (ha : a ≠ 0) :
    ∃ r : ℚ, (∀ q : Nat.Primes, q ≠ p → ‖(r : ℚ_[q])‖ ≤ 1) ∧
        ‖(r : ℚ_[p]) * a + b‖ ≤ 1 := by
  let x := -b/a
  have h : Tendsto (fun n : ℕ => x * (p.val : ℚ_[p]) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).const_mul x
  obtain ⟨n, hn⟩ := (h.norm.eventually_le_const (by simp : ‖(0 : ℚ_[p])‖ < 1)).exists
  let y : ℤ_[p] := ⟨x * (p.val : ℚ_[p]) ^ n, hn⟩
  let f (z : ℤ_[p]) : ℚ_[p] := (z : ℚ_[p]) / (p.val : ℚ_[p]) ^ n * a + b
  have fy : f y = 0 := by
    have hp : (p.val : ℚ_[p]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    dsimp [f,y,x]
    field_simp; ring
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨n', hz⟩ := PadicInt.denseRange_intCast.exists_mem_open
    (isOpen_lt hc.norm continuous_const) ⟨y, show ‖f y‖ < 1 by simp [fy]⟩
  change ‖f ↑n'‖ < 1 at hz
  refine ⟨(n' : ℚ) / p.val ^ n, ?_, ?_⟩
  · intro q hq
    push_cast
    rw [norm_div, norm_pow, away hq, one_pow, div_one]
    exact Padic.norm_int_le_one _
  · push_cast
    simpa [f] using hz.le

private lemma change_lift (c : VariableChange ℚ_[p]) (hu : ‖(c.u : ℚ_[p])‖ = 1)
    (hr : ‖c.r‖ ≤ 1) (hs : ‖c.s‖ ≤ 1) (ht : ‖c.t‖ ≤ 1) :
    ∃ d : VariableChange ℤ_[p], d.map (algebraMap ℤ_[p] ℚ_[p]) = c := by
  have hui : ‖(↑c.u⁻¹ : ℚ_[p])‖ ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]
  let u : ℤ_[p]ˣ :=
    ⟨⟨_,hu.le⟩, ⟨_,hui⟩, Subtype.ext c.u.mul_inv, Subtype.ext c.u.inv_mul⟩
  exact ⟨⟨u, ⟨_,hr⟩, ⟨_,hs⟩, ⟨_,ht⟩⟩, rfl⟩

private def MinimalAt (W : WeierstrassCurve ℚ) :=
  (W.baseChange ℚ_[p]).IsMinimal ℤ_[p]

private lemma fix (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ c : VariableChange ℚ, MinimalAt p (c • W) ∧
      ∀ q : Nat.Primes, q ≠ p → MinimalAt q W → MinimalAt q (c • W) := by
  let i (q : Nat.Primes) := algebraMap ℚ ℚ_[q]
  obtain ⟨c,hc⟩ := exists_isMinimal ℤ_[p] (W.map (i p))
  let d := c⁻¹
  let u : ℚ_[p] := d.u
  let e := Padic.valuation u
  let U : ℚˣ := Units.mk0 ((p.val : ℚ) ^ (-e))
    (zpow_ne_zero _ (by exact_mod_cast p.prop.ne_zero))
  have hu : u ≠ 0 := d.u.ne_zero
  obtain ⟨r,R,hr⟩ := approx p (u^2) d.r (pow_ne_zero _ hu)
  obtain ⟨s,S,hs⟩ := approx p u d.s hu
  obtain ⟨t,T,ht⟩ := approx p (u^3) ((r : ℚ_[p]) * d.s * u^2 + d.t) (pow_ne_zero _ hu)

  let b : VariableChange ℚ := ⟨U,r,s,t⟩
  suffices hb :
      ((b.map (i p) * d) • (c • W.map (i p))).IsMinimal ℤ_[p] by
    refine ⟨b, ?_, ?_⟩
    · rw [← mul_smul, inv_mul_cancel_right, map_variableChange] at hb
      exact hb
    · intro q hq h
      change ((b • W).map (i q)).IsMinimal ℤ_[q]
      rw [← map_variableChange]
      refine minimal_change _ (W.map (i q)) h (change_lift _ _ ?_ (R _ hq) (S _ hq) (T _ hq))
      change ‖i q ((p.val : ℚ) ^ (-e))‖ = 1
      rw [map_zpow₀, map_natCast, norm_zpow, away hq, one_zpow]
  refine minimal_change _ _ hc (change_lift _ _ ?_ hr ?_ ?_)
  · change ‖i p ((p.val : ℚ) ^ (-e)) * u‖ = 1
    rw [norm_mul, map_zpow₀, map_natCast, Padic.norm_p_zpow, neg_neg,
      Padic.norm_eq_zpow_neg_valuation hu, zpow_neg]
    exact mul_inv_cancel₀ (zpow_ne_zero _ (by exact_mod_cast p.prop.ne_zero))
  · rwa [mul_comm] at hs
  · rwa [← add_assoc] at ht

private lemma eventually_int (x : ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, ‖(x : ℚ_[p])‖ ≤ 1 := by
  refine (show ∀ᶠ p : Nat.Primes in cofinite, x.den < p.val from ?_).mono
    (fun _ h => Padic.norm_rat_le_one fun d => h.not_ge (Nat.le_of_dvd x.den_pos d))
  rw [eventually_cofinite]
  simp only [not_lt]
  exact (Set.finite_Iic x.den).preimage Subtype.val_injective.injOn

lemma eventually_minimal (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∀ᶠ p : Nat.Primes in cofinite, (W.baseChange ℚ_[p]).IsMinimal ℤ_[p] := by
  filter_upwards [eventually_int W.a₁, eventually_int W.a₂, eventually_int W.a₃,
    eventually_int W.a₄, eventually_int W.a₆, eventually_int W.Δ⁻¹]
    with p h₁ h₂ h₃ h₄ h₆ hΔ
  let i := algebraMap ℚ ℚ_[p]
  let V := W.map i
  let R := ℤ_[p]
  change V.IsMinimal R
  have h : V.IsIntegral R :=
    isIntegral_of_exists_lift R ⟨⟨_,h₁⟩,rfl⟩ ⟨⟨_,h₂⟩,rfl⟩ ⟨⟨_,h₃⟩,rfl⟩
      ⟨⟨_,h₄⟩,rfl⟩ ⟨⟨_,h₆⟩,rfl⟩
  rw [isMinimal_iff, MaximalFor]
  simp only [one_smul]
  refine ⟨h, fun c _ _ => (valuation_Δ_aux R (c • V)).prop.trans ?_⟩
  rw [valuation_Δ_aux_eq_of_isIntegral]
  change ‖i W.Δ⁻¹‖ ≤ 1 at hΔ
  let D : R := ⟨_,hΔ⟩
  let d := algebraMap R ℚ_[p]
  let v := valuation ℚ_[p] (maximalIdeal R)
  have hv : v (d D) ≤ 1 := valuation_le_one _ _
  have e : V.Δ * d D = 1 := by
    change (W.map i).Δ * i W.Δ⁻¹ = 1
    rw [map_Δ, ← map_mul, mul_inv_cancel₀ W.isUnit_Δ.ne_zero, map_one]
  calc
    1 = v V.Δ * v (d D) := by rw [← map_mul, e, map_one]
    _ ≤ v V.Δ := mul_le_of_le_one_right' hv

/-- Existence of an equation minimal at all finite primes. -/
theorem exists_minimal (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ c : VariableChange ℚ, BSDSpec.Elliptic.Minimal (c • W) := by
  have aux (S : Set Nat.Primes) (hS : S.Finite) :
      ∃ c : VariableChange ℚ,
        ∀ p : Nat.Primes, p ∈ S ∨ MinimalAt p W → MinimalAt p (c • W) := by
    induction S, hS using Set.Finite.induction_on with
    | empty =>
      refine ⟨1, ?_⟩
      simp
    | @insert p S _ _ ih =>
      obtain ⟨c,hc⟩ := ih
      obtain ⟨d,hp,hd⟩ := fix p (c • W)
      refine ⟨d*c, ?_⟩
      rw [mul_smul]
      intro q hq
      by_cases e : q = p
      · exact e ▸ hp
      apply hd q e
      apply hc
      exact hq.imp_left (fun h => (Set.mem_insert_iff.mp h).resolve_left e)
  obtain ⟨c,hc⟩ := aux {p | ¬ MinimalAt p W} (eventually_cofinite.mp (eventually_minimal W))
  exact ⟨c, fun p => hc p (not_or_of_imp id)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
