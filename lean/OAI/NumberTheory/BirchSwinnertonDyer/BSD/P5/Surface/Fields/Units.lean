module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Primes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Sq.Parity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Units
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct

/-!
# Squares, units and sign conditions
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Fields

open IsDedekindDomain NumberField P6.Star.Two Filter WithZero

variable {K : Type} [Field K] [NumberField K] [Places K]

abbrev val (v : FPlace K) := v.toPrime.valuation K

lemma val_unit (v : FPlace K) (x : (𝓞 K)ˣ) : val v (x : K) = 1 := by
  exact (HeightOneSpectrum.valuation_eq_one_iff_notMem ..).mpr (fun h =>
    v.toPrime.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h x.isUnit))

lemma unit_of_val {x : K} (hne : x ≠ 0) (h : ∀ v : FPlace K, val v x = 1) :
    ∃ u : (𝓞 K)ˣ, (u : K) = x := by
  have h' (v : HeightOneSpectrum (𝓞 K)) : v.valuation K x = 1 := by
    obtain ⟨v, rfl⟩ := FPlace.equivPrime.surjective v
    exact h v
  obtain ⟨u, hu⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x (fun v => (h' v).le)
  obtain ⟨w, hw⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x⁻¹
    (fun v : HeightOneSpectrum (𝓞 K) => by rw [map_inv₀, h', inv_one])
  refine ⟨Units.mkOfMulEqOne u w (Subtype.ext ?_), hu⟩
  exact (congr_arg₂ (· * ·) hu hw).trans (mul_inv_cancel₀ hne)

lemma prescribe_val [IsPrincipalIdealRing (𝓞 K)] (n : FPlace K → ℤ) (h : ∀ᶠ v in cofinite, n v = 0) :
    ∃ x : Kˣ, ∀ v : FPlace K, val v x = exp (n v) := by
  classical
  have aux (v : FPlace K) : ∃ x : Kˣ, ∀ w : FPlace K, val w x = if v = w then exp (-1) else 1 := by
    obtain ⟨π, hπ⟩ := (inferInstance : v.asIdeal.IsPrincipal).principal
    have h0 : val v (π : K) = exp (-1) := uniform v π hπ
    have hn : (π : K) ≠ 0 := by
      intro e; simp [e] at h0; simpa using h0.symm
    refine ⟨Units.mk0 _ hn, fun w => ?_⟩
    split
    · subst w; exact h0
    · rename_i hw
      exact (HeightOneSpectrum.valuation_eq_one_iff_notMem ..).mpr (fun hm =>
        hw <| FPlace.equivPrime.injective <| HeightOneSpectrum.ext <|
          v.toPrime.isMaximal.eq_of_le w.toPrime.isPrime.ne_top
            (le_trans (le_of_eq hπ) ((Ideal.span_singleton_le_iff_mem _).mpr hm)))
  choose x hx using aux
  have hf : {v | n v ≠ 0}.Finite := h
  refine ⟨∏ v ∈ hf.toFinset, x v ^ (- n v), fun w => ?_⟩
  rw [Units.coe_prod, map_prod, Finset.prod_eq_single w] <;>
    simp [hx, ← exp_zsmul]
  tauto

open InfinitePlace

lemma unitClass_of_even [IsPrincipalIdealRing (𝓞 K)] (ξ : Sq K)
    (h : ∀ v : FPlace K, Sq.parity (val v) ξ = 0) : ξ ∈ unitClass.range := by
  obtain ⟨x, hx, rfl⟩ := ξ.exists_rep
  simp only [Sq.parity_sc, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] at h
  obtain ⟨t, ht⟩ := prescribe_val (fun v => log (val v x) / 2) (by
    filter_upwards [FPlace.eventually_norm_eq_one hx] with v hv
    unfold val
    rw [← v.val_algebraMap, (LocalFld.val_eq_one _).mpr hv, log_one, Int.zero_ediv])
  have ht' : (t : K) ^ 2 ≠ 0 := pow_ne_zero _ t.ne_zero
  obtain ⟨u, hu⟩ := unit_of_val (div_ne_zero hx ht') (fun v => by
    rw [map_div₀, map_pow, ht, pow_two, ← exp_add, ← two_mul, Int.mul_ediv_cancel' (h v),
      exp_log ((map_ne_zero _).mpr hx), div_self ((map_ne_zero _).mpr hx)])
  refine ⟨.ofMul u, ?_⟩
  rw [unitClass_apply]
  change sc (u : K) = _
  rw [hu, sc_div hx ht', sc_sq, add_zero]

@[expose] def bit (i : K →+* ℝ) : Sq K →+ ZMod 2 :=
  Sq.sign.comp (Sq.map i)

omit [NumberField K] [Places K] in
lemma bit_apply (i : K →+* ℝ) (x : K) : bit i (sc x) = if i x < 0 then 1 else 0 := by
  simp [bit, Sq.sign_sc]

omit [Places K] in
lemma AllSigns.bits {ι : Type} [Finite ι] (h : AllSigns K) (j : ι → K →+* ℝ)
    (hj : Function.Injective j) (f : ι → ZMod 2) :
    ∃ u, ∀ s, bit (j s) (unitClass u) = f s := by
  classical
  choose e he using h
  have elem (s t : ι) :
      bit (j s) (unitClass (.ofMul (e (j t)))) = (if t = s then 1 else 0) := by
    rw [unitClass_apply, bit_apply]
    exact if_congr (((he (j t) (j s)).trans hj.eq_iff).trans eq_comm) rfl rfl
  let := Fintype.ofFinite ι
  refine ⟨∑ t, (f t).val • Additive.ofMul (e (j t)), fun s => ?_⟩
  simp only [map_sum, map_nsmul, elem]
  simp [nsmul_eq_mul]

lemma card_units_with_signs {ι : Type} [Finite ι] [IsPrincipalIdealRing (𝓞 K)]
    (h : AllSigns K) (j : ι → K →+* ℝ) (hj : Function.Injective j)
    (S : AddSubgroup (Sq K))
    (even : ∀ ξ ∈ S, ∀ v : FPlace K, Sq.parity (val v) ξ = 0)
    (plus : ∀ ξ ∈ S, ∀ s, bit (j s) ξ = 0) :
    Nat.card S * 2 ^ Nat.card ι ≤ 2 ^ (nrRealPlaces K + nrComplexPlaces K) := by
  let R := (unitClass (K := K)).range
  have card : Nat.card R = _ := unitClass_card K
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [card]; positivity)
  let f : R →+ ι → ZMod 2 := AddMonoidHom.pi fun s => (bit (j s)).comp R.subtype
  have surj : Function.Surjective f := by
    intro a
    obtain ⟨u, hu⟩ := h.bits j hj a
    exact ⟨⟨_, u, rfl⟩, funext hu⟩
  have bound : Nat.card S ≤ Nat.card f.ker :=
    Nat.card_le_card_of_injective
      (fun x => ⟨⟨x, unitClass_of_even _ (even _ x.2)⟩, show f _ = 0 from funext (plus _ x.2)⟩)
      (fun _ _ e => Subtype.ext (congr_arg (fun x : f.ker => x.1.1) e))
  rw [← card, f.ker.card_eq_card_quotient_mul_card_addSubgroup, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f surj).toEquiv,
    Nat.card_fun, Nat.card_zmod]
  exact Nat.mul_le_mul_left _ bound

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Fields
