module
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebotarevProof
public import OAI.NumberTheory.BSD.RADCOM.ST.LogChebot
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobHecke
import OAI.NumberTheory.BSD.RADCOM.ST.PNT
import OAI.NumberTheory.RankCircuits.Place.Inertia

noncomputable section
set_option autoImplicit false
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM

namespace ChebotProof

open OAI.NumberTheory.RankCircuits NumberField
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {p : Nat.Primes}

def wt (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  ∑ v : FinEmb K p, if frobeniusAt v = g then pWeight p else 0

lemma frob_comp_iff (e : K ≃ₐ[ℚ] L) (g : Gal(K/ℚ)) (v : FinEmb L p) :
    IsFrobenius (v.comp e) g ↔ IsFrobenius v (e.symm.trans (g.trans e)) := by
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := e.surjective y
    simpa using h x
  · intro h x
    simpa using h (e x)

variable (K) in
lemma ev_unram : ∀ᶠ p in cofinite, Unram K p := by
  -- As in RankCircuits.Place.API
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr (discr_ne_zero K))] with p hp
  rw [Unram, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact cp_norm_nat_unit.mp hp

variable [IsGalois ℚ K]

lemma frob_eq_iff (hu : Unram K p) (v : FinEmb K p) (g : Gal(K/ℚ)) :
    frobeniusAt v = g ↔ IsFrobenius v g :=
  ⟨fun h ↦ h ▸ pad_frob_spec v, fun h ↦ (pad_frob_unique hu h).symm⟩

lemma transport [IsGalois ℚ L] (e : K ≃ₐ[ℚ] L)
    (h : ∀ g : Gal(L/ℚ), LogDensity (wt g) 1) (g : Gal(K/ℚ)) :
    LogDensity (wt g) 1 := by
  refine (h (e.symm.trans (g.trans e))).congr ?_
  filter_upwards [ev_unram K, ev_unram L] with p hp hp'
  let reindex : FinEmb L p ≃ FinEmb K p :=
    { toFun := (·.comp e)
      invFun := (·.comp e.symm)
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp }
  refine Fintype.sum_equiv reindex _ _ (fun v ↦ ?_)
  simp only [frob_eq_iff hp, frob_eq_iff hp', reindex, Equiv.coe_fn_mk, frob_comp_iff]

lemma from_complex (h : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    (g : Gal(L/ℚ)), LogDensity (wt g) 1) : LogChebot := by
  constructor
  intro K _ _ _ g
  let i : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := i.equivFieldRange
  have : FiniteDimensional ℚ i.fieldRange := e.toLinearEquiv.finiteDimensional
  have : NumberField i.fieldRange := ⟨⟩
  have : IsGalois ℚ i.fieldRange := IsGalois.of_equiv_equiv (f := .refl ℚ)
    (g := e.toRingEquiv) (Subsingleton.elim ..)
  exact transport e (h i.fieldRange) g

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.Transcendence.Arith renaming FinPlace → TPlace
open scoped Pointwise

lemma lift_place (hu : Unram K p) (v : TPlace K) (hv : v.resPrime = p) :
    ∃ w : FinEmb K p, ∀ g : Gal(K/ℚ), IsFrob v g ↔ IsFrobenius w g := by
  have : v.asIdeal.LiesOver (padBase p) := ⟨hv ▸ v.under_int.symm⟩
  have e : v.e = 1 :=
    (Ideal.ramificationIdxIn_eq_ramificationIdx (padBase p) v.asIdeal Gal(K/ℚ)).symm.trans
      (unram_iff_padE.mp hu)
  obtain ⟨w₀⟩ : Nonempty (FinEmb K p) := inferInstance
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (padBase p) v.asIdeal
    (padCenter w₀) Gal(K/ℚ)
  let w : FinEmb K p := w₀.comp σ
  have hw : padCenter w = v.asIdeal := by
    ext x
    calc x ∈ padCenter w ↔ σ • x ∈ padCenter w₀ := by rw [mem_padCenter, mem_padCenter]; rfl
         _ ↔ x ∈ v.asIdeal := by rw [← hσ, Ideal.smul_mem_pointwise_smul_iff]
  refine ⟨w, fun g ↦ ?_⟩
  rw [IsFrob, hv, ← hw, and_iff_right e]
  exact padAV_smul_pow w g _ p.prop.ne_zero

def conj (g σ : Gal(K/ℚ)) : Gal(K/ℚ) := σ.symm.trans (g.trans σ)

lemma count_place (hu : Unram K p) (v : TPlace K) (hv : v.resPrime = p) (g : Gal(K/ℚ)) :
    (∑ σ : Gal(K/ℚ), if IsFrob v (conj g σ) then pWeight p else 0) = wt g p := by
  obtain ⟨w,hw⟩ := lift_place hu v hv
  have hb : Bijective (padTwist w) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro σ τ h
      ext x
      exact w.injective (DFunLike.congr_fun h x)
    · rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Embeddings.card]
  refine Fintype.sum_equiv (Equiv.ofBijective _ hb) _ _ fun σ ↦ ?_
  simp only [hw, conj, ← frob_comp_iff, frob_eq_iff hu, Equiv.ofBijective_apply, padTwist]

lemma weight_eq (hu : Unram K p) (g : Gal(K/ℚ)) :
    (∑ σ : Gal(K/ℚ), mass (conj g σ) p * pWeight p) = wt g p := by
  simp only [mass, frobPlaces, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ v ∈ OAI.NumberTheory.Transcendence.Arith.pPlaces K p.val, v.place.weight * wt g p := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [← count_place hu v (mem_pPlaces_iff.mp hv) g, Finset.mul_sum]
      simp only [mul_ite, mul_zero]
    _ = _ := by rw [← Finset.sum_mul, sum_weight_pPlaces, one_mul]

open Module

lemma of_mass (h : ∀ g : Gal(K/ℚ),
    LogDensity (fun p ↦ mass g p * pWeight p) ((finrank ℚ K : ℝ)⁻¹))
    (g : Gal(K/ℚ)) : LogDensity (wt g) 1 := by
  have d := LogDensity.sum (t := Finset.univ) fun σ _ ↦ h (conj g σ)
  have hd : 0 < finrank ℚ K := finrank_pos
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)] at d
  exact d.congr ((ev_unram K).mono fun _ hu ↦ weight_eq hu g)

open Real

omit [IsGalois ℚ K] in
lemma remove_factor (g : Gal(K/ℚ)) :
    LogDensity (fun p ↦ mass g p * pWeight p - primeWeight g p) 0 := by
  intro s hm hb hnull
  obtain ⟨a,ha⟩ := hb.bddBelow
  have ht : Tendsto (fun n : ℝ ↦ exp (-(a+n))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_left _ a tendsto_id)
  have ht' := ht.mul (logDensity_pWeight hm hb hnull)
  rw [zero_mul] at ht'
  have eq (p) : mass g p * pWeight p - primeWeight g p =
      ((p.val : ℝ)⁻¹ * mass g p) * pWeight p := by
    have hp : 0 < p.val := p.prop.pos
    rw [primeWeight, dLog, pWeight, logPrime]
    field_simp
    ring
  simp only [eq, mul_zero]
  refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun p _ ↦
    mul_nonneg (mul_nonneg (by positivity) (mass_nonneg ..)) (pWeight_pos p).le) ?_ ht'
  intro n
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right ?_ (pWeight_pos p).le
  refine (mul_le_of_le_one_right (by positivity) (mass_le_one ..)).trans ?_
  have hl := le_sub_iff_add_le.mp (ha ((mem_logWindow hb.bddAbove).mp hp))
  simpa [exp_neg] using exp_le_exp.mpr (neg_le_neg hl)

lemma of_analytic_density (h : ∀ g : Gal(K/ℚ),
    LogDensity (fun p ↦ finrank ℚ K * primeWeight g p) 1)
    (g : Gal(K/ℚ)) : LogDensity (wt g) 1 := by
  refine of_mass (fun g ↦ ?_) g
  have hd : (finrank ℚ K : ℝ) ≠ 0 := by
    have : 0 < finrank ℚ K := finrank_pos
    positivity
  simpa only [mul_one, zero_add, inv_mul_cancel_left₀ hd, sub_add_cancel] using
    (remove_factor g).add ((h g).const_mul (finrank ℚ K : ℝ)⁻¹)

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebAux

lemma of_densityOne {w} (h : DensityOne w) : LogDensity w 1 := by
  refine logDensity_of_tilt h.nn fun a b hab ↦ ?_
  have ht : Tendsto (fun n ↦ exp (-n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero,
      .of_forall fun _ ↦ exp_pos _⟩
  refine (((h.limit (exp_pos b)).sub (h.limit (exp_pos a))).comp ht).congr fun n ↦ ?_
  have eq (p : Nat.Primes) : exp (logPrime p - n) = exp (-n) * p.val := by
    rw [sub_eq_neg_add, exp_add]
    simp
  have es : logWindow n (Ioc a b) =
      segment (exp (-n)) (exp b) \ segment (exp (-n)) (exp a) := by
    ext p
    rw [mem_logWindow bddAbove_Ioc, mem_Ioc, Finset.mem_sdiff,
        mem_segment (exp_pos _), mem_segment (exp_pos _), ← eq,
        exp_le_exp, exp_le_exp, not_le, and_comm]
  simp only [Function.comp_apply, es, eq,
    Finset.sum_sdiff_eq_sub (segment_mono (exp_pos _) (exp_le_exp.mpr hab.le))]

lemma result (ha : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L],
    FrobAnalytic L) : LogChebot := by
  refine from_complex fun L _ _ ↦ of_analytic_density (fun g ↦ ?_)
  obtain ⟨_,h⟩ := ha L g
  exact of_densityOne (densityOne finrank_pos h)

end ChebotProof

public theorem logChebot : LogChebot :=
  ChebotProof.result OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.frobAnalytic

end OAI.NumberTheory.BSD.RADCOM
