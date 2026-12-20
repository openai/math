module

public import OAI.NumberTheory.BSD.Chebotarev
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI
import OAI.NumberTheory.RankCircuits.Place.Inertia

/-! Bridge Chebotarev to ERH: push embedding weights to places.
In a Galois field both place weight functions are constant on conjugates. -/

noncomputable section

namespace OAI.NumberTheory.BSD.C04.Center

open ExtendedRiemannHypothesis.Primes Finset Module NumberField Transcendence.Arith
open RankCircuits hiding FinPlace
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

def center (e : FinEmb K p) : FinPlace K :=
  ⟨padCenter e, inferInstance, padCenter_ne e⟩

lemma resPrime (e : FinEmb K p) : (center e).resPrime = p := by
  refine Subtype.ext (((center e).prime_mem_iff p.val p.prop).mp ?_)
  rw [center, mem_padCenter]
  simpa using cp_p_lt p

lemma maps (e : FinEmb K p) (_ : e ∈ univ) : center e ∈ pPlaces K p.val :=
  mem_pPlaces_iff.mpr (resPrime e)

def twisted (g : Gal(K/ℚ)) : FinEmb K p ≃ FinEmb K p where
  toFun e := padTwist e g⁻¹
  invFun e := padTwist e g
  left_inv e := by ext x; change e (g⁻¹ (g x)) = e x; simp
  right_inv e := by ext x; change e (g (g⁻¹ x)) = e x; simp

lemma center_twisted (e : FinEmb K p) (g : Gal(K/ℚ)) :
    (center (twisted g e)).asIdeal = g • (center e).asIdeal := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact (mem_padCenter _ _).trans (mem_padCenter e (g⁻¹ • x)).symm

def prob (p : Nat.Primes) (v : FinPlace K) : ℝ :=
  ∑ _e : FinEmb K p with center _e = v, (finrank ℚ K : ℝ)⁻¹

variable [IsGalois ℚ K]

open IsDedekindDomain in
lemma prob_const {v w : FinPlace K} (h : v.resPrime = w.resPrime) :
    prob p v = prob p w := by
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 K) Gal(K/ℚ)
    v.asIdeal w.asIdeal (by rw [v.under_int, w.under_int, h])
  simp only [prob, sum_filter]
  conv_rhs => rw [← (twisted g).sum_comp]
  refine sum_congr rfl fun e _ => if_congr ?_ rfl rfl
  rw [HeightOneSpectrum.ext_iff, HeightOneSpectrum.ext_iff, center_twisted, hg]
  exact (MulAction.injective g).eq_iff.symm

lemma weight {v : FinPlace K} (hv : v ∈ pPlaces K p.val) :
    v.place.weight = prob p v := by
  have hr := mem_pPlaces_iff.mp hv
  have hcard : (0 : ℝ) < (pPlaces K p.val).card := by exact_mod_cast card_pos.mpr ⟨_, hv⟩
  apply mul_left_cancel₀ hcard.ne'
  simp only [← nsmul_eq_mul, ← sum_const]
  trans 1
  · rw [← sum_weight_pPlaces K p]
    refine sum_congr rfl fun w hw => ?_
    change (v.deg : ℝ) / _ = (w.deg : ℝ) / _
    rw [deg_eq_of_resPrime (hr.trans (mem_pPlaces_iff.mp hw).symm)]
  · symm
    trans ∑ w ∈ pPlaces K p.val, prob p w
    · exact sum_congr rfl fun w hw => prob_const (hr.trans (mem_pPlaces_iff.mp hw).symm)
    unfold prob
    rw [sum_fiberwise_of_maps_to maps, sum_const, card_univ, Embeddings.card]
    simp [finrank_pos.ne']

lemma isFrob_center (hu : Unram K p) (g : Gal(K/ℚ)) (e : FinEmb K p) :
    IsFrob (center e) g ↔ frobeniusAt e = g := by
  have he : (center e).e = 1 :=
    (Ideal.ramificationIdxIn_eq_ramificationIdx (padBase p) (padCenter e) Gal(K/ℚ)).symm.trans
      (unram_iff_padE.mp hu)
  rw [IsFrob, resPrime, he, and_iff_right rfl]
  refine (padAV_smul_pow _ _ _ p.prop.ne_zero).trans ⟨fun h => (pad_frob_unique hu h).symm, ?_⟩
  rintro rfl
  exact pad_frob_spec e

public theorem mass_eq_emb (hu : Unram K p) (g : Gal(K/ℚ)) :
    mass g p = ∑ e : FinEmb K p with frobeniusAt e = g, (finrank ℚ K : ℝ)⁻¹ := by
  rw [sum_filter, ← sum_fiberwise_of_maps_to maps, mass, frobPlaces, sum_filter]
  refine sum_congr rfl fun v hv => ?_
  rw [weight hv, prob]
  by_cases h : IsFrob v g
  · rw [ite_eq_left h]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨-, rfl⟩ := mem_filter.mp he
    exact (ite_eq_left ((isFrob_center hu g e).mp h)).symm
  · rw [ite_eq_right h]
    refine (sum_eq_zero fun e he => ?_).symm
    obtain ⟨-, rfl⟩ := mem_filter.mp he
    exact ite_eq_right (mt (isFrob_center hu g e).mpr h)

end OAI.NumberTheory.BSD.C04.Center
