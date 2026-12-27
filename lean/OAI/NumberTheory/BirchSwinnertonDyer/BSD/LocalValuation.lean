module
import Mathlib.NumberTheory.RamificationInertia.Valuation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Normalized discrete valuations in local fields

`LocalFld.val`: the multiplicative normalized valuation, so a uniformizer
has valuation `WithZero.exp (-1 : ℤ)`. `LocalFld.ord`: on nonzero elements
the integer order (written multiplicatively), **+1** on a uniformizer.
`LocalFld.val_eq_exp_neg_ord` relates them. At finite places we identify
the valuation on the completion with the mathlib height-one valuation
(`FPlace.val_algebraMap`).

See also LocalRam for behavior under extension and ProductImpl for
modulus at finite places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open IsDedekindDomain IsLocalRing WithZero

variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]

instance : IsDiscreteValuationRing (LocalInt F) where
  principal I := by
    obtain ⟨x,hx,h⟩ := (LocalInt.isClosed_ideal I).isCompact.exists_isMaxOn
      ⟨0,I.zero_mem⟩ continuous_norm.continuousOn
    exact ⟨x,le_antisymm
      (fun _ hy => Ideal.mem_span_singleton.mpr (LocalInt.dvd_iff.mpr (h hy)))
      ((Ideal.span_singleton_le_iff_mem I).mpr hx)⟩
  not_a_field' := by
    obtain ⟨x,hx,h⟩ := NormedField.exists_norm_lt F one_pos
    let y : LocalInt F := ⟨x,h.le⟩
    have hy : y ∈ maximalIdeal (LocalInt F) := LocalInt.mem_maximalIdeal_iff.mpr h
    exact (Submodule.ne_bot_iff _).mpr ⟨y,hy,norm_pos_iff.mp hx⟩

namespace LocalFld

abbrev prime : HeightOneSpectrum (LocalInt F) :=
  IsDiscreteValuationRing.maximalIdeal _

/-- Normalized multiplicative valuation. -/
def val : Valuation F ℤᵐ⁰ := (prime F).valuation F

lemma val_surjective : Function.Surjective (val F) :=
  (prime F).valuation_surjective F

lemma val_coe (x : LocalInt F) : val F x = (prime F).intValuation x :=
  (prime F).valuation_of_algebraMap x

lemma val_le_one {x} : val F x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
    exact x.property
  · intro h
    exact (prime F).valuation_le_one ⟨x,h⟩

lemma val_le_val {x y} : val F x ≤ val F y ↔ ‖x‖ ≤ ‖y‖ := by
  by_cases h : y = 0
  · simp [h]
  rw [← div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero (val F)).mpr h)),
    ← map_div₀, val_le_one, norm_div, div_le_one (norm_pos_iff.mpr h)]

lemma val_lt_val {x y} : val F x < val F y ↔ ‖x‖ < ‖y‖ := by
  rw [← not_le, val_le_val, not_le]

lemma val_eq_val {x y} : val F x = val F y ↔ ‖x‖ = ‖y‖ := by
  simp only [le_antisymm_iff, val_le_val]

lemma val_lt_one {x} : val F x < 1 ↔ ‖x‖ < 1 := by
  rw [← map_one (val F), val_lt_val, norm_one]

lemma val_eq_one {x} : val F x = 1 ↔ ‖x‖ = 1 := by
  rw [← map_one (val F), val_eq_val, norm_one]

lemma mem_pow_iff (x : LocalInt F) (n : ℕ) :
    x ∈ maximalIdeal (LocalInt F) ^ n ↔ val F x ≤ exp (-(n : ℤ)) := by
  rw [val_coe, (prime F).intValuation_le_pow_iff_mem]
  rfl


lemma span_eq_maximalIdeal {π : LocalInt F} :
    Ideal.span {π} = maximalIdeal (LocalInt F) ↔ val F π = exp (-1) := by
  constructor
  · intro h
    rw [val_coe]
    apply (prime F).intValuation_singleton _ h.symm
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at h
    exact (prime F).ne_bot h.symm
  · intro h
    ext x
    rw [Ideal.mem_span_singleton, LocalInt.dvd_iff, ← LocalInt.norm_coe,
      ← LocalInt.norm_coe, ← val_le_val, h]
    simpa only [pow_one, Nat.cast_one] using (mem_pow_iff F x 1).symm

lemma exists_uniformizer : ∃ π : LocalInt F, val F π = exp (-1) := by
  obtain ⟨x,h⟩ := val_surjective F (exp (-1))
  have : val F x ≤ 1 := by rw [h, ← exp_zero, exp_le_exp]; decide
  exact ⟨⟨x,(val_le_one F).mp this⟩,h⟩

open Multiplicative

/-- Normalized order: a uniformizer has order `+1` (additively). -/
def ord : Fˣ →* Multiplicative ℤ where
  toFun x := ofAdd (- (val F x).log)
  map_one' := by simp
  map_mul' x y := by rw [Units.val_mul, map_mul, log_mul, neg_add, ofAdd_add]; all_goals simp

lemma val_eq_exp_neg_ord (x : Fˣ) : val F x = exp (-(ord F x).toAdd) := by
  change _ = exp (- - _)
  rw [neg_neg, exp_log]
  simp


lemma ord_surjective : Function.Surjective (ord F) := by
  intro n
  obtain ⟨x,h⟩ := val_surjective F (exp (-n.toAdd))
  refine ⟨Units.mk0 x (fun e => exp_ne_zero (h.symm.trans (by simp [e]))),?_⟩
  rw [← toAdd.injective.eq_iff, ← neg_inj, ← exp_inj, ← val_eq_exp_neg_ord]
  exact h

lemma ord_eq {x y : Fˣ} :
    ord F x = ord F y ↔ ‖(x : F)‖ = ‖(y : F)‖ := by
  rw [← val_eq_val, val_eq_exp_neg_ord, val_eq_exp_neg_ord, exp_inj,
    neg_inj, toAdd.injective.eq_iff]

lemma ord_eq_one {x : Fˣ} :
    ord F x = 1 ↔ ‖(x : F)‖ = 1 := by
  rw [← map_one (ord F), ord_eq, Units.val_one, norm_one]

lemma ord_le {x y : Fˣ} :
    ord F x ≤ ord F y ↔ ‖(y : F)‖ ≤ ‖(x : F)‖ := by
  rw [← val_le_val, val_eq_exp_neg_ord, val_eq_exp_neg_ord, exp_le_exp, neg_le_neg_iff]
  rfl

lemma norm_eq_of_close {x y : F} (h : dist x y < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [dist_eq_norm, sub_eq_add_neg] at h
  rw [← norm_neg y] at h ⊢
  exact IsUltrametricDist.norm_eq_of_add_norm_lt_max (h.trans_le (le_max_right ..))

lemma isLocallyConstant_ord : IsLocallyConstant (ord F) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  exact (Metric.tendsto_nhds.mp (Units.continuous_val.tendsto x) _
    (norm_pos_iff.mpr x.ne_zero)).mono fun _ h => (ord_eq F).mpr (norm_eq_of_close F h)

lemma continuous_ord : Continuous (ord F) := (isLocallyConstant_ord F).continuous

lemma ker_ord : (ord F).ker = (Units.map (algebraMap (LocalInt F) F).toMonoidHom).range := by
  ext x
  rw [MonoidHom.mem_ker, ord_eq_one]
  constructor
  · intro hx
    let y : LocalInt F := ⟨x,hx.le⟩
    have hy : IsUnit y := LocalInt.isUnit_iff.mpr hx
    exact ⟨hy.unit,Units.ext rfl⟩
  · rintro ⟨y,rfl⟩
    exact LocalInt.isUnit_iff.mp y.isUnit

lemma norm_eq_of_val_eq_pow (x y : F) (n : ℤ)
    (h : val F x = val F y ^ n) : ‖x‖ = ‖y‖ ^ n := by
  rw [← norm_zpow, ← val_eq_val, map_zpow₀]
  exact h

lemma norm_eq_of_uniformizer {π : F} (hπ : val F π = exp (-1)) (x : Fˣ) :
    ‖(x : F)‖ = ‖π‖ ^ (ord F x).toAdd := by
  apply norm_eq_of_val_eq_pow
  rw [val_eq_exp_neg_ord, hπ, ← exp_zsmul]
  simp


lemma ord_map_eq {G : Type*} [FunLike G F F] [RingHomClass G F F] (f : G)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (x : Fˣ) :
    ord F (Units.map (f : F →+* F).toMonoidHom x) = ord F x :=
  (ord_eq F).mpr (hf x)

variable (p : ℕ) [Fact p.Prime]

lemma val_padic_p : val ℚ_[p] p = exp (-1) := by
  rw [← map_natCast (algebraMap (LocalInt ℚ_[p]) ℚ_[p])]
  exact (span_eq_maximalIdeal ℚ_[p]).mp PadicInt.maximalIdeal_eq_span_p.symm

lemma ord_padic (x : ℚ_[p]ˣ) : (ord ℚ_[p] x).toAdd = (x : ℚ_[p]).valuation := by
  have h := norm_eq_of_uniformizer _ (val_padic_p p) x
  rw [Padic.norm_p, inv_zpow, ← zpow_neg, Padic.norm_eq_zpow_neg_valuation x.ne_zero] at h
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  exact neg_inj.mp ((zpow_right_strictMono₀ hp).injective h.symm)

end LocalFld

namespace FPlace
open NumberField
variable {K : Type} [Field K] [NumberField K] [Places K] (v : FPlace K)


open LocalFld

instance : Module.IsTorsionFree (𝓞 K) (LocalInt v.Completion) :=
  Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance

lemma ramificationIdx'_intMap :
    v.asIdeal.ramificationIdx' (maximalIdeal (LocalInt v.Completion)) = 1 := by
  rw [← v.map_asIdeal]
  apply Ideal.ramificationIdx'_map_self_eq_one
  · rw [show algebraMap .. = v.intMap from rfl, v.map_asIdeal]
    exact Ideal.IsPrime.ne_top inferInstance
  · rw [show algebraMap .. = v.intMap from rfl, v.map_asIdeal]
    exact (LocalFld.prime _).ne_bot

lemma val_algebraMap (x : K) :
    val v.Completion (algebraMap K v.Completion x) = v.toPrime.valuation K x := by
  let w := LocalFld.prime v.Completion
  have : w.asIdeal.LiesOver v.toPrime.asIdeal :=
    inferInstanceAs ((maximalIdeal (LocalInt v.Completion)).LiesOver v.asIdeal)
  have h := HeightOneSpectrum.valuation_liesOver v.Completion v.toPrime w x
  rw [show v.toPrime.asIdeal.ramificationIdx' w.asIdeal = 1 from v.ramificationIdx'_intMap,
    pow_one] at h
  exact h.symm

lemma val_intMap (x : 𝓞 K) :
    val v.Completion (v.intMap x) = v.toPrime.intValuation x :=
  (v.val_algebraMap x).trans (v.toPrime.valuation_of_algebraMap x)


lemma intMap_mem_pow (x : 𝓞 K) (n : ℕ) :
    v.intMap x ∈ maximalIdeal (LocalInt v.Completion) ^ n ↔ x ∈ v.asIdeal ^ n := by
  rw [LocalFld.mem_pow_iff, val_intMap]
  exact v.toPrime.intValuation_le_pow_iff_mem x n

lemma comap_maximalIdeal_pow (n : ℕ) :
    (maximalIdeal (LocalInt v.Completion) ^ n).comap v.intMap = v.asIdeal ^ n :=
  Ideal.ext fun x => v.intMap_mem_pow x n

lemma intMap_quotient_surjective {I : Ideal (LocalInt v.Completion)} (hI : I ≠ ⊥) :
    Function.Surjective ((Ideal.Quotient.mk I).comp v.intMap) := by
  intro y
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨_,hx,x,rfl⟩ := v.denseRange_intMap.inter_open_nonempty _
    ((LocalInt.isOpen_ideal hI).preimage (continuous_id.sub (continuous_const (y := y))))
    ⟨y,by change y - y ∈ I; simp⟩
  exact ⟨x,Ideal.Quotient.eq.mpr hx⟩


/-- Reduction modulo the same prime power, globally or locally. -/
def intQuotientEquiv (n : ℕ) :
    (𝓞 K ⧸ v.asIdeal ^ n) ≃+*
      (LocalInt v.Completion ⧸ maximalIdeal (LocalInt v.Completion) ^ n) :=
  RingEquiv.ofBijective
    (Ideal.quotientMap _ v.intMap (v.comap_maximalIdeal_pow n).ge)
    ⟨Ideal.quotientMap_injective' (v.comap_maximalIdeal_pow n).le, by
      intro y
      obtain ⟨x,hx⟩ := v.intMap_quotient_surjective
        (pow_ne_zero n (LocalFld.prime _).ne_bot) y
      exact ⟨Ideal.Quotient.mk _ x,hx⟩⟩

lemma intQuotientEquiv_mk (n : ℕ) (x : 𝓞 K) :
    v.intQuotientEquiv n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (v.intMap x) :=
  rfl

end FPlace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
