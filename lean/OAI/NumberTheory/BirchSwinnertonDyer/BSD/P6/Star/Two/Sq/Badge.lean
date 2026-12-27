module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Sq.Parity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Units
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Wheel

/-!
# The badge: square classes represented by norm-one units

* `mem_badge`: if the class number is one, a square-norm class gets into the badge
  as soon as, over each finite prime, odd valuation has been excluded except perhaps at
  one place of residue degree one. We apply the criterion to two-descent using Wheel.
* `card_badge`: for odd degree the dimension in bits is exactly the unit rank,
  by Dirichlet (unit square class count and negative norm of −1).

The badge name comes from work for the conductor 389 example;
the proof is organized for general number fields here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Sq
open NumberField

variable (K : Type) [Field K] [NumberField K]

/-- Square classes represented by norm-one units. -/
def badge : AddSubgroup (Sq K) :=
  unitClass.range ⊓ (norm ℚ).ker

variable {K}

lemma mem_badge_iff (ξ : Sq K) :
    ξ ∈ badge K ↔ ∃ u : (𝓞 K)ˣ, sc (u : K) = ξ ∧ Algebra.norm ℚ (u : K) = 1 := by
  rw [badge, AddSubgroup.mem_inf, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨⟨u,rfl⟩,h⟩
    rw [unitClass_apply, norm_sc, sc_eq_zero] at h
    refine ⟨u.toMul,(unitClass_apply u).symm, ?_⟩
    rw [← abs_of_nonneg h.nonneg]
    simp
  · rintro ⟨u,rfl,h⟩
    exact ⟨⟨.ofMul u,unitClass_apply _⟩, by rw [norm_sc, h, sc_one]⟩

lemma mem_badge_of_norm_one {a : 𝓞 K} (h : Algebra.norm ℤ a = 1) : sc (a : K) ∈ badge K := by
  have g : Algebra.norm ℚ (a : K) = 1 := by rw [← Algebra.coe_norm_int, h, Int.cast_one]
  have ha : IsUnit a := isUnit_iff_norm.mpr (by rw [RingOfIntegers.coe_norm, g, abs_one])
  exact (mem_badge_iff _).mpr ⟨ha.unit,rfl,g⟩

private lemma norm_pair (ho : Odd (Module.finrank ℚ K)) :
    (((unitClass (K := K)).range.map (norm ℚ)) : Set (Sq ℚ)) = {0, sc (-1)} := by
  ext ξ
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    rw [unitClass_apply, norm_sc]
    rcases (abs_eq (by norm_num)).mp (NumberField.Units.norm K u.toMul) with h|h
    · rw [h, sc_one]; exact Or.inl rfl
    · rw [h]; exact Or.inr rfl
  · rintro (rfl|h)
    · exact AddSubgroup.zero_mem _
    · rw [show ξ = sc (-1) from h]
      refine ⟨_,⟨.ofMul (-1),rfl⟩, ?_⟩
      rw [unitClass_apply, norm_sc]
      congr 1
      simpa using (Algebra.norm_algebraMap (S := K) (-1 : ℚ)).trans ho.neg_one_pow

lemma card_badge (ho : Odd (Module.finrank ℚ K)) :
    Nat.card (badge K) = 2 ^ NumberField.Units.rank K := by
  have h : Nat.card ((unitClass (K := K)).range.map (norm ℚ)) = 2 := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, norm_pair ho, Set.ncard_pair]
    intro g
    exact (by norm_num : ¬0 ≤ (-1 : ℚ)) ((sc_eq_zero _).mp g.symm).nonneg
  apply mul_right_cancel₀ (by decide : (2:ℕ) ≠ 0)
  have e := AddSubgroup.relIndex_inf_mul_relIndex ⊥ (norm ℚ).ker (unitClass (K := K)).range
  rw [AddSubgroup.relIndex_ker, h, inf_comm, bot_inf_eq, AddSubgroup.relIndex_bot_left,
    AddSubgroup.relIndex_bot_left] at e
  rw [badge,e,unitClass_card, ← pow_succ, NumberField.Units.rank,
    Nat.sub_add_cancel Fintype.card_pos, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]

lemma integral_rep (ξ : Sq K) : ∃ a : 𝓞 K, a ≠ 0 ∧ sc (a : K) = ξ := by
  obtain ⟨x,h,rfl⟩ := ξ.exists_rep
  obtain ⟨a,b,-,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have ha := (div_ne_zero_iff.mp h).1
  have hb := (div_ne_zero_iff.mp h).2
  refine ⟨a*b,mul_ne_zero (ne_zero_of_map ha) (ne_zero_of_map hb),?_⟩
  change sc (algebraMap (𝓞 K) K _) = _
  rw [map_mul, sc_mul ha hb, sc_div ha hb]

lemma squarefree_rep (ξ : Sq K) : ∃ a : 𝓞 K, Squarefree a ∧ sc (a : K) = ξ := by
  obtain ⟨a,⟨ha,h⟩,min⟩ := wellFounded_dvdNotUnit.has_min
    {a : 𝓞 K | a ≠ 0 ∧ sc (a : K) = ξ} ξ.integral_rep
  refine ⟨a,?_,h⟩
  rintro x ⟨b,hx⟩
  by_contra hu
  rw [mul_comm _ b, ← pow_two] at hx
  have hb := left_ne_zero_of_mul (hx ▸ ha)
  refine min b ⟨hb, ?_⟩ ⟨hb, x^2, fun hh => hu (isUnit_of_dvd_unit (dvd_pow_self _ two_ne_zero) hh), hx⟩
  rw [← h, hx]
  change _ = sc ((b:K) * (x:K)^2)
  rw [sc_mul_of_isSquare]
  · have hn := right_ne_zero_of_mul (hx ▸ ha)
    simpa using hn
  · exact IsSquare.sq _

section Parity

variable [Places K]

def OddAt (ξ : Sq K) (v : FPlace K) : Prop :=
  parity (LocalFld.val v.Completion) (map (algebraMap K _) ξ) ≠ 0

lemma OddAt.obstruct {ξ : Sq K} {v : FPlace K} (h : ξ.OddAt v)
    {a b : v.Completion} (ha : map (algebraMap K _) ξ = sc a) : ‖a‖ ≠ ‖b‖^2 := by
  rw [← norm_pow, Ne, ← LocalFld.val_eq_val]
  intro g
  apply h
  rw [ha, parity_sc, g, ← parity_sc, sc_sq, map_zero]

open WithZero

variable [IsPrincipalIdealRing (𝓞 K)]

/-- Factor out a single prime. -/
private lemma factor {a : 𝓞 K} (ha : Squarefree a) {v : FPlace K} (h : a ∈ v.asIdeal) :
    ∃ π b : 𝓞 K, a = π*b ∧ Ideal.span {π} = v.asIdeal ∧ b ∉ v.asIdeal := by
  obtain ⟨π,e⟩ := (inferInstance : v.asIdeal.IsPrincipal).principal
  change v.asIdeal = Ideal.span {π} at e
  rw [e, Ideal.mem_span_singleton] at h
  obtain ⟨b,rfl⟩ := h
  refine ⟨_,_,rfl,e.symm, ?_⟩
  rw [e, Ideal.mem_span_singleton]
  intro g
  have hp : IsUnit π := ha _ (mul_dvd_mul_left π g)
  exact v.toPrime.isPrime.ne_top (e.trans (Ideal.span_singleton_eq_top.mpr hp))

lemma oddAt {a : 𝓞 K} (ha : Squarefree a) {v : FPlace K} (h : a ∈ v.asIdeal) :
    (sc (a : K)).OddAt v := by
  obtain ⟨π,b,rfl,e,hb⟩ := factor ha h
  rw [OddAt, map_sc, parity_sc, v.val_algebraMap]
  change ((log (v.toPrime.valuation K (algebraMap (𝓞 K) K _)) : ℤ) : ZMod 2) ≠ 0
  rw [v.toPrime.valuation_of_algebraMap, map_mul,
    v.toPrime.intValuation_singleton (left_ne_zero_of_mul ha.ne_zero) e.symm,
    (v.toPrime.intValuation_eq_one_iff_mem_primeCompl _).mpr hb, mul_one, log_exp]
  norm_num

end Parity

variable [Places K]

private lemma place {a : 𝓞 K} {p : Nat.Primes}
    (h : p.val ∣ (Algebra.norm ℤ a).natAbs) :
    ∃ v : FPlace K, v.p = p ∧ a ∈ v.asIdeal := by
  rw [← Ideal.absNorm_span_singleton] at h
  obtain ⟨P,hP,e,ha⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' p.prop _ h
  obtain ⟨v,hv⟩ := FPlace.equivPrime.surjective ⟨P,inferInstance,Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  have he : v.asIdeal = P := congrArg _ hv
  refine ⟨v, Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.prop p.prop).mp ?_), ?_⟩
  · rw [← v.natCast_mem, he, ← map_natCast (algebraMap ℤ (𝓞 K)), ← Ideal.mem_under, e]
    exact Ideal.mem_span_singleton_self _
  · rwa [he, ← Ideal.dvd_span_singleton]

/-- Square-norm classes supported to odd order on at most one degree-one
place over each p are in fact represented by norm-one units. Here *all*
places over p except perhaps that one must have even order.

We take an integral squarefree representative a, by cancelling square
factors. With PID, a has odd order wherever it's a nonunit locally
(`oddAt`: factor out one global prime element). Now any p dividing
its norm N(a) would yield such a place v dividing a. Thus v would
have degree one, and be the only place over p dividing a. Hence
p exactly divides N(a), contradicting square norm. -/
lemma mem_badge [IsPrincipalIdealRing (𝓞 K)] {ξ : Sq K} (h : norm ℚ ξ = 0)
    (exception : ∀ (p : Nat.Primes) (v w : FPlace K),
      v.p = p → w.p = p → ξ.OddAt v → ξ.OddAt w → v.q = p.val ∧ v = w) :
    ξ ∈ badge K := by
  obtain ⟨a,ha,rfl⟩ := ξ.squarefree_rep
  refine ⟨?_,h⟩
  suffices g : IsUnit a from ⟨.ofMul g.unit,unitClass_apply _⟩
  rw [norm_sc, sc_eq_zero, ← Algebra.coe_norm_int, Rat.isSquare_intCast_iff] at h
  apply Ideal.span_singleton_eq_top.mp
  rw [← Ideal.absNorm_eq_one_iff, Ideal.absNorm_span_singleton]
  by_contra ne
  obtain ⟨p,hp⟩ : ∃ p : Nat.Primes, p.val ∣ (Algebra.norm ℤ a).natAbs := by
    obtain ⟨p,hp,g⟩ := Nat.exists_prime_and_dvd ne
    exact ⟨⟨p,hp⟩,g⟩
  obtain ⟨v,hvp,hv⟩ := place hp
  obtain ⟨π,b,rfl,e,hb⟩ := factor ha hv
  have odd := oddAt ha hv
  have en := (exception p v v hvp hvp odd odd).1
  rw [v.q_eq, ← e, Ideal.absNorm_span_singleton] at en
  have dbl : p.val * p.val ∣ (Algebra.norm ℤ (π*b)).natAbs := by
    obtain ⟨c,hc⟩ := h.map Int.natAbsHom
    change (Algebra.norm ℤ (π*b)).natAbs = _ at hc
    rw [hc] at hp ⊢
    have pc := or_self_iff.mp (p.prop.dvd_mul.mp hp)
    exact mul_dvd_mul pc pc
  rw [map_mul, Int.natAbs_mul, en, mul_dvd_mul_iff_left p.prop.ne_zero] at dbl
  obtain ⟨w,hwp,hw⟩ := place dbl
  exact hb ((exception p v w hvp hwp odd (oddAt ha (Ideal.mul_mem_left _ _ hw))).2 ▸ hw)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Sq
