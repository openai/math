module

public import OAI.NumberTheory.ABC.Cost.UpperDefs
import OAI.NumberTheory.ABC.Cost.UpperLift
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Recovery from finite price comparison

Provides the residue comparison of §9 (`prices:residue`) in the form
of Recovery, suited to a one-sided proof. For the comparison we only
require recovery of the cold price on just one fixed integral tensor T,
augmented with a wire whose size can vary with residue characteristic p.
All other transfers needed in the application are *upper bounds* in
the residue field.

At our fixed (high) thermal parameter, the finite price comparison ProductFormulaAt
lets us select, at all but finitely many places, a sample
whose evaluation of T approximates the cold price to within 1. Moreover,
each sample is dominated by cold price on *all* integral tensors. From
these samples we get residue upper prices as in Lift. We take the thermal
parameter
  t := max (w * D) 1 * degree,
for width bound w and format size bound p^D. This way any lift of residue
zero has log cost per entry at most -(t/e) log p (ramification index e),
as negative as required to control the whole tensor. Our conclusion has no
unramified hypothesis and even works for arbitrary residue fields; for
the statement in terms of rational primes see `recovery_of_productFormulaAt`.

Notice t depends on the field degree, so no uniform threshold for
"all sufficiently large primes" as the field varies is asserted (nor
needed). There is no dependence-on-degree in the actual error bounds.
-/

namespace OAI.NumberTheory.ABC.Cost

open NumberField Filter OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K X : Type} [Field K] [NumberField K]
variable (H : ColdPrice K) (h : H.ProductFormulaAt (RingHom.id K))

include h in
/-- Cofinitely often, a sample approximates one chosen cold price. -/
lemma eventually_close [Finite X] (L : Layout Plane X) {T : X → K}
    (hi : ∀ x, IsIntegral ℤ (T x)) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v,
      H.val L T ≤ P.price.val L T + 1 := by
  rcases eq_or_ne T 0 with rfl | hT
  · exact .of_forall fun v => ⟨(h.sample_nonempty ht v).some, by simp⟩
  -- If there were infinitely many bad places, query ProductFormulaAt at
  -- sufficiently many of them. Each negative contribution is
  -- bounded away from zero; their sum eventually beats t * arch.
  rw [eventually_cofinite]
  by_contra bad
  let δ : ℝ := (Module.finrank ℚ K : ℝ)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by exact_mod_cast Module.finrank_pos)
  obtain ⟨m, hm⟩ := exists_nat_gt (t * Price.arch T / δ)
  obtain ⟨s, hs, e⟩ := Set.Infinite.exists_subset_card_eq bad m
  obtain ⟨P, hP⟩ := h L hT hi s ht
  refine hP.not_gt (lt_of_le_of_lt
    (add_le_add (Finset.sum_le_sum (g := fun _ => -δ) ?_) le_rfl) ?_)
  · intro v _
    have gap : (P v).price.real L T - H.real L T ≤ -1 := by
      by_contra! hg
      refine hs v.property ⟨P v, ?_⟩
      rw [H.val_eq_real _ hT, (P v).price.val_eq_real _ hT,
        ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]
      linarith only [hg]
    refine le_trans (mul_le_mul_of_nonneg_left gap v.val.place.weight_pos.le) ?_
    simpa using neg_le_neg v.val.place.inv_finrank_le_weight
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, e, nsmul_eq_mul]
  linarith only [(div_lt_iff₀ hδ).mp hm]

/-- Cost of an entry reducing to zero. -/
lemma log_av_le {v : FinPlace K} {t w : ℝ} {D : ℕ}
    (P : H.Sample (RingHom.id K) t v)
    (ht : 0 < t) (hbig : w * D * v.e ≤ t)
    (x : 𝓞 K) (hx : x ∈ v.asIdeal) :
    logBot (P.av (algebraMap _ K x)) ≤ ↑(-(w * Real.log ((v.resPrime.val ^ D : ℕ) : ℝ))) := by
  have bound : v.abv (x : K) ≤ v.step⁻¹ := by
    simpa using (v.mem_pow_iff x 1).mp (by rwa [pow_one])
  change logBot (P.av ((RingHom.id K) (x : K))) ≤ _
  rw [P.av_map]
  refine le_trans (logBot_mono (Real.rpow_nonneg (v.abv.nonneg _) _)
    (Real.rpow_le_rpow (v.abv.nonneg _) bound ht.le)) ?_
  have pos := inv_pos.mpr v.step_pos
  rw [logBot_of_ne_zero (Real.rpow_pos_of_pos pos _).ne', WithBot.coe_le_coe,
    Real.log_rpow pos, Real.log_inv, mul_neg, neg_le_neg_iff, Nat.cast_pow, Real.log_pow,
    ← v.step_pow_e, Real.log_pow, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hbig (Real.log_nonneg v.one_lt_step.le)

lemma eventually_unit_entry (T : X → 𝓞 K) :
    ∀ᶠ v : FinPlace K in cofinite,
      algebraMap _ K ∘ T ≠ 0 → ∃ x, T x ∉ v.asIdeal := by
  rcases eq_or_ne (algebraMap _ K ∘ T) 0 with hz | hn
  · simp [hz]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one hx)] with v hv _
  exact ⟨x, (v.abv_eq_one_iff _).mp hv⟩

include h in
/-- Upper price recovery for cofinitely many finite places v,
size bound p^D where p is the residue characteristic of v. -/
public theorem eventually_recovers [Finite X]
    (L : Layout Plane X) (T : X → 𝓞 K) (w : ℝ) (D : ℕ) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ {F : Type} [Field F] (red : 𝓞 K →+* F),
      RingHom.ker red = v.asIdeal → Function.Surjective red →
      ∃ R : UpperPrice F, R.Recovers w (v.resPrime.val ^ D) H red L T := by
  let t : ℝ := max (w * D) 1 * Module.finrank ℚ K
  have hmax := zero_lt_one.trans_le (le_max_right (w * D) 1)
  have ht : 0 < t := mul_pos hmax (by exact_mod_cast Module.finrank_pos)
  have hi : ∀ x, IsIntegral ℤ ((algebraMap _ K ∘ T) x) := fun x => (T x).property
  filter_upwards [eventually_close H h L hi ht, eventually_unit_entry T]
    with v hP hnz F _ red ker surj
  obtain ⟨P, hP⟩ := hP
  have kernel (x) : red x = 0 ↔ x ∈ v.asIdeal := by rw [← ker]; rfl
  refine Lift.exists_recovers P surj ?_ ?_ ?_ hP
  · intro x hx
    have hv := (v.abv_eq_one_iff x).mpr ((kernel x).not.mp hx)
    change P.av ((RingHom.id K) (x : K)) = 1
    rw [P.av_map, hv, Real.one_rpow]
  · intro x hx
    refine log_av_le H P ht ?_ x ((kernel x).mp hx)
    have he : v.e ≤ Module.finrank ℚ K :=
      (Nat.le_mul_of_pos_right _ v.f_pos).trans v.place.deg_le_finrank
    exact mul_le_mul (le_max_left ..) (by exact_mod_cast he) (by positivity) hmax.le
  · intro hz
    obtain ⟨x, hx⟩ := hnz hz
    exact Function.ne_iff.mpr ⟨x, (kernel _).not.mpr hx⟩

include h in
/-- Residue upper price recovery follows from finite price comparison
at the identity on K. -/
public theorem recovery_of_productFormulaAt : Recovery H := by
  intro X _ L T w D
  have hcoe := (eventually_recovers H h L T w D).filter_mono
    (comap_cofinite_le fun v => v.resPrime.val)
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [eventually_comap.mp hcoe] with p hp _ red
  have prime : p.Prime := Fact.out
  have pmem : (p : 𝓞 K) ∈ RingHom.ker red := by simp
  have nb : RingHom.ker red ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at pmem
    exact prime.ne_zero (by exact_mod_cast pmem)
  let v : FinPlace K := ⟨_, RingHom.ker_isPrime red, nb⟩
  have res := (v.prime_mem_iff _ prime).mp pmem
  simpa only [res] using hp v res red rfl (ZMod.ringHom_surjective red)

end OAI.NumberTheory.ABC.Cost
