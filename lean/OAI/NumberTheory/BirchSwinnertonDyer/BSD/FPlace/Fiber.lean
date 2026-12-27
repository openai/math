module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Finite places over a given finite place
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] [Places K]

theorem asIdeal_injective : Function.Injective (asIdeal (K := K)) :=
  fun _ _ h => equivPrime.injective (HeightOneSpectrum.ext h)

variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
variable (w : FPlace L)
variable (K) in
theorem asIdeal_below : (w.below K).asIdeal = w.asIdeal.under (𝓞 K) := by
  simp only [below, asIdeal, toPrime, Equiv.apply_symm_apply]; rfl

theorem below_eq_iff (v : FPlace K) :
    w.below K = v ↔ w.asIdeal.LiesOver v.asIdeal :=
  ⟨fun h => ⟨h ▸ w.asIdeal_below K⟩,
   fun _ => asIdeal_injective ((w.asIdeal_below K).trans (Ideal.over_def _ _).symm)⟩

instance : w.asIdeal.LiesOver (w.below K).asIdeal := ⟨w.asIdeal_below K⟩

theorem mem_primesOverFinset (v : FPlace K) :
    w.asIdeal ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L) ↔ w.below K = v := by
  rw [IsDedekindDomain.mem_primesOverFinset_iff v.toPrime.ne_bot, below_eq_iff]
  exact and_iff_right (by infer_instance)

variable (L) in
def fiberEquiv (v : FPlace K) :
    {w : FPlace L // w.below K = v} ≃ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L) :=
  Equiv.ofBijective
    (fun w => ⟨w.val.asIdeal, (w.val.mem_primesOverFinset _).mpr w.prop⟩) (by
      refine ⟨fun _ _ h => Subtype.ext (asIdeal_injective (Subtype.mk.inj h)), ?_⟩
      rintro ⟨P,hP⟩
      obtain ⟨hp,h⟩ := (IsDedekindDomain.mem_primesOverFinset_iff v.toPrime.ne_bot _).mp hP
      have hbot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.toPrime.ne_bot P
      obtain ⟨w, hw⟩ := (equivPrime (K := L)).surjective ⟨P,hp,hbot⟩
      have e : w.asIdeal = P := congrArg HeightOneSpectrum.asIdeal hw
      subst P
      exact ⟨⟨w,(w.below_eq_iff v).mpr h⟩, rfl⟩)

instance (v : FPlace K) : Fintype {w : FPlace L // w.below K = v} :=
  Fintype.ofEquiv _ (fiberEquiv L v).symm

variable (K)

/-- Relative inertia degree. -/
abbrev inertiaDeg : ℕ := w.asIdeal.inertiaDeg (𝓞 K)

/-- Relative ramification index. -/
abbrev ramificationIdx : ℕ := w.asIdeal.ramificationIdx (𝓞 K)

theorem q_eq_pow : w.q = (w.below K).q ^ w.inertiaDeg K := by
  rw [q_eq, q_eq]
  exact (Ideal.absNorm_pow_inertiaDeg (w.below K).asIdeal w.asIdeal).symm

omit [Places K] in
theorem inertiaDeg_pos : 0 < w.inertiaDeg K := Ideal.inertiaDeg_pos _ _

omit [Places K] in
theorem ramificationIdx_pos : 0 < w.ramificationIdx K := Ideal.ramificationIdx_pos _ _

theorem q_below_le : (w.below K).q ≤ w.q :=
  calc
    _ ≤ (w.below K).q ^ w.inertiaDeg K := Nat.le_self_pow (w.inertiaDeg_pos K).ne' _
    _ = w.q := (w.q_eq_pow K).symm

variable {K} (L)

theorem sum_ramification_inertia (v : FPlace K) :
    ∑ w : {w : FPlace L // w.below K = v},
      w.val.ramificationIdx K * w.val.inertiaDeg K = Module.finrank K L := by
  let e : {w : FPlace L // w.below K = v} ≃ v.asIdeal.primesOver (𝓞 L) :=
    (fiberEquiv L v).trans (Equiv.subtypeEquivRight fun _ =>
      IsDedekindDomain.mem_primesOverFinset_iff v.toPrime.ne_bot _)
  let := Fintype.ofEquiv _ e
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem card_fiber_le (v : FPlace K) :
    Fintype.card {w : FPlace L // w.below K = v} ≤ Module.finrank K L := by
  rw [← v.sum_ramification_inertia L, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum (fun w _ => Nat.mul_pos
    (w.val.ramificationIdx_pos K) (w.val.inertiaDeg_pos K))

instance (v : FPlace K) : Nonempty {w : FPlace L // w.below K = v} := by
  by_contra! h
  exact Module.finrank_pos (R := K) (M := L) |>.ne (by
    rw [← v.sum_ramification_inertia L, Finset.univ_eq_empty, Finset.sum_empty])

variable (K)

theorem below_surjective : Function.Surjective (below K : FPlace L → FPlace K) :=
  fun v => let ⟨w⟩ := (inferInstance : Nonempty {w : FPlace L // w.below K = v})
           ⟨w.val,w.prop⟩

section Tower

variable {M : Type} [Field M] [NumberField M] [Places M]
  [Algebra K M] [Algebra L M] [IsScalarTower K L M]

-- Not simp: tower might not hold for a particular algebra structure.
theorem below_below (w : FPlace M) : (w.below L).below K = w.below K := by
  apply asIdeal_injective
  rw [asIdeal_below, asIdeal_below, asIdeal_below, Ideal.under_under]

omit [Places K] [NumberField K] in
theorem inertiaDeg_tower (w : FPlace M) :
    w.inertiaDeg K = (w.below L).inertiaDeg K * w.inertiaDeg L :=
  Ideal.inertiaDeg_tower _ _

omit [Places K] [NumberField K] in
theorem ramificationIdx_tower (w : FPlace M) :
    w.ramificationIdx K = (w.below L).ramificationIdx K * w.ramificationIdx L :=
  Ideal.ramificationIdx_tower _ _

end Tower

variable {K} (v : FPlace K)

@[simp] theorem below_self : v.below K = v := by
  apply asIdeal_injective
  rw [asIdeal_below]
  rfl

@[simp] theorem inertiaDeg_self : v.inertiaDeg K = 1 :=
  Nat.eq_of_mul_eq_mul_right (v.inertiaDeg_pos K) (by
    simpa only [below_self, one_mul] using (v.inertiaDeg_tower K K).symm)

@[simp] theorem ramificationIdx_self : v.ramificationIdx K = 1 :=
  Nat.eq_of_mul_eq_mul_right (v.ramificationIdx_pos K) (by
    simpa only [below_self, one_mul] using (v.ramificationIdx_tower K K).symm)

theorem norm_lt_one_iff (x : K) :
    ‖algebraMap K v.Completion x‖ < 1 ↔ v.toPrime.valuation K x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := v.norm_le_one_iff x⁻¹
  rw [map_inv₀, map_inv₀, norm_inv,
    inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero (algebraMap K v.Completion)).mpr hx)),
    inv_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero (v.toPrime.valuation K)).mpr hx))] at h
  exact not_le.symm.trans ((not_congr h).trans not_le)

theorem natCast_mem (n : ℕ) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ (v.p : ℕ) ∣ n := by
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K),
    ← norm_lt_one_iff]
  change ‖algebraMap K v.Completion (n : K)‖ < 1 ↔ _
  rw [map_natCast,
    ← map_natCast (algebraMap ℚ_[v.p] v.Completion), norm_algebraMap,
    norm_one, mul_one, Padic.norm_natCast_lt_one_iff]

theorem p_mem : ((v.p : ℕ) : 𝓞 K) ∈ v.asIdeal :=
  (v.natCast_mem _).mpr dvd_rfl

variable (K) {L} in
@[simp] theorem p_below : (w.below K).p = w.p := by
  have h (n : ℕ) : ((w.below K).p : ℕ) ∣ n ↔ (w.p : ℕ) ∣ n := by
    rw [← natCast_mem, ← natCast_mem, asIdeal_below, Ideal.mem_under, map_natCast]
  exact Subtype.ext (Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl))

theorem below_rat : v.below ℚ = ratPlace v.p :=
  v.p_below ℚ

theorem q_eq_p_pow : v.q = (v.p : ℕ) ^ v.inertiaDeg ℚ := by
  rw [v.q_eq_pow ℚ, below_rat]
  rfl

theorem tendsto_below (K' : Type) [Field K'] [NumberField K'] [Places K']
    [Algebra K' K] :
    Filter.Tendsto (below K' : FPlace K → _) Filter.cofinite Filter.cofinite :=
  Filter.Tendsto.cofinite_of_finite_preimage_singleton (fun v =>
    Set.finite_coe_iff.mp (inferInstance : Finite {w : FPlace K // w.below K' = v}))

theorem tendsto_p : Filter.Tendsto (p : FPlace K → _) Filter.cofinite Filter.cofinite :=
  (tendsto_below (K := K) ℚ).congr (fun v => v.below_rat)

instance : Infinite (FPlace K) :=
  Infinite.of_surjective (β := Nat.Primes) _ (below_surjective ℚ K)

instance : Countable (FPlace K) :=
  letI : Countable (FPlace ℚ) := inferInstanceAs (Countable Nat.Primes)
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv (below ℚ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace
