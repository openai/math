module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LevelTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Different
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Induction formula for completed conductor

At level L/K, define a weight on the group summing lower ramification
depths over primes of L. Its total is log norm of the different (Hilbert);
its pairing with dimension minus character is the log conductor.
Consequently

    completed log conductor = (dim * log |disc(L)| - ∑ weight * character) / [L:K].

The weight is central and restricts under change of base within L,
so this is visibly stable under induction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open NumberField IsDedekindDomain Filter Module
open BSD.Common.Herbrand

namespace BSD

variable {K : Type} [Field K] [NumberField K] [Places K]

namespace FPlace

lemma eventually_multiplicity {I : Ideal (𝓞 K)} (h : I ≠ ⊥) :
    ∀ᶠ v : FPlace K in cofinite, multiplicity v.asIdeal I = 0 := by
  have hv : ∀ᶠ v : FPlace K in cofinite, ¬ v.asIdeal ∣ I := by
    simp only [eventually_cofinite, not_not]
    change (equivPrime ⁻¹' {v | v.asIdeal ∣ I}).Finite
    exact (Ideal.finite_factors h).preimage (equivPrime (K := K)).injective.injOn
  exact hv.mono fun _ => multiplicity_eq_zero_of_not_dvd

lemma hasSum_log_absNorm {I : Ideal (𝓞 K)} (h : I ≠ ⊥) :
    HasSum (fun v : FPlace K ↦ Real.log v.q * multiplicity v.asIdeal I)
      (Real.log I.absNorm) := by
  have hf := eventually_cofinite.mp (eventually_multiplicity h)
  have hh := Ideal.finprod_heightOneSpectrum_pow_multiplicity h
  rw [← finprod_comp_equiv equivPrime] at hh
  change ∏ᶠ v : FPlace K, v.asIdeal ^ multiplicity v.asIdeal I = I at hh
  let s := hf.toFinset
  have h0 (v : FPlace K) (hv : v ∉ s) : multiplicity v.asIdeal I = 0 := by
    simpa [s] using hv
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s)] at hh
  · conv => arg 2; rw [← hh, map_prod, Nat.cast_prod]
    simp_rw [map_pow, ← q_eq, Nat.cast_pow]
    rw [Real.log_prod]
    · simp_rw [Real.log_pow, mul_comm _ (Real.log _)]
      exact hasSum_sum_of_ne_finset_zero (fun v hv ↦ by simp [h0 v hv])
    · exact fun v _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr
        (zero_lt_one.trans v.one_lt_q).ne')
  · intro v hv
    exact not_not.mp fun h' ↦ hv (by simp [h0 v h'])

end FPlace

namespace Common

variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

omit [Places K] [NumberField K] in
lemma jump_smul (w : FPlace L) (σ g : Gal(L/K)) :
    jump ((σ • w).lower K) (σ * g * σ⁻¹) = jump (w.lower K) g := by
  apply congrArg sInf
  ext n
  change (MulAut.conj σ).toMonoidHom g ∉ _ ↔ _
  rw [FPlace.lower_smul, Subgroup.mem_map_iff_mem
    (f := (MulAut.conj σ).toMonoidHom) (MulAut.conj σ).injective]
  rfl

def jumpWeight (g : Gal(L/K)) : ℝ :=
  ∑' w : FPlace L, Real.log w.q * jump (w.lower K) g

omit [Places K] in
lemma jumpWeight_conj (g σ : Gal(L/K)) :
    jumpWeight (σ * g * σ⁻¹) = jumpWeight g := by
  rw [jumpWeight, ← (MulAction.toPerm σ).tsum_eq]
  simp [jump_smul, FPlace.q_smul, jumpWeight]

variable [IsGalois K L]

lemma hasSum_jumpWeight (g : Gal(L/K)) :
    HasSum (fun w : FPlace L ↦ Real.log w.q * jump (w.lower K) g) (jumpWeight g) := by
  apply (summable_of_hasFiniteSupport _).hasSum
  have h : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  change ∀ᶠ w : FPlace L in cofinite, _ = 0
  filter_upwards [FPlace.eventually_multiplicity h] with w hw
  rw [FPlace.hilbert, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)] at hw
  simp [hw]

def logDisc (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)|

theorem logDisc_tower :
    logDisc L = (∑ g : Gal(L/K), jumpWeight g) + finrank K L * logDisc K := by
  have h : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hh : Real.log (differentIdeal (𝓞 K) (𝓞 L)).absNorm =
      ∑ g : Gal(L/K), jumpWeight g := by
    apply (FPlace.hasSum_log_absNorm h).unique
    simp_rw [FPlace.hilbert, Nat.cast_sum, Finset.mul_sum]
    exact hasSum_sum (fun g _ ↦ hasSum_jumpWeight g)
  have hx := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  have hn : ((discr L).natAbs : ℝ) ≠ 0 := by simp [discr_ne_zero]
  rw [hx, Nat.cast_mul, Nat.cast_pow, mul_ne_zero_iff] at hn
  rw [logDisc, logDisc, ← Int.cast_abs, ← Int.cast_abs,
    ← Nat.cast_natAbs, ← Nat.cast_natAbs,
    hx, Nat.cast_mul, Nat.cast_pow, Real.log_mul hn.1 hn.2, Real.log_pow, hh]

def ArtinRep.logCompleted (A : ArtinRep K) : ℝ :=
  A.logConductor + A.dim * logDisc K

lemma ArtinRep.logCompleted_congr (A B : ArtinRep K) (h : A.character = B.character) :
    A.logCompleted = B.logCompleted := by
  have ha := ArtinRep.conj_dual A
  have hb : ArtinRep.Conj A.dual B := by intro g; rw [← h]; exact ha g
  rw [ArtinRep.logCompleted, ArtinRep.logCompleted, ← ha.logConductor,
    hb.logConductor, ← ha.dim, hb.dim]

namespace FiniteRep

variable (U : FiniteRep ℂ Gal(L/K))

theorem logConductor_artin :
    finrank K L * (U.artin.logConductor : ℂ) =
      ∑ g, jumpWeight g * (U.dim - U.character g : ℂ) := by
  have hr := (hasSum_sum (s := Finset.univ) fun (g : Gal(L/K)) _ ↦
    (Complex.hasSum_ofReal.mpr (hasSum_jumpWeight g)).mul_right (U.dim - U.character g)).tsum_fiberwise
    (FPlace.below K)
  apply ((Complex.hasSum_ofReal.mpr U.artin.hasSum_logConductor').mul_left (finrank K L : ℂ)).unique
  convert! hr using 1
  funext v
  change _ = ∑' w : {w : FPlace L // w.below K = v}, _
  rw [tsum_fintype, ← v.sum_ramification_inertia L, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  have hq : Real.log w.val.q = w.val.inertiaDeg K * Real.log v.q := by
    rw [w.val.q_eq_pow K, w.2, Nat.cast_pow, Real.log_pow]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_mul, mul_assoc,
    ← Finset.mul_sum, ← U.conductorExp_jump w.val w.2, hq]
  ring

theorem logCompleted_artin :
    finrank K L * (U.artin.logCompleted : ℂ) =
      U.dim * (logDisc L : ℂ) - ∑ g, jumpWeight g * U.character g := by
  rw [logDisc_tower (K := K), ArtinRep.logCompleted, show U.artin.dim = U.dim from rfl]
  push_cast
  rw [mul_add, logConductor_artin]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

variable (K) {F : Type} [Field F] [NumberField F] [Places F]
  [Algebra K F] [Algebra F L] [IsScalarTower K F L] [IsGalois F L]

lemma logCompleted_artin_coind (V : FiniteRep ℂ Gal(L/F)) :
    (V.artin.coind K).logCompleted = V.artin.logCompleted := by
  rw [← ArtinRep.logCompleted_congr _ _ (V.character_artin_galCoind K)]
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (show (finrank K L : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr finrank_pos.ne')
  have hc (g σ : Gal(L/K)) :
      (jumpWeight (σ⁻¹ * g * σ) : ℂ) = jumpWeight g :=
    congrArg _ (by simpa using jumpWeight_conj g σ⁻¹)
  rw [logCompleted_artin, ← finrank_mul_finrank K F L, Nat.cast_mul,
    mul_assoc, logCompleted_artin, dim_galCoind, character_galCoind,
    Representation.sum_mul_induceCharacter _ (AlgEquiv.restrictScalars_injective K) _ _ hc,
    index_gal, mul_sub, ← mul_assoc, Nat.cast_mul]
  rfl

end FiniteRep

namespace ArtinRep

variable (K) {F : Type} [Field F] [NumberField F]

theorem logCompleted_coind [Places F] [Algebra K F] (A : ArtinRep F) :
    (A.coind K).logCompleted = A.logCompleted := by
  obtain ⟨E,_,_,_,_,_,_,_,U,rfl⟩ := A.exists_artin_over K
  let := Places.canonical E
  exact U.logCompleted_artin_coind K

theorem logConductor_coind' [Places F] (A : ArtinRep F) :
    (A.coind ℚ).logConductor =
      A.dim * Real.log |(NumberField.discr F : ℝ)| + A.logConductor := by
  rw [add_comm, ← logDisc, ← logCompleted, ← logCompleted_coind ℚ A, logCompleted]
  simp [logDisc]

theorem logConductor_coind_triv' :
    ((triv F).coind ℚ).logConductor = Real.log |(NumberField.discr F : ℝ)| := by
  let := Places.canonical F
  simp [logConductor_coind']

end ArtinRep

end Common
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
