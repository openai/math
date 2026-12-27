module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Template
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Characters
import Mathlib.FieldTheory.IsSepClosed

/-!
# Building runs from representations

Including cyclotomic exclusion in the pure weight-one case
(Cayley-Hamilton at one Frobenius).
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open BSD Filter Transfer NumberField
open scoped Abelian

/-! ## Mixed implies quality -/

section

variable {K : Type} [Field K] [NumberField K] [Places K]
  {V : Rho (GalAbs K)}
  {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
  {E : IntermediateField ℚ ℂ} {α : ℝ} {w : ℕ}

local notation "Pure" => IsPure (standard K)
local notation "Mixed" => IsMixed (standard K)

lemma IsMixed.quality (h : Mixed ℓ E α V) : Quality (standard K) ℓ E α V where
  finite := h.finite
  nonneg := h.nonneg
  weak := h.weak
  unram := h.unram
  small := by
    refine ⟨V.dim + 1, by positivity, ?_⟩
    filter_upwards [h.mixedAt] with v hv
    rw [Function.comp_apply, ← Rho.sum_roots]
    refine ⟨hv.sum_mem, IsIntegral.multiset_sum hv.integral, fun σ ↦ (hv.norm_sum_le σ).trans ?_⟩
    rw [Rho.card_roots]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma IsPure.quality (h : Pure ℓ E w V) : Quality (standard K) ℓ E (w/2) V :=
  h.isMixed.quality

end

/-! ## Rank and spectral test -/

namespace Rho

variable {G : Type} [Group G]

private lemma trace_le (V : Rho G) :
    translates V.char ≤ (Representation.Coeff.T V.ρ).range := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨V.ρ g, funext fun h =>
    (Representation.Coeff.T_rho ..).trans (V.char_mul_comm h g)⟩

lemma translates_finite (V : Rho G) :
    Module.Finite ℂ (translates V.char) :=
  Module.Finite.of_injective (Submodule.inclusion V.trace_le) (Submodule.inclusion_injective _)

lemma rank_le (V : Rho G) :
    Module.finrank ℂ (translates V.char) ≤ V.dim ^ 2 := by
  rw [dim, sq, ← Module.finrank_linearMap]
  exact (Submodule.finrank_mono V.trace_le).trans (LinearMap.finrank_range_le _)

open Polynomial

lemma root_of_mem_translates (V : Rho G) (χ : G →* ℂ)
    (h : (χ : G → ℂ) ∈ translates V.char) (g : G) :
    χ g ∈ V.roots g := by
  obtain ⟨y, hy⟩ := V.trace_le h
  have H (i : ℕ) : LinearMap.trace ℂ V (V.ρ g ^ i * y) = χ g ^ i := by
    rw [← map_pow, ← map_pow]
    exact congrFun hy (g^i)
  refine (mem_roots (V.ρ g).charpoly_monic.ne_zero).mpr ?_
  have hm (p : ℂ[X]) : p.eval (χ g) = LinearMap.trace ℂ V (aeval (V.ρ g) p * y) := by
    simp [eval_eq_sum_range, aeval_eq_sum_range, Finset.sum_mul, H]
  rw [IsRoot, hm, LinearMap.aeval_self_charpoly, zero_mul, map_zero]

end Rho

lemma IsPure.excludes
    {K : Type} [Field K] [NumberField K] [Places K]
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {E : IntermediateField ℚ ℂ}
    {w : ℕ} {V : Rho (GalAbs K)} (h : IsPure (standard K) ℓ E w V)
    (n : ℕ) (hn : 2 * n ≠ w) :
    ((cyclo K ℓ ^ n : _ →* ℂ) : _ → ℂ) ∉ translates V.char := by
  intro he
  obtain ⟨v,hv,hv'⟩ := ((FPlace.tendsto_p.eventually
    (eventually_cofinite_ne ℓ)).and h.pureAt).exists
  have hm := hv'.norm _ (V.root_of_mem_translates _ he v.arithFrob) (.id ℂ)
  have he' : (v.q : ℝ) ^ (n : ℝ) = (v.q : ℝ) ^ ((w : ℝ)/2) := by
    simpa [cyclo_frob v hv] using! hm
  have hs : StrictMono (fun x : ℝ ↦ (v.q : ℝ) ^ x) :=
    fun _ _ ↦ Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast v.one_lt_q)
  exact hn (by exact_mod_cast (show (2 : ℝ) * n = w by linarith [hs.injective he']))

/-! ## Run -/

namespace Transfer

section

lemma exists_aut_of_joint {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra F ℂ]
    [Algebra.IsAlgebraic F E] (i j : E →ₐ[F] ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (i x) = j x := by
  let B := algebraicClosure F ℂ
  have hm (f : E →ₐ[F] ℂ) (x) : f x ∈ B :=
    mem_algebraicClosure_iff.mpr ((Algebra.IsIntegral.isIntegral x).map f).isAlgebraic
  let i' : E →ₐ[F] B := i.codRestrict B.toSubalgebra (hm _)
  let j : E →ₐ[F] B := j.codRestrict B.toSubalgebra (hm _)
  let : Algebra E B := i'.toRingHom.toAlgebra
  have : IsScalarTower F E B := .of_algebraMap_eq (fun x => (i'.commutes x).symm)
  let e := AlgEquiv.ofBijective (j.liftNormal B) (AlgHom.normal_bijective F B B _)
  obtain ⟨σ, hσ⟩ := BSD.Common.extend_aut (algebraMap B ℂ) (algebraMap B ℂ).injective e.toRingEquiv
  exact ⟨σ, fun x => (hσ (algebraMap E B x)).trans
    (congrArg (algebraMap B ℂ) (j.liftNormal_commutes B x))⟩

variable (E : IntermediateField ℚ ℂ) [NumberField E]

lemma exists_aut (i : E →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : E, σ x = i x :=
  exists_aut_of_joint (algebraMap E ℂ).toRatAlgHom i.toRatAlgHom

lemma exists_integer {z : ℂ} {C : ℝ} (hm : z ∈ E) (hi : IsIntegral ℤ z)
    (hs : ∀ τ : ℂ →+* ℂ, ‖τ z‖ ≤ C) :
    ∃ x : 𝓞 E, ((x : E) : ℂ) = z ∧ ∀ j : InfinitePlace E, j x ≤ C := by
  let y : E := ⟨z, hm⟩
  have hy : IsIntegral ℤ y :=
    (isIntegral_algHom_iff (algebraMap E ℂ).toIntAlgHom (algebraMap E ℂ).injective).mp hi
  refine ⟨⟨y, hy⟩, rfl, fun j => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_aut E j.embedding
  rw [← InfinitePlace.norm_embedding_eq, ← hτ]
  exact hs τ.toRingHom

end

lemma Quality.exists_run
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    {E : IntermediateField ℚ ℂ} [NumberField E]
    {α : ℝ} {V : Rho (GalAbs ℚ)}
    (h : Quality (standard ℚ) ℓ E α V)
    (hx : ∀ n : ℕ, ((cyclo ℚ ℓ ^ n : _ →* ℂ) : _ → ℂ) ∉ translates V.char)
    (σ : ℂ →+* ℂ) :
    ∃ (T : Template ℓ (GalAbs ℚ) E) (r : Run (standard ℚ) T),
      T.weight = α ∧ T.Z ≤ cost ℚ V.dim (Module.finrank ℚ E) α ∧
        ∀ᶠ v : FPlace ℚ in cofinite, σ (V.char v.arithFrob) = r.atPlace v := by
  obtain ⟨C, hC, hc⟩ := h.small
  let T : Template ℓ (GalAbs ℚ) E := {
    c := V.char
    χ := cyclo ℚ ℓ
    ι := σ.comp (algebraMap E ℂ)
    ιℓ := algebraMap E ℂ
    α := fun _ => α
    bound := C
    central := V.char_mul_comm
    weak := h.weak
    rank_finite := V.translates_finite
    excludes := hx
    nonneg := fun _ => h.nonneg
    bound_nonneg := hC.le }
  have hA : T.A = Module.finrank ℚ E * α := by
    change ∑ j : InfinitePlace E, (j.mult : ℝ) * α = _
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hZ : T.Z ≤ cost ℚ V.dim (Module.finrank ℚ E) α := by
    rw [Template.Z, hA, cost, Module.finrank_self, one_pow, one_mul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr V.rank_le)
      (mul_nonneg (Nat.cast_nonneg _) h.nonneg)

  have hu : ∀ᶠ v : FPlace ℚ in cofinite,
      v.p ≠ ℓ ∧ v.inertia ≤ V.ρ.ker ∧
      ∃ x : 𝓞 E, T.ιℓ x = V.char v.arithFrob ∧
        ∀ j : InfinitePlace E, j x ≤ C * (v.q : ℝ)^α := by
    filter_upwards [FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ), h.unram, hc]
      with v hv hv' hv''
    exact ⟨hv, hv', exists_integer E hv''.1 hv''.2.1 hv''.2.2⟩
  have hu' := eventually_cofinite.mp hu
  let S := hu'.toFinset
  have ok (v) (hv : v ∉ S) := not_not.mp (mt (hu'.mem_toFinset (a := v)).mpr hv)
  classical
  let r : Run (standard ℚ) T := {
    bad := S
    π := .id _
    val := fun v => if hv : v ∉ S then (ok v hv).2.2.choose else 0
    onto := Function.surjective_id
    cont := continuous_id
    cyclo := fun _ => rfl
    small := fun v hv => (ok v hv).1
    unram := by
      intro v hv i hi g
      change LinearMap.trace _ _ (V.ρ (i * g)) = _
      rw [map_mul, MonoidHom.mem_ker.mp ((ok v hv).2.1 hi), one_mul]; rfl
    frob := by
      intro v hv
      rw [_root_.dite_eq_left hv]
      exact (ok v hv).2.2.choose_spec.1
    growth := by
      intro v j
      split
      · rename_i hv
        exact (ok v hv).2.2.choose_spec.2 j
      · change j 0 ≤ _
        rw [map_zero]
        exact mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    zero := by intro v hv; rw [_root_.dite_eq_right (not_not.mpr hv)]
  }
  refine ⟨T, r, rfl, hZ, ?_⟩
  filter_upwards [r.bad.finite_toSet.eventually_cofinite_notMem] with v hv
  exact congrArg σ (r.frob v hv).symm

end Transfer

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
