module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion

/-!
# Matching arbitrary choices of completions

Like `Completions.idx` but with independent ambient `Places` instance.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD

variable {K : Type} [Field K]

private lemma exists_equiv
    {F E : Type} [NormedField F] [CompleteSpace F] [Algebra K F]
      [NormedField E] [CompleteSpace E] [Algebra K E]
    (hF : DenseRange (algebraMap K F)) (hE : DenseRange (algebraMap K E))
    (h : ∀ x, ‖algebraMap K F x‖ = ‖algebraMap K E x‖) :
    ∃ e : F ≃ₐ[K] E, ∀ x, ‖e x‖ = ‖x‖ := by
  obtain ⟨f, hf, hc⟩ := exists_extend_norm _ hF _ (fun x => (h x).symm)
  refine ⟨AlgEquiv.ofBijective ⟨f,hc⟩ ⟨f.injective, fun y => ?_⟩, hf⟩
  exact hE.induction_on (p := fun y => y ∈ Set.range f) y
    (AddMonoidHomClass.isometry_of_norm f hf).isClosedEmbedding.isClosed_range
    (fun x => ⟨_, hc x⟩)

section
variable {F E : Type} [NormedField F] [NormedField E]

private lemma finrank_eq
    (e : F ≃+* E) (h : ∀ x, ‖e x‖ = ‖x‖)
    (k : Type) [NontriviallyNormedField k] [NormedAlgebra k F] [NormedAlgebra k E]
    (d : DenseRange ((↑) : ℚ → k)) :
    Module.finrank k F = Module.finrank k E := by
  let e' : F ≃ₐ[k] E := { e with
    commutes' x :=
      congrFun (d.equalizer
        ((AddMonoidHomClass.isometry_of_norm e h).continuous.comp
          (continuous_algebraMap k F)) (continuous_algebraMap k E)
        (by ext; simp only [Function.comp_apply, map_ratCast])) x }
  exact e'.toLinearEquiv.finrank_eq

private lemma pAdic_finrank_eq
    (e : F ≃+* E) (h : ∀ x, ‖e x‖ = ‖x‖)
    {p q : Nat.Primes} [NormedAlgebra ℚ_[p] F] [NormedAlgebra ℚ_[q] E]
    (he : p = q) :
    Module.finrank ℚ_[p] F = Module.finrank ℚ_[q] E := by
  subst q
  exact finrank_eq e h _ (Padic.denseRange_ratCast _)

end

variable [NumberField K] [Places K]

namespace FiniteLocal

variable {v : FPlace K} (L : FiniteLocal v.toPrime)

lemma norm_algebraMap (x : K) :
    ‖algebraMap K L.F x‖ = v.abs x := by
  let f := algebraMap K L.F
  let a := (NormedField.toAbsoluteValue _).comp f.injective
  have hp : a (L.p.val : K) = (L.p.val : ℝ)⁻¹ := by
    change ‖f _‖ = _
    rw [map_natCast,← map_natCast (algebraMap ℚ_[L.p] L.F),norm_algebraMap',Padic.norm_p]
  have hn : IsNonarchimedean a := by
    intro x y
    change ‖f (x+y)‖ ≤ _
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  obtain ⟨w,h⟩ := FPlace.exists_abs a hn L.p hp
  have small (y : K) : w.abs y ≤ 1 ↔ v.abs y ≤ 1 := by
    rw [h]
    exact (L.place y).trans (v.norm_le_one_iff y).symm
  have tiny (y : K) : w.abs y < 1 ↔ v.abs y < 1 := by
    by_cases hy : y = 0
    · subst y; simp
    rw [← not_le, ← not_le, ← inv_le_one₀ (w.abs.pos hy), ← inv_le_one₀ (v.abs.pos hy),
      ← map_inv₀, ← map_inv₀, small]
  have hv : w = v := by
    apply FPlace.asIdeal_injective
    ext
    rw [← FPlace.abs_lt_one_iff_mem, ← FPlace.abs_lt_one_iff_mem, tiny]
  subst w
  rw [h]; rfl

lemma p_eq : L.p = v.p := by
  refine Subtype.ext ((Nat.prime_dvd_prime_iff_eq L.p.prop v.p.prop).mp ?_)
  rw [← Padic.norm_natCast_lt_one_iff, ← norm_algebraMap' L.F, map_natCast,
    ← map_natCast (algebraMap K L.F), norm_algebraMap, FPlace.abs_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.prop.one_lt)

private lemma exists_localEquiv :
    ∃ e : L.F ≃ₐ[K] v.Completion, ∀ x, ‖e x‖ = ‖x‖ := by
  let : CompleteSpace L.F := FiniteDimensional.complete ℚ_[L.p] _
  exact exists_equiv L.dense v.dense L.norm_algebraMap

def localEquiv : L.F ≃ₐ[K] v.Completion :=
  L.exists_localEquiv.choose

lemma localEquiv_norm (x : L.F) : ‖L.localEquiv x‖ = ‖x‖ :=
  L.exists_localEquiv.choose_spec x

lemma degree_eq : L.degree = v.localDegree :=
  pAdic_finrank_eq L.localEquiv.toRingEquiv L.localEquiv_norm L.p_eq

end FiniteLocal

namespace InfiniteLocal

variable {v : IPlace K} (L : InfiniteLocal v.toInfinite)

private lemma exists_localEquiv :
    letI := L.rc; letI := L.alg
    ∃ e : L.F ≃ₐ[K] v.Completion, ∀ x, ‖e x‖ = ‖x‖ := by
  let := L.rc; let := L.alg
  exact exists_equiv L.dense v.dense fun x => (L.place x).trans (v.norm_eq x).symm

def localEquiv :
    letI := L.rc; letI := L.alg
    L.F ≃ₐ[K] v.Completion :=
  L.exists_localEquiv.choose

lemma localEquiv_norm (x : L.F) :
    letI := L.rc; letI := L.alg
    ‖L.localEquiv x‖ = ‖x‖ :=
  L.exists_localEquiv.choose_spec x

lemma finrank_eq :
    letI := L.rc
    Module.finrank ℝ L.F = v.localDegree := by
  let := L.rc; let := L.alg
  exact Abelian.finrank_eq L.localEquiv.toRingEquiv L.localEquiv_norm ℝ Rat.denseRange_cast

end InfiniteLocal

@[expose] def placeEquivIndex : Place K ≃ PlaceIndex K :=
  let e : Place K ≃ (FPlace K ⊕ IPlace K) :=
    ⟨Place.toSum, Sum.elim Place.finite Place.infinite,
      by rintro (_|_) <;> rfl, by rintro (_|_) <;> rfl⟩
  e.trans (Equiv.sumCongr FPlace.equivPrime IPlace.equivInfinite)

namespace Completions

variable (C : Completions K)

@[expose] def localEquiv : (v : Place K) →
    (C.atPlace (placeEquivIndex v)).F ≃ₐ[K] v.Completion
  | .finite v => (C.finite v.toPrime).localEquiv
  | .infinite v => (C.infinite v.toInfinite).localEquiv

lemma localEquiv_norm (v : Place K) (x) : ‖C.localEquiv v x‖ = ‖x‖ := by
  cases v with
  | finite v => exact (C.finite v.toPrime).localEquiv_norm x
  | infinite v => exact (C.infinite v.toInfinite).localEquiv_norm x

lemma localDegree_eq (v : Place K) :
    (C.atPlace (placeEquivIndex v)).degree = v.localDegree := by
  cases v with
  | finite v => exact (C.finite v.toPrime).degree_eq
  | infinite v => exact (C.infinite v.toInfinite).finrank_eq

end Completions

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
