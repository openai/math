module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.PrincipalDefs
import OAI.NumberTheory.Transcendence.Arith.Prime.Density
import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal
import OAI.NumberTheory.Transcendence.Arith.CFT.Dual
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory

/-!
# Principal primes

Here we source the principal degree-one primes used in Chapter 2. Rather than
using the Hilbert class field, we use character orthogonality and the analytic
theory of Hecke L-functions via `OAI.NumberTheory.Transcendence.Arith.PrimeDensity` directly.

Application to an annihilator modeled on
`OAI.NumberTheory.Transcendence.Arith.CFT.UpperNorm.assemblyStep` in
`Transcendence.Arith.Prime.Chebotarev`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Filter OAI.NumberTheory.Transcendence.Arith PrimeDensity CFT

variable {K : Type} [Field K] [NumberField K]

/-- In the idèle group, every open subgroup containing the principal idèles
also contains uniformizers for infinitely many degree-one primes. -/
private lemma frequently_varpi_mem (U : Subgroup (Idele K)) (hu : IsOpen (U : Set (Idele K)))
    (hd : Idele.diag.range ≤ U) :
    ∃ᶠ v : FinPlace K in cofinite, v.deg = 1 ∧ varpi v ∈ U := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have : U.FiniteIndex := Idele.finiteIndex hu hd
  let A := Hecke.ann U
  have hpos : 0 < Nat.card A := by
    have hc : Nat.card A = U.index := Hecke.card_ann hu hd
    rw [hc]
    exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have : Finite A := (Nat.card_pos_iff.mp hpos).2
  have hm := orthogonality A.subtype A.subtype_injective 1
  have hne : (Nat.card A : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ((hm.degreeOne (by intro; split <;> simp)).frequently (inv_ne_zero hne)).mono ?_
  intro v hv
  simp only [ite_ne_right_iff] at hv
  refine ⟨hv.1, ?_⟩
  by_contra h
  obtain ⟨ψ, hψ, hne⟩ := Hecke.separates hu hd h
  exact hne (hv.2.1 ⟨ψ, Hecke.mem_ann.mpr hψ⟩)

public theorem hasPrincipalPrimes : HasPrincipalPrimes := by
  intro K _ _ n
  have h := frequently_varpi_mem (K := K) Idele.classMap.ker
    (by rw [Idele.ker_classMap]; exact Subgroup.isOpen_mono le_sup_left (Idele.isOpen_level ∅))
    (by rw [Idele.ker_classMap]; exact le_sup_right)
  have ht : Tendsto (fun v : FinPlace K => v.resPrime.val) cofinite cofinite :=
    fun _ hs => Set.Finite.preimage' hs fun p _ => FinPlace.finite_resPrime K p
  rw [Nat.cofinite_eq_atTop] at ht
  obtain ⟨v, ⟨hd, hv⟩, hn⟩ := (h.and_eventually (ht.eventually (eventually_gt_atTop n))).exists
  have hdeg : v.e = 1 ∧ v.f = 1 := mul_eq_one.mp hd
  refine ⟨v, ?_, hdeg.1, ?_⟩
  · rw [MonoidHom.mem_ker, varpi, Idele.classMap_single,
      v.ord_uniformizer, zpow_one, ClassGroup.mk0_eq_one_iff] at hv
    exact hv
  · rw [v.absNorm_eq, hdeg.2, pow_one]
    exact ⟨v.resPrime.property, hn⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
