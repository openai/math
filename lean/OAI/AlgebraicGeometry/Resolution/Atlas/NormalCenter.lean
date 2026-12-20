module

public import OAI.AlgebraicGeometry.Resolution.Atlas.Basic
public import OAI.RingTheory.IdealClosure
import Mathlib.RingTheory.Polynomial.RationalRoot
import OAI.AlgebraicGeometry.Resolution.Atlas.ResolvingCenter
import OAI.AlgebraicGeometry.Blowup.LocalRings
import OAI.RingTheory.CommonField.FiniteGeneration
import OAI.RingTheory.LocalAlgebra.Factorial

/-!
# Integrally closed powers

The output ideal from atlas resolution can be replaced by a sufficiently high power,
whose every power is then integrally closed. Indeed, an element integral over a power
belongs to its extension on the blowup (the extension ideal is invertible and the
blowup is normal). This suffices for high powers by the saturation criterion.
-/

open OAI.RingTheory OAI.RingTheory.CommonField OAI.RingTheory.LocalAlgebra
open OAI.AlgebraicGeometry.Blowup

universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

open Graded
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {A : Subalgebra k K} {M : Submodule k K}

/-- An element integral over the d-th power belongs on each blowup chart. -/
private lemma mem_extended_pow
    (hle : M ≤ A.toSubmodule)
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], IsPoint A M R → IsIntegrallyClosed R)
    {d : ℕ} {x g : A} (hx : IntegralOverIdeal (ideal A M ^ d) x)
    (hg : g ∈ ideal A M) (hg0 : (g : K) ≠ 0) :
    (x : K) / (g : K) ^ d ∈ chart A M g := by
  apply mem_of_mem_localizationOf
  intro R _ hR
  have hg' := mem_ideal.mp hg
  have := h R (IsPoint.of_localization_of_mem_extendSpan hR hg' hg0)
  obtain ⟨hAR, he⟩ := (chart_le_iff_generator hg' hg0).mp hR.le
  let f := Subalgebra.inclusion hAR
  have he' : ideal R M = Ideal.span {f g} :=
    (ideal_eq_span_singleton_iff (fun _ hz => hAR (hle hz)) (f g)).mpr he
  have fg0 : f g ≠ 0 := fun e => hg0 (congrArg Subtype.val e)
  have hx' : f x ∈ Ideal.span {f g ^ d} := by
    apply integrallyClosed_principal (pow_ne_zero d fg0)
    apply hx.map_le f.toRingHom
    change (ideal A M ^ d).map (Subalgebra.inclusion hAR) ≤ _
    rw [Ideal.map_pow, map_ideal hAR hle, he', Ideal.span_singleton_pow]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx'
  have : (x : K) = (g : K) ^ d * y := congrArg Subtype.val hy
  rw [this, mul_div_cancel_left₀ _ (pow_ne_zero _ hg0)]
  exact y.prop

private lemma integrallyClosed_large_pow [IsNoetherianRing A] (hle : M ≤ A.toSubmodule) (hs : Stable A M)
    (hne : M ≠ 0)
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], IsPoint A M R → IsIntegrallyClosed R) :
    ∃ N, ∀ d ≥ N, IsIntegrallyClosedIdeal (ideal A M ^ d) := by
  obtain ⟨N, hN⟩ := eventually_mem_pow_of_generators _ ((ideal_ne_bot hle).mpr hne)
  refine ⟨N, fun d hd x hx => hN _ (Ideal.span_eq _) d hd x ?_⟩
  intro g hg
  by_cases h0 : g = 0
  · exact ⟨1, by simp [h0]⟩
  have hg0 : (g : K) ≠ 0 := fun e => h0 (Subtype.ext e)
  have hg' : (g : K) ∈ M := hs.eq ▸ mem_ideal.mp hg
  obtain ⟨m, hm, he⟩ := (mem_chart hs hg' hg0).mp (mem_extended_pow hle h hx hg hg0)
  refine ⟨m, (hs.mem_ideal_pow hle (by omega)).mpr ?_⟩
  rw [pow_add]
  have ht := Submodule.mul_mem_mul (M.pow_mem_pow hg' d) he
  rw [mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ hg0)] at ht
  exact ht

/-- Each chart of a finite birational atlas can be resolved by a compatible ideal
whose positive powers are integrally closed. -/
public theorem exists_normal_center
    {k K ι : Type u} [Field k] [PerfectField k] [Fact (ringChar k).Prime]
    [Field K] [Algebra k K] [Finite ι] [Nonempty ι]
    (A : ι → Subalgebra k K) (a : ι → Submodule k K)
    (hA : IsBirational A) (ha : IsMarking A a) (hs : ∀ i, SmoothOff (A i) (a i)) :
    ∃ I, IsMarking A I ∧ (∀ i, Resolves (A i) (a i) (I i)) ∧
      ∀ i (n : ℕ), 0 < n → IsIntegrallyClosedIdeal (ideal (A i) (I i) ^ n) := by
  obtain ⟨I, hI, hres⟩ := exists_resolving_center A a hA ha hs
  have (i : ι) : ∃ N, ∀ d ≥ N, IsIntegrallyClosedIdeal (ideal (A i) (I i) ^ d) := by
    have := hA.finiteType i
    have := Algebra.FiniteType.isNoetherianRing k (A i)
    apply integrallyClosed_large_pow (hI.le i) (hI.stable i) (hI.ne_zero i)
    intro R _ hR
    have := hR.essFiniteType (finitelyGenerated_of_le (hI.le i))
    have := factorial_of_formallySmooth k R ((hres i).smooth_monomial R hR).1
    infer_instance
  choose N hN using this
  obtain ⟨m, hm⟩ := (Set.finite_range N).bddAbove
  let d := m + 1
  have hd : d ≠ 0 := Nat.succ_ne_zero m
  refine ⟨fun i => I i ^ d, ?_, ?_, ?_⟩
  · exact {
      toCompatible := hI.toCompatible.pow d
      ne_zero i := pow_ne_zero _ (hI.ne_zero i)
      stable i := (hI.stable i).pow hd
      le i := pow_le_toSubmodule (hI.le i) d
    }
  · intro i
    constructor
    · intro R _ hR
      exact ((hres i).support R hR).trans (unitSpan_pow_iff (fun _ hx => hR (hI.le i hx)) hd).symm
    · exact fun R _ hR => (hres i).smooth_monomial R (hR.of_pow hd)
  · intro i n hn
    rw [ideal_pow (hI.le i), ← pow_mul]
    exact hN i _ (calc
      N i ≤ m := hm (Set.mem_range_self i)
      _ ≤ d := Nat.le_succ _
      _ ≤ d * n := Nat.le_mul_of_pos_right _ hn)

end OAI.AlgebraicGeometry.Resolution.Atlas
