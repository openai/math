module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Wedge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceMixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.MixedAt
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Weak.Weak
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Exterior powers: regularity and purity

Continuity in the ℓ-adic sense of the wedge character via Newton's identities.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian

lemma Rho.Regular.wedge {n : Type} [Fintype n] [DecidableEq n]
    {M : Subgroup (GL n ℂ)} {V : Rho M} (h : V.Regular) (k : ℕ) :
    (V.wedge k).Regular :=
  V.coeff_mem_wedge k _ h

section

variable {R : Type*} [CommRing R]

open Finset in
lemma newton_mul_esymm (s : Multiset R) (k : ℕ) :
    k * s.esymm k = (-1) ^ (k + 1) *
      ∑ a ∈ antidiagonal k with a.1 < k,
        (-1) ^ a.1 * s.esymm a.1 * (s.map (· ^ a.2)).sum := by
  induction s using Quotient.inductionOn with | _ l =>
  have hl : univ.val.map l.get = (l : Multiset R) := by
    change ((↑((List.finRange _).map l.get)) : Multiset R) = ↑l
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have hp (j : ℕ) :
      MvPolynomial.aeval l.get (MvPolynomial.psum _ R j) =
        ((l : Multiset R).map (· ^ j)).sum := by
    rw [← hl]
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X, Multiset.map_map]
    rfl
  have he := congrArg (MvPolynomial.aeval l.get)
    (MvPolynomial.mul_esymm_eq_sum _ R k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, hp, hl] at he
  exact he

lemma esymm_zero (s : Multiset R) : s.esymm 0 = 1 := by simp [Multiset.esymm]

end

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

open Finset in
lemma weak_esymm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : X → Multiset ℂ)
    (hs : ∀ j : ℕ, Weak ℓ (fun x => ((s x).map (· ^ j)).sum)) (k : ℕ) :
    Weak ℓ (fun x => (s x).esymm k) := by
  induction k using Nat.strong_induction_on with | h k ih =>
  by_cases hk : k = 0
  · simp only [hk, esymm_zero]
    exact Weak.const _
  have h : Weak ℓ (fun x => k * (s x).esymm k) := by
    simp_rw [newton_mul_esymm]
    refine Weak.const_mul (Weak.sum ?_) _
    intro a ha
    exact ((ih a.1 (mem_filter.mp ha).2).const_mul _).mul (hs a.2)
  exact (h.const_mul (k : ℂ)⁻¹).congr (fun _ => inv_mul_cancel_left₀ (by exact_mod_cast hk) _)

lemma Rho.weak_char_wedge {G : Type} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [CompactSpace G]
    (V : Rho G) (h : Weak ℓ V.char) (k : ℕ) :
    Weak ℓ (V.wedge k).char := by
  rw [funext (V.char_wedge k)]
  apply weak_esymm
  intro j
  simp_rw [sum_roots_pow]
  exact h.comp (continuous_pow j)

variable {E : IntermediateField ℚ ℂ} {w : ℕ}

lemma PureAt.wedge {q : ℕ} {s : Multiset ℂ} (h : PureAt E q w s) (k : ℕ) :
    PureAt E q (k*w) ((s.powersetCard k).map Multiset.prod) where
  moment := by
    rw [moments_iff]
    intro σ hσ
    calc
      _ = (((s.map σ).powersetCard k).map Multiset.prod) := by
        simp [Multiset.powersetCard_map, map_multiset_prod]
      _ = _ := by rw [moments_iff.mp h.moment σ hσ]
  integral := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨ht,-⟩ := Multiset.mem_powersetCard.mp ht
    exact IsIntegral.multiset_prod (fun _ hx => h.integral _ (Multiset.mem_of_le ht hx))
  norm := by
    intro x hx σ
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨hle,rfl⟩ := Multiset.mem_powersetCard.mp ht
    change ((normHom : ℂ →*₀ ℝ).comp σ.toMonoidWithZeroHom) t.prod = _
    rw [map_multiset_prod]
    change (t.map (fun x => ‖σ x‖)).prod = _
    rw [Multiset.map_congr (g := fun _ => (q : ℝ) ^ ((w : ℝ)/2)) rfl
        (fun _ hx => h.norm _ (Multiset.mem_of_le hle hx) σ)]
    rw [Multiset.map_const', Multiset.prod_replicate,
      ← Real.rpow_mul_natCast (by positivity)]
    congr 1; push_cast; ring

lemma IsPure.wedge {K : Type} [Field K] [NumberField K] {F : Frame K}
    {V : Rho (Galois K)} (h : IsPure F ℓ E w V) (k : ℕ) :
    IsPure F ℓ E (k*w) (V.wedge k) where
  finite := h.finite
  weak := V.weak_char_wedge h.weak k
  unram := h.unram.mono fun _ hv => hv.trans (V.ker_le_wedge k)
  pureAt := h.pureAt.mono fun _ hv => by rw [Rho.roots_wedge]; exact hv.wedge k

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
