module

public import Mathlib.Algebra.CharP.Algebra
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Frobenius finiteness of Tate and affinoid algebras
-/

@[expose] public section

open Function Filter

namespace OAI.AlgebraicGeometry.Langlands

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]

namespace TateAlg

variable {σ : Type*} [Fintype σ]

/-- Monomials with small exponents span over the Frobenius image. -/
lemma frobenius_span [DecidableEq σ] (p : ℕ) [ExpChar K p] (x : TateAlg σ K) :
    ∃ g : (σ → Fin p) → TateAlg σ K,
      ∑ m, monomial (Finsupp.equivFunOnFinite.symm (fun i => (m i).val)) 1 * g m ^ p = x := by
  have hp : 0 < p := expChar_pos K p
  let s (m : σ → Fin p) := Finsupp.equivFunOnFinite.symm (fun i => (m i).val)
  let c (n : σ →₀ ℕ) (i : σ) : Fin p := ⟨n i % p, Nat.mod_lt _ hp⟩
  let q (n : σ →₀ ℕ) := Finsupp.equivFunOnFinite.symm (fun i => n i / p)
  choose a ha using fun n => IsAlgClosed.exists_pow_nat_eq (coeff n x) hp
  let g m n := if m = c n then monomial (q n) (a n) else 0
  have hg (m) : Summable (g m) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    filter_upwards [Metric.tendsto_nhds.mp x.tendsto_coeff _ (pow_pos hε p)] with n hn
    rw [dist_zero_right, ← ha, norm_pow] at hn
    dsimp [g]
    split
    · rw [dist_zero_right, norm_monomial]
      exact lt_of_pow_lt_pow_left₀ _ hε.le hn
    · simpa
  refine ⟨fun m => ∑' n, g m n, ?_⟩
  have : ExpChar (TateAlg σ K) p :=
    expChar_of_injective_ringHom (algebraMap K (TateAlg σ K)).injective p
  have hm (m) : HasSum (fun n => monomial (s m) 1 * g m n ^ p)
      (monomial (s m) 1 * (∑' n, g m n) ^ p) :=
    ((hg m).hasSum.map (frobenius _ p) (continuous_pow p)).mul_left _
  refine (hasSum_sum (s := Finset.univ) fun m _ => hm m).unique ?_
  convert x.hasSum_monomial using 1
  funext n
  rw [Finset.sum_eq_single (c n)]
  · have e : s (c n) + p • q n = n := by
      ext i
      simpa [s, q, c] using Nat.mod_add_div (n i) p
    simp only [g, ↓reduceIte]
    rw [← ofPoly_monomial, ← ofPoly_monomial, ← map_pow, ← map_mul,
      MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, e, one_mul, ha, ofPoly_monomial]
  · intro m _ h
    simp [g, h, hp.ne']
  · simp

private lemma finite_aux {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    (f : R →+* S) (g : ι → S) (h : ∀ x : S, ∃ c : ι → R, ∑ i, g i * f (c i) = x) :
    f.Finite := by
  let := f.toAlgebra
  have he : Submodule.span R (Set.range g) = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨c, rfl⟩ := h x
    apply Submodule.sum_mem
    intro i _
    rw [mul_comm]
    exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨he ▸ Submodule.fg_span (Set.finite_range _)⟩

omit [Fintype σ] [CompleteSpace K] [IsAlgClosed K] in
lemma expChar (p : ℕ) [ExpChar K p] : ExpChar (TateAlg σ K) p :=
  expChar_of_injective_ringHom (algebraMap K (TateAlg σ K)).injective p

lemma frobenius_finite (p : ℕ) [ExpChar K p] [ExpChar (TateAlg σ K) p] :
    (frobenius (TateAlg σ K) p).Finite := by
  classical
  exact finite_aux _ _ (frobenius_span p)

end TateAlg

variable (K)

include K in
lemma Affinoid.frobenius_finite (A : Type*) [NormedCommRing A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]
    (p : ℕ) [ExpChar K p] [ExpChar A p] : (frobenius A p).Finite := by
  obtain ⟨n, f, -, hf⟩ := Affinoid.presentation (K := K) (A := A)
  have : ExpChar (TateAlg (Fin n) K) p := TateAlg.expChar p
  apply RingHom.Finite.of_comp_finite (f := f.toRingHom)
  have h : f.toRingHom.Finite := .of_surjective _ hf
  convert h.comp (TateAlg.frobenius_finite p) using 1
  ext x
  exact (map_pow f _ _).symm

end OAI.AlgebraicGeometry.Langlands

