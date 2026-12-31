module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Schwarz
public import Mathlib.RingTheory.MvPolynomial.Basic
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients
import Mathlib.Data.Sym.NatCard

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Jet size
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open MvPolynomial
open Module (finrank)

variable {ι : Type} [Fintype ι]

lemma num_seats (ι K : Type) [Fintype ι] [Field K] (q : ℕ) :
    finrank K (restrictTotalDegree ι K q) = (q + Fintype.card ι).choose (Fintype.card ι) := by
  classical
  unfold restrictTotalDegree
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport _ _)]
  have e (m : Multiset (Option ι)) :
      m.toFinsupp none + m.toFinsupp.some.degree = m.card := by
    have t := Finsupp.card_toMultiset m.toFinsupp
    rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
      Multiset.toFinsupp_toMultiset] at t
    exact t.symm
  let f (m : Multiset (Option ι)) := m.toFinsupp.some
  let g (d : ι →₀ ℕ) := (d.optionElim (q-d.degree)).toMultiset
  have h (d) : f (g d) = d := by simp [f, g]
  let E : Sym (Option ι) q ≃ {d : ι →₀ ℕ // d.degree ≤ q} := {
    toFun := fun ⟨m,hm⟩ => ⟨f m, by have := e m; unfold f; omega⟩
    invFun := fun ⟨d,hd⟩ => ⟨g d, by rw [← e]; simp [g, hd]⟩
    right_inv := fun d => Subtype.ext (h _)
    left_inv := by
      rintro ⟨m,hm⟩
      apply Subtype.ext
      change g (f m) = m
      have := e m
      dsimp only [f,g]
      rw [← hm, ← this, Nat.add_sub_cancel]
      have id (d : Option ι →₀ ℕ) : d.some.optionElim (d none) = d := by
        ext (_|_) <;> simp
      rw [id, Multiset.toFinsupp_toMultiset]
  }
  refine (Nat.card_congr E.symm).trans ?_
  rw [Sym.natCard_sym_eq_choose, Nat.card_eq_fintype_card, Fintype.card_option]
  rw [show Fintype.card ι+1+q-1=q+Fintype.card ι by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]

private lemma spicy_zero (q : ℕ) (d : ι →₀ ℕ) (h : q < d.degree) (a : K) :
    TateAlg.ofPoly (monomial d a) ∈ spice K ι (q+1) := by
  rw [monomial_eq, map_mul]
  apply Ideal.mul_mem_left
  unfold spice
  apply Ideal.pow_le_pow_right (show q+1 ≤ d.degree from h)
  rw [Finsupp.prod, map_prod]
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Ideal.prod_mem_prod fun i _ => ?_
  rw [map_pow, TateAlg.ofPoly_X]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _

variable (K ι) in
lemma jet_size (q : ℕ) :
    let A := TateAlg ι K ⧸ spice K ι (q+1)
    Module.Finite K A ∧ finrank K A ≤ (q+Fintype.card ι).choose (Fintype.card ι) := by
  have := Affinoid.isClosed K (spice K ι (q+1))
  let π := Ideal.Quotient.mkₐ K (spice K ι (q+1))
  let g := (π.comp TateAlg.ofPoly).toLinearMap ∘ₗ (restrictTotalDegree ι K q).subtype
  suffices h : Function.Surjective g from
    ⟨.of_surjective g h, (LinearMap.finrank_le_finrank_of_surjective h).trans
      (num_seats ι K q).le⟩
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ x
  change π x ∈ LinearMap.range g
  apply (LinearMap.range g).closed_of_finiteDimensional.mem_of_tendsto
    (((continuous π).tendsto _).comp x.hasSum_monomial)
  refine Filter.Eventually.of_forall fun s => ?_
  change π (∑ _ ∈ _, _) ∈ LinearMap.range g
  rw [map_sum]
  apply Submodule.sum_mem
  intro d _
  rw [← TateAlg.ofPoly_monomial]
  by_cases h : q < d.degree
  · have e : π _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (spicy_zero q d h (TateAlg.coeff d x))
    rw [e]
    exact Submodule.zero_mem _
  refine ⟨⟨_, ?_⟩, rfl⟩

  rw [mem_restrictTotalDegree]
  exact (totalDegree_monomial_le d _).trans (not_lt.mp h)

variable (K) in
abbrev Fleck (f : ι → B) (q : ℕ) := pool K f ⧸ flavor K f q

lemma Stroke.fleck {f : ι → B} {d} (h : Stroke K f d) (q : ℕ) :
    Module.Finite K (Fleck K f q) ∧
      finrank K (Fleck K f q) ≤ d * (q+Fintype.card ι).choose (Fintype.card ι) := by
  obtain ⟨h₀,h₁⟩ := jet_size ι K q
  obtain ⟨h₂,h₃⟩ := h.degree.finrank_quotient (spice K ι (q+1))
  exact ⟨h₂, h₃.le.trans ((Nat.mul_le_mul_right _ h₁).trans (mul_comm _ _).le)⟩

variable (K) in
def dab (f : ι → B) (q : ℕ) : B →ₐ[K] Fleck K f q :=
  (Ideal.Quotient.mkₐ K _).comp (poolIn K f)

lemma dab_zero_iff {f : ι → B} {q : ℕ} {b : B} :
    dab K f q b = 0 ↔ poolIn K f b ∈ flavor K f q :=
  Ideal.Quotient.eq_zero_iff_mem

lemma dab_pool (f : ι → B) (q : ℕ) (x : Fleck K f q →ₐ[K] K) (i) :
    ‖x (dab K f q (f i))‖ ≤ 1 :=
  pool_le K f (x.comp (Ideal.Quotient.mkₐ K _)) i

end OAI.AlgebraicGeometry.Langlands.Affinoid
