module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Finsupp.Weight

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

section

open Finsupp

variable {ι σ M N : Type*}

section
variable [Finite ι] [AddCommMonoid M]

/-- Joins one exponent vector from each of finitely many blocks. -/
def joinAddEquiv : (ι → σ →₀ M) ≃+ ((ι × σ) →₀ M) :=
  addEquivFunOnFinite.symm.trans curryAddEquiv.symm

@[simp] theorem joinAddEquiv_apply (f : ι → σ →₀ M) (x : ι × σ) :
    joinAddEquiv f x = f x.1 x.2 := rfl

@[simp] theorem curry_joinAddEquiv (f : ι → σ →₀ M) (i : ι) :
    (joinAddEquiv f).curry i = f i := by
  ext; rfl

@[simp] theorem joinAddEquiv_curry (f : (ι × σ) →₀ M) :
    joinAddEquiv f.curry = f := by
  ext; rfl
end

variable [Fintype ι]

theorem sum_mapDomain_mk [AddCommMonoid M] (f : ι → σ →₀ M) :
    ∑ i, mapDomain (Prod.mk i) (f i) = joinAddEquiv f := by
  ext ⟨i, j⟩
  rw [finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact mapDomain_apply_of_injective (Prod.mk_right_injective i) _ _
  · rintro k _ h
    apply mapDomain_of_notMem_range
    rintro ⟨_, he⟩
    exact h (congrArg Prod.fst he)

theorem weight_eq_sum_curry [Semiring M] [AddCommMonoid N] [Module M N]
    (w : ι × σ → N) (f : (ι × σ) →₀ M) :
    weight w f = ∑ i, weight (fun x => w (i, x)) (f.curry i) := by
  have h := f.sum_curry_index (fun i x c => c • w (i, x))
  rw [sum_fintype _ _ (by simp)] at h
  simpa only [Prod.mk.eta, weight_apply] using h.symm

theorem weight_joinAddEquiv [Semiring M] [AddCommMonoid N] [Module M N]
    (w : ι × σ → N) (f : ι → σ →₀ M) :
    weight w (joinAddEquiv f) = ∑ i, weight (fun x => w (i, x)) (f i) := by
  rw [weight_eq_sum_curry]
  simp

end

open MvPolynomial

variable {ι σ R : Type*} [CommSemiring R]

variable [Fintype ι]

theorem prod_rename_monomial (d : ι → σ →₀ ℕ) (a : ι → R) :
    ∏ i, rename (Prod.mk i) (monomial (d i) (a i)) =
      monomial (joinAddEquiv d) (∏ i, a i) := by
  simp only [rename_monomial, ← monomial_sum_prod, sum_mapDomain_mk]

theorem coeff_prod_rename (f : ι → MvPolynomial σ R) (d : ι → σ →₀ ℕ) :
    (∏ i, rename (Prod.mk i) (f i)).coeff (joinAddEquiv d) = ∏ i, (f i).coeff (d i) := by
  classical
  have expand (i : ι) : rename (Prod.mk i) (f i) =
      ∑ m ∈ (f i).support, rename (Prod.mk i) (monomial m ((f i).coeff m)) := by
    conv_lhs => rw [(f i).as_sum, map_sum]
  simp only [expand, Finset.prod_univ_sum, prod_rename_monomial, coeff_sum,
    coeff_monomial, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Fintype.mem_piFinset, mem_support_iff, not_forall, not_not] at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm

end OAI.NumberTheory.ABC.Decoder
