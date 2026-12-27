module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Monomials
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed

open MvPolynomial

variable {ι R : Type*} {d : ℕ}

def Index (ι : Type*) (d : ℕ) :=
  {m : ι →₀ ℕ // m.degree = d}

instance [Finite ι] : Fintype (Index ι d) := (Finsupp.finite_of_degree_eq d).fintype

lemma Index.card_le [Fintype ι] (d : ℕ) :
    Fintype.card (Index ι d) ≤ (d + 1) ^ Fintype.card ι := by
  classical
  let f : Index ι d → ι → Fin (d+1) :=
    fun m i => ⟨m.1 i, Nat.lt_succ_of_le ((m.1.le_degree _).trans_eq m.2)⟩
  have hi : Function.Injective f := fun x y h =>
    Subtype.ext (Finsupp.ext (fun i => congrArg Fin.val (congrFun h i)))
  simpa using Fintype.card_le_of_injective _ hi

variable [CommSemiring R] {f g : MvPolynomial ι R}

lemma hom_iff : f.IsHomogeneous d ↔ ∀ m, f.coeff m ≠ 0 → m.degree = d := by
  rw [Finsupp.degree_eq_weight_one]
  exact ⟨fun h _ hm => h hm, fun h _ hm => h _ hm⟩

lemma coeff_hom_eq_zero (hf : f.IsHomogeneous d) {m : ι →₀ ℕ} (h : m.degree ≠ d) :
    f.coeff m = 0 :=
  not_not.mp (mt (hom_iff.mp hf m) h)

lemma ext_hom (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (h : ∀ i : Index ι d, f.coeff i.1 = g.coeff i.1) : f = g := by
  ext m
  by_cases hm : m.degree = d
  · exact h ⟨_,hm⟩
  rw [coeff_hom_eq_zero hf hm, coeff_hom_eq_zero hg hm]

lemma eval_smul (hf : f.IsHomogeneous d) (a : R) (z : ι → R) :
    f.eval (a • z) = a ^ d * f.eval z := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← hom_iff.mp hf _ (mem_support_iff.mp hm), mul_left_comm]
  rfl

lemma hom_monomial {m : ι →₀ ℕ} (hm : m.degree = d) (a : R) :
    (monomial m a).IsHomogeneous d := by
  classical
  rw [hom_iff]
  intro n hn
  by_cases h : m = n
  · exact h ▸ hm
  simp [coeff_monomial, h] at hn

variable [Finite ι]

def form : (Index ι d → R) →ₗ[R] MvPolynomial ι R where
  toFun v := ∑ i, monomial i.1 (v i)
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply, implies_true]

lemma form_apply (v : Index ι d → R) : form v = ∑ i, monomial i.1 (v i) := rfl

@[simp] lemma coeff_form (v : Index ι d → R) (i : Index ι d) :
    (form v).coeff i.1 = v i := by
  classical
  rw [form_apply, coeff_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have : j.1 ≠ i.1 := mt Subtype.ext h
    simp [coeff_monomial, this]
  · simp

lemma hom_form (v : Index ι d → R) : (form v).IsHomogeneous d :=
  (homogeneousSubmodule ι R d).sum_mem (fun i _ => hom_monomial i.2 (v i))

lemma form_coeff (hf : f.IsHomogeneous d) :
    form (fun i : Index ι d => f.coeff i.1) = f :=
  ext_hom (hom_form _) hf (fun i => coeff_form _ i)

lemma card_support_le (hf : f.IsHomogeneous d) :
    f.support.card ≤ Fintype.card (Index ι d) := by
  classical
  let g (i : f.support) : Index ι d := ⟨i.1, hom_iff.mp hf _ (mem_support_iff.mp i.2)⟩
  simpa using Fintype.card_le_of_injective g (fun _ _ h => Subtype.ext
    (congrArg (fun i : Index ι d => i.1) h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed
