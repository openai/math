module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous forms with coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.Langlands.Resultant

open MvPolynomial

abbrev Deg (ι : Type) (q : ℕ) := {e : ι →₀ ℕ // e.degree = q}

variable {ι : Type} {q : ℕ}

def eye (q : ℕ) (j : ι) : Deg ι q := ⟨Finsupp.single j q, Finsupp.degree_single ..⟩

variable [Finite ι] {R S : Type} [CommRing R] [CommRing S]

instance : Fintype (Deg ι q) := (Finsupp.finite_of_degree_eq q).fintype

def form (a : Deg ι q → R) : MvPolynomial ι R := ∑ e, monomial e.val (a e)

def run (a : Deg ι q → R) (x : ι → R) : R := eval x (form a)

lemma form_homog (a : Deg ι q → R) : (form a).IsHomogeneous q :=
  IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_monomial _ e.2

lemma coeff_form (a : Deg ι q → R) (e : Deg ι q) : (form a).coeff e.val = a e := by
  classical
  simp [form, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_monomial, Subtype.val_inj]

lemma form_coeff (f : MvPolynomial ι R) (hf : f.IsHomogeneous q) :
    form (q := q) (fun e => f.coeff e.val) = f := by
  ext d
  by_cases hd : d.degree = q
  · exact coeff_form _ ⟨d,hd⟩
  · rw [(form_homog _).coeff_eq_zero hd, hf.coeff_eq_zero hd]

lemma map_run (f : R →+* S) (a : Deg ι q → R) (x : ι → R) :
    f (run a x) = run (f ∘ a) (f ∘ x) := by
  simp [run, form, eval_monomial, Function.comp, Finsupp.prod]

lemma run_scale (a : Deg ι q → R) (x : ι → R) (r : R) :
    run a (r • x) = r^q * run a x := by
  simp only [run, form, map_sum, eval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have h : ∑ i ∈ e.val.support, e.val i = q := e.2
  rw [h]
  ring

lemma run_single [DecidableEq (Deg ι q)] (j : ι) (r : R) (x : ι → R) :
    run (Pi.single (eye q j) r) x = r * x j ^ q := by
  simp [run, form, eval_monomial, Pi.single_apply, eye]

lemma run_zero (a : Deg ι q → R) (hq : 0 < q) : run a 0 = 0 := by
  simpa [zero_pow hq.ne'] using run_scale a 0 0

lemma run_add (a b : Deg ι q → R) (x : ι → R) : run (a+b) x = run a x + run b x := by
  simp [run, form, Finset.sum_add_distrib]

lemma run_sub (a b : Deg ι q → R) (x : ι → R) : run (a-b) x = run a x - run b x :=
  eq_sub_of_add_eq (by rw [← run_add, sub_add_cancel])

lemma run_smul (r : R) (a : Deg ι q → R) (x : ι → R) :
    run (r • a) x = r * run a x := by
  simp [run, form, eval_monomial, Finset.mul_sum, mul_assoc]

abbrev Idx (ι : Type) (q : ℕ) := ι × Deg ι q

def row (a : Idx ι q → R) (i : ι) : Deg ι q → R := fun e => a (i,e)

def Root (a : Idx ι q → R) (x : ι → R) := ∀ i, run (row a i) x = 0

def Bad (a : Idx ι q → R) := ∃ x, x ≠ 0 ∧ Root a x

lemma Root.map {a : Idx ι q → R} {x : ι → R} (h : Root a x) (f : R →+* S) :
    Root (f ∘ a) (f ∘ x) :=
  fun i => (map_run f (row a i) x).symm.trans (by rw [h i, map_zero])

end OAI.Algebra.Langlands.Resultant
