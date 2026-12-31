module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Uses
import OAI.NumberTheory.Langlands.OC.SmallBasic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Filter MvPolynomial

variable {p : ℕ} [Fact p.Prime] {σ τ : Type} {ι : Type*}
variable {P Q : Poly p σ} {S : Set σ} {E : IntermediateField ℚ_[p] (QpBar p)}

lemma defined_iff :
    Defined E P ↔ ∀ d ∈ P.support, P.coeff d ∈ E := by
  refine ⟨fun h d _ ↦ h d, fun h d ↦ ?_⟩
  by_cases hd : P.coeff d = 0
  · simp [hd]
  · exact h d (mem_support_iff.mpr hd)

@[simp] lemma defined_zero : Defined E (0 : Poly p σ) := by simp [Defined]

lemma defined_monomial {d : σ →₀ ℕ} {a : QpBar p} (h : a ∈ E) :
    Defined E (monomial d a) := by
  classical
  intro e
  rw [coeff_monomial]
  split
  · exact h
  · exact E.zero_mem

lemma defined_C {a : QpBar p} (h : a ∈ E) :
    Defined E (C a : Poly p σ) := defined_monomial h

@[simp] lemma defined_one : Defined E (1 : Poly p σ) := by
  simpa using (defined_C (σ := σ) E.one_mem)

@[simp] lemma defined_X {x : σ} : Defined E (X x) :=
  defined_monomial E.one_mem

lemma Defined.add (h : Defined E P) (h' : Defined E Q) : Defined E (P+Q) :=
  fun d ↦ E.add_mem (h d) (h' d)

lemma Defined.neg (h : Defined E P) : Defined E (-P) :=
  fun d ↦ by rw [coeff_neg]; exact E.neg_mem (h d)

lemma Defined.sub (h : Defined E P) (h' : Defined E Q) : Defined E (P-Q) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma Defined.mul (h : Defined E P) (h' : Defined E Q) : Defined E (P*Q) := by
  classical
  intro d
  rw [coeff_mul]
  exact sum_mem fun _ _ ↦ E.mul_mem (h _) (h' _)

lemma Defined.pow (h : Defined E P) (n : ℕ) : Defined E (P^n) := by
  induction n with
  | zero => simp
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma defined_sum {s : Finset ι} {P : ι → Poly p σ} (h : ∀ i ∈ s, Defined E (P i)) :
    Defined E (∑ i ∈ s, P i) :=
  s.sum_induction P (Defined E) (fun _ _ ↦ Defined.add) defined_zero h

lemma defined_prod {s : Finset ι} {P : ι → Poly p σ} (h : ∀ i ∈ s, Defined E (P i)) :
    Defined E (∏ i ∈ s, P i) :=
  s.prod_induction P (Defined E) (fun _ _ ↦ Defined.mul) defined_one h

lemma Defined.bind_on (h : Defined E P) {f : σ → Poly p τ}
    (hs : Uses P S) (hf : ∀ x ∈ S, Defined E (f x)) : Defined E (bind₁ f P) := by
  rw [P.as_sum,map_sum]
  apply defined_sum
  intro d hd
  rw [bind₁_monomial]
  exact (defined_C (h d)).mul (defined_prod fun x hx ↦ (hf x (hs.support hd hx)).pow _)

lemma Defined.bind (h : Defined E P) {f : σ → Poly p τ}
    (hf : ∀ x, Defined E (f x)) : Defined E (bind₁ f P) :=
  h.bind_on uses_univ fun x _ ↦ hf x

lemma Defined.map_on (h : Defined E P) {f : Poly p σ →ₐ[QpBar p] Poly p τ}
    (hs : Uses P S) (hf : ∀ x ∈ S, Defined E (f (X x))) : Defined E (f P) := by
  rw [aeval_unique f]
  exact h.bind_on (f := f ∘ X) hs hf

lemma Defined.map (h : Defined E P) {f : Poly p σ →ₐ[QpBar p] Poly p τ}
    (hf : ∀ x, Defined E (f (X x))) : Defined E (f P) :=
  h.map_on uses_univ fun x _ ↦ hf x

lemma Defined.rename (h : Defined E P) (f : σ → τ) : Defined E (rename f P) :=
  h.map fun x ↦ by simp

lemma eventually_defined (P : Poly p σ) : ∀ᶠ E in stages p, Defined E P := by
  simp only [defined_iff, Filter.eventually_all_finset]
  exact fun _ _ ↦ stages_eventually_mem _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
