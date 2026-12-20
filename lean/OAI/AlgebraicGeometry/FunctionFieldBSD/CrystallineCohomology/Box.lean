module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Data.Finsupp.Weight
/-!
# The vector kernel algebra

For the Artin–Schreier sequence. With equations
`Xᵢ^p = ∑ⱼ aᵢⱼ Xⱼ`, box monomials form a basis.
Rewrite monomials using one rule at a time.
Updates terminate and commute (diamond property).
-/

@[expose] public section
noncomputable section

open Function

open MvPolynomial Module

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.VectorKernel

variable {ι R : Type} [Fintype ι] [CommRing R]

def inside (p : ℕ) (d : ι →₀ ℕ) : Prop := ∀ i, d i < p

@[ext] structure Box (ι : Type) (p : ℕ) where
  val : ι →₀ ℕ
  small : inside p val

variable {p : ℕ}
open Finsupp (single degree)

def boxEquiv : Box ι p ≃ (ι → Fin p) where
  toFun d i := ⟨d.val i, d.small i⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i => f i), fun i => (f i).isLt⟩
  left_inv d := Box.ext (by ext; rfl)
  right_inv f := by ext; rfl

open scoped Classical

instance : Fintype (Box ι p) := Fintype.ofEquiv (ι → Fin p) boxEquiv.symm

lemma card_box : Fintype.card (Box ι p) = p ^ Fintype.card ι := by
  rw [Fintype.card_congr boxEquiv]; simp

omit [Fintype ι] in
private lemma drop (hp : 1 < p) {d e : ι →₀ ℕ} {i : ι} (h : e + single i p = d) (j : ι) :
    degree (e + single j 1) < degree d := by
  rw [← h]
  simpa [Finsupp.degree_single]

omit [Fintype ι] in
private lemma split {d : ι →₀ ℕ} (h : ¬ inside p d) : ∃ i e, e + single i p = d := by
  unfold inside at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact ⟨i, d - single i p, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)⟩

variable (hp : 1 < p) (a : ι → ι → R)

private def norm (hp : 1 < p) (a : ι → ι → R) (d : ι →₀ ℕ) : Box ι p →₀ R :=
  if h : inside p d then single ⟨d,h⟩ 1
  else
    let i := (split h).choose
    let e := (split h).choose_spec.choose
    ∑ j, a i j • norm hp a (e + single j 1)
termination_by degree d
decreasing_by exact drop hp (split h).choose_spec.choose_spec _

private lemma norm_inside (b : Box ι p) : norm hp a b.val = single b 1 := by
  rw [norm, dite_eq_left b.small]

private lemma norm_outside {d : ι →₀ ℕ} (h : ¬inside p d) :
    ∃ i e, e + single i p = d ∧
    norm hp a d = ∑ j, a i j • norm hp a (e + single j 1) := by
  refine ⟨_,_,(split h).choose_spec.choose_spec,?_⟩
  rw [norm, dite_eq_right h]

omit [Fintype ι] in
private lemma overlap {e e' : ι →₀ ℕ} {i i' : ι}
    (h : e + single i p = e' + single i' p) (hne : i ≠ i') :
    ∃ f, f + single i' p = e ∧ f + single i p = e' := by
  have hi' := DFunLike.congr_fun h i'
  simp [hne] at hi'
  have : single i' p ≤ e := Finsupp.single_le_iff.mpr (by omega)
  exact ⟨e - single i' p, tsub_add_cancel_of_le this,
    add_right_cancel (b := single i' p)
      (by rw [add_right_comm, tsub_add_cancel_of_le this,h])⟩

private lemma norm_rule {d e : ι →₀ ℕ} {i : ι} (h : e + single i p = d) :
    norm hp a d = ∑ j, a i j • norm hp a (e + single j 1) := by
  induction d using (measure degree).wf.induction generalizing e i with
  | h d ih =>
    have notin : ¬inside p d := by
      intro f
      rw [← h] at f
      simpa using f i
    obtain ⟨i',e',h',hd⟩ := norm_outside hp a notin
    rw [hd]
    by_cases ne : i = i'
    · subst i'; rw [add_right_cancel (h.trans h'.symm)]
    obtain ⟨f,f1,f2⟩ := overlap (h.trans h'.symm) ne
    have he (j) : norm hp a (e + single j 1) =
        ∑ k, a i' k • norm hp a (f + single j 1 + single k 1) :=
      ih _ (drop hp h j) (by rw [add_right_comm,f1])
    have he' (k) : norm hp a (e' + single k 1) =
        ∑ j, a i j • norm hp a (f + single k 1 + single j 1) :=
      ih _ (drop hp h' k) (by rw [add_right_comm,f2])
    simp only [he,he',Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)
    rw [add_right_comm, smul_comm]

def eqn (p : ℕ) (a : ι → ι → R) (i : ι) : MvPolynomial ι R :=
  monomial (single i p) 1 - ∑ j, a i j • monomial (single j 1) 1

def ideal (p : ℕ) (a : ι → ι → R) : Ideal (MvPolynomial ι R) :=
  Ideal.span (Set.range (eqn p a))

private def nf : MvPolynomial ι R →ₗ[R] (Box ι p →₀ R) :=
  (basisMonomials ι R).constr R (norm hp a)

private lemma nf_monomial (d : ι →₀ ℕ) :
    nf hp a (monomial d 1) = norm hp a d := by
  simpa [nf] using (basisMonomials ι R).constr_basis R (norm hp a) d

omit [Fintype ι] in
private lemma mon_eq (d : ι →₀ ℕ) (r : R) :
    monomial d r = r • monomial d 1 := by rw [← map_smul]; simp

private lemma nf_mul (i : ι) (g : MvPolynomial ι R) : nf hp a (g * eqn p a i) = 0 := by
  induction g using MvPolynomial.induction_on' with
  | add g g' h h' => rw [add_mul, map_add, h,h', add_zero]
  | monomial d r =>
    rw [mon_eq d r, smul_mul_assoc, map_smul, eqn, mul_sub, Finset.mul_sum]
    simp only [mul_smul_comm, monomial_mul_monomial, one_mul, map_sub, nf_monomial, map_sum, map_smul]
    rw [norm_rule hp a (e := d) (i := i) rfl, sub_self, smul_zero]

private lemma nf_eq_zero {g : MvPolynomial ι R} (hg : g ∈ ideal p a) :
    nf hp a g = 0 := by
  suffices ∀ f, nf hp a (f * g) = 0 by simpa using this 1
  change g ∈ Submodule.span _ (Set.range (eqn p a)) at hg
  induction hg using Submodule.span_induction with
  | mem g hg => obtain ⟨i,rfl⟩ := hg; exact nf_mul hp a i
  | zero => simp
  | add g g' _ _ h h' => simp [mul_add,h,h']
  | smul b g _ h => simp [← mul_assoc,h]

abbrev AlgebraK (p : ℕ) (a : ι → ι → R) := MvPolynomial ι R ⧸ ideal p a

def proj (p : ℕ) (a : ι → ι → R) : MvPolynomial ι R →ₐ[R] AlgebraK p a :=
  Ideal.Quotient.mkₐ R _

def mon (a : ι → ι → R) (b : Box ι p) : AlgebraK p a :=
  proj p a (monomial b.val 1)

include hp in
lemma independent : LinearIndependent R (mon (p := p) a) := by
  rw [Fintype.linearIndependent_iff]
  intro f h b
  have h' : proj p a (∑ b, f b • monomial b.val 1) = 0 := by
    simp_rw [map_sum,map_smul]
    exact h
  have h'' := nf_eq_zero hp a (Ideal.Quotient.eq_zero_iff_mem.mp h')
  simp only [map_sum, map_smul, nf_monomial, norm_inside] at h''
  simpa [Finsupp.finsetSum_apply, Finsupp.single_apply] using DFunLike.congr_fun h'' b

lemma proj_eqn (i : ι) : proj p a (eqn p a i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

include hp in
private lemma span_aux (d : ι →₀ ℕ) :
    proj p a (monomial d 1) ∈ Submodule.span R (Set.range (mon a)) := by
  induction d using (measure degree).wf.induction with
  | h d ih =>
    by_cases h : inside p d
    · exact Submodule.subset_span ⟨⟨d,h⟩,rfl⟩
    obtain ⟨i,e,rfl⟩ := split h
    have rule : proj p a (monomial e 1 * eqn p a i) = 0 := by
      rw [map_mul, proj_eqn, mul_zero]
    rw [eqn,mul_sub,Finset.mul_sum,map_sub,sub_eq_zero] at rule
    simp only [mul_smul_comm, monomial_mul_monomial, one_mul, map_sum, map_smul] at rule
    rw [rule]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (ih _ (drop hp rfl j))

include hp in
lemma span : ⊤ ≤ Submodule.span R (Set.range (mon (p := p) a)) := by
  intro x hx; clear hx
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ x
  change proj p a f ∈ _
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | monomial d r =>
    rw [mon_eq d r,map_smul]
    exact Submodule.smul_mem _ _ (span_aux hp a d)

def basis : Basis (Box ι p) R (AlgebraK p a) :=
  Basis.mk (independent hp a) (span hp a)

lemma basis_apply (b : Box ι p) : basis hp a b = mon a b := by simp [basis]

def x (p : ℕ) (a : ι → ι → R) (i : ι) : AlgebraK p a :=
  proj p a (X i)

lemma mon_eq_prod (b : Box ι p) :
    mon a b = ∏ i, x p a i ^ b.val i := by
  rw [mon, MvPolynomial.monomial_eq, Finsupp.prod_fintype (h := by simp)]
  simp [x]

def boxSingle (hp : 1 < p) (i : ι) : Box ι p :=
  -- Requires p>1
  ⟨single i 1, fun j => by
    rw [Finsupp.single_apply]
    split
    · exact hp
    · exact Nat.zero_lt_of_lt hp⟩

include hp in
lemma independent_x : LinearIndependent R (x p a) := by
  have hinj : Injective (boxSingle (ι := ι) hp) := by
    intro i j h
    by_contra ne
    have := DFunLike.congr_fun (congrArg Box.val h) j
    simp [boxSingle,ne] at this
  have e : x p a = mon a ∘ boxSingle hp := by funext; rfl
  rw [e]
  exact (independent hp a).comp _ hinj

lemma eqn_eq (i : ι) :
    eqn p a i = X i ^ p - ∑ j, a i j • X j := by
  rw [X_pow_eq_monomial]; rfl

variable {S : Type} [CommRing S] [Algebra R S]

def Solves (p : ℕ) (a : ι → ι → R) (y : ι → S) : Prop :=
  ∀ i, y i ^ p = ∑ j, a i j • y j

lemma solves_x : Solves p a (x p a) := by
  intro i
  have := proj_eqn (p := p) a i
  simp only [eqn_eq,map_sub,map_pow,map_sum,map_smul,sub_eq_zero] at this
  exact this

lemma exists_map (y : ι → S) (h : Solves p a y) :
    ∃ f : AlgebraK p a →ₐ[R] S, ∀ i, f (x p a i) = y i := by
  have : ideal p a ≤ RingHom.ker (aeval y) := by
    rw [ideal, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change aeval y (eqn p a i) = 0
    simp [eqn_eq,h i]
  exact ⟨Ideal.Quotient.liftₐ _ (aeval y) this, fun i => aeval_X _ _⟩

lemma ext {f g : AlgebraK p a →ₐ[R] S}
    (h : ∀ i, f (x p a i) = g (x p a i)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.VectorKernel
