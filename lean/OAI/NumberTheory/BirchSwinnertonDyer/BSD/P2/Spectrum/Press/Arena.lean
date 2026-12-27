module
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

/-!
# Signals and their coefficients

Commutative algebra of signals mapping to a polynomial algebra with
noncommuting coefficients. Lemmas on a fresh row and the left action
on coefficients for the translation comparison.
-/

namespace Press
open scoped Classical
universe u v

/-- Ambient algebra of signals with realization as operator polynomials. -/
structure Arena (R : Type v) [Ring R] [Algebra ℚ R] where
  A : Type v
  [comm : CommRing A]
  [alg : Algebra ℚ A]
  aug : A →ₐ[ℚ] ℚ
  Row : Type v
  [inf : Infinite Row]
  ι : A →ₐ[ℚ] AddMonoidAlgebra R (Row →₀ ℕ)
  const (f : A) : (ι f).coeff 0 = algebraMap ℚ R (aug f)
  X : Row → A
  aug_X (x : Row) : aug (X x) = 0
  ι_X (x : Row) : ι (X x) = .single (Finsupp.single x 1) 1

attribute [instance] Arena.comm Arena.alg Arena.inf
attribute [simp] Arena.aug_X

namespace Arena

variable {R : Type v} [Ring R] [Algebra ℚ R] (M : Arena R)

abbrev Exp := M.Row →₀ ℕ

abbrev Poly := AddMonoidAlgebra R M.Exp

def coeff (i : M.Exp) (f : M.A) : R :=
  (M.ι f).coeff i

theorem coeff_add (i : M.Exp) (f g : M.A) :
    M.coeff i (f + g) = M.coeff i f + M.coeff i g := by simp [coeff]

theorem coeff_one (i : M.Exp) : M.coeff i 1 = if i = 0 then 1 else 0 := by
  simp [coeff, AddMonoidAlgebra.one_def, Finsupp.single_apply, eq_comm]

theorem coeff_mul (i : M.Exp) (f g : M.A) :
    M.coeff i (f * g) =
      ∑ z ∈ Finset.antidiagonal i, M.coeff z.1 f * M.coeff z.2 g := by
  rw [coeff, map_mul]
  exact AddMonoidAlgebra.coeff_mul_antidiag _ _ i _ Finset.mem_antidiagonal

theorem mul_support {f g : M.A} {i} (hi : M.coeff i (f * g) ≠ 0) :
    ∃ p q : M.Exp, i = p + q ∧ M.coeff p f ≠ 0 ∧ M.coeff q g ≠ 0 := by
  rw [coeff_mul] at hi
  obtain ⟨⟨p,q⟩,h,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact ⟨p, q, (Finset.mem_antidiagonal.mp h).symm,
    left_ne_zero_of_mul e, right_ne_zero_of_mul e⟩

theorem pow_support {f : M.A} (hf : M.aug f = 0) (n : ℕ)
    {i} (hi : M.coeff i (f^n) ≠ 0) : n ≤ i.degree := by
  induction n generalizing i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [pow_succ] at hi
    obtain ⟨p,q,rfl,hp,hq⟩ := M.mul_support hi
    have h : q.degree ≠ 0 := by
      rw [Ne, Finsupp.degree_eq_zero_iff]
      rintro rfl
      exact hq (by rw [coeff, M.const, hf, map_zero])
    rw [map_add]
    exact Nat.add_le_add (ih hp) (Nat.pos_of_ne_zero h)

theorem ι_X_pow (x : M.Row) (n : ℕ) :
    M.ι (M.X x ^ n) = .single (Finsupp.single x n) 1 := by
  rw [map_pow, M.ι_X, AddMonoidAlgebra.single_pow, Finsupp.smul_single,
    one_pow, smul_eq_mul, mul_one]

def Fresh (x : M.Row) (f : M.A) : Prop :=
  ∀ ⦃i⦄, M.coeff i f ≠ 0 → i x = 0

def vars (f : M.A) : Finset M.Row :=
  (M.ι f).coeff.support.biUnion Finsupp.support

theorem fresh_iff (x : M.Row) (f : M.A) :
    M.Fresh x f ↔ x ∉ M.vars f := by
  simp [Fresh, vars, coeff]

theorem fresh_one (x : M.Row) : M.Fresh x 1 := by
  intro i hi
  rw [coeff_one] at hi
  split at hi
  · subst i; rfl
  · contradiction

theorem fresh_X {x y : M.Row} (h : x ≠ y) : M.Fresh x (M.X y) := by
  intro i hi
  simp [coeff, M.ι_X, Finsupp.single_apply] at hi
  rw [← hi.1]
  simp [h.symm]

variable {M} {x : M.Row} {f g : M.A}

theorem Fresh.mul (hf : M.Fresh x f) (hg : M.Fresh x g) : M.Fresh x (f*g) := by
  intro i hi
  obtain ⟨p,q,rfl,hp,hq⟩ := M.mul_support hi
  rw [Finsupp.add_apply, hf hp, hg hq, add_zero]

theorem fresh_prod {K : Type*} {s : Finset K} {g : K → M.A}
    (h : ∀ k ∈ s, M.Fresh x (g k)) : M.Fresh x (∏ k ∈ s, g k) := by
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty]; exact M.fresh_one x
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk]
    exact (h k (Finset.mem_insert_self ..)).mul (ih fun k h' => h k (Finset.mem_insert_of_mem h'))

theorem fresh_zero (x : M.Row) : M.Fresh x 0 := by simp [Fresh,coeff]

theorem Fresh.add (hf : M.Fresh x f) (hg : M.Fresh x g) : M.Fresh x (f+g) := by
  intro i hi
  rw [coeff_add] at hi
  by_contra h
  have : M.coeff i f = 0 := by by_contra e; exact h (hf e)
  rw [this,zero_add] at hi; exact h (hg hi)

theorem Fresh.smul (hf : M.Fresh x f) (c : ℚ) : M.Fresh x (c • f) := by
  intro i hi
  simp [coeff] at hi
  exact hf (by intro (e : (M.ι f).coeff i = 0); rw [e,smul_zero] at hi; contradiction)

theorem Fresh.neg (hf : M.Fresh x f) : M.Fresh x (-f) := by simpa using hf.smul (-1)

/-! ## Faces -/

variable (M)

abbrev Axis := M.Exp →+ ℝ

structure Face (d : M.Axis) (f g : M.A) (r : ℝ) : Prop where
  fixed (i) : d i ≠ r → M.coeff i f = 0
  above (i) : r ≤ d i → M.coeff i f = M.coeff i g

variable {M} {d : M.Axis} {r s : ℝ} {f' g' : M.A}

theorem Face.cut (h : M.Face d f g r) (i) (hi : r < d i) :
    M.coeff i f = 0 ∧ M.coeff i g = 0 :=
  ⟨h.fixed i hi.ne', (h.above i hi.le).symm.trans (h.fixed i hi.ne')⟩

theorem Face.one : M.Face d 1 1 0 :=
  ⟨fun i hi => by rw [coeff_one,_root_.ite_eq_right]; rintro rfl; simp at hi,
    by simp⟩

theorem Face.zero : M.Face d 0 0 r := ⟨by simp [coeff],by simp⟩

theorem Face.add (h : M.Face d f g r) (k : M.Face d f' g' r) :
    M.Face d (f+f') (g+g') r :=
  ⟨fun i hi => by simp [coeff_add,h.fixed i hi,k.fixed i hi],
   fun i hi => by simp [coeff_add,h.above i hi,k.above i hi]⟩

theorem coeff_smul (c : ℚ) (i : M.Exp) (f : M.A) :
    M.coeff i (c • f) = c • M.coeff i f := by simp [coeff]

theorem Face.smul (h : M.Face d f g r) (c : ℚ) : M.Face d (c • f) (c • g) r :=
  ⟨fun i hi => by simp [coeff_smul,h.fixed i hi],
   fun i hi => by simp [coeff_smul,h.above i hi]⟩

theorem Face.hide (h : M.Face d f g r) (hs : r < s) : M.Face d 0 g s :=
  ⟨by simp [coeff], fun i hi => by rw [(h.cut i (hs.trans_le hi)).2]; simp [coeff]⟩

theorem Face.mul (h : M.Face d f g r) (k : M.Face d f' g' s) :
    M.Face d (f*f') (g*g') (r+s) := by
  constructor
  · intro i hi
    by_contra hn
    obtain ⟨p,q,rfl,hp,hq⟩ := M.mul_support hn
    apply hi
    rw [map_add, not_ne_iff.mp (mt (h.fixed p) hp), not_ne_iff.mp (mt (k.fixed q) hq)]
  intro i hi
  rw [coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl ?_
  rintro ⟨p,q⟩ e
  change M.coeff p f * M.coeff q f' = M.coeff p g * M.coeff q g'
  rw [←show p+q = i from Finset.mem_antidiagonal.mp e, map_add] at hi
  rcases lt_trichotomy r (d p) with l|l|l
  · simp [(h.cut p l).1,(h.cut p l).2]
  · rw [h.above p l.le, k.above q (by linarith)]
  · obtain ⟨a,b⟩ := k.cut q (by linarith)
    simp [a,b]

theorem face_prod {K : Type*} {t : Finset K} {f g : K → M.A} {a : K → ℝ}
    (h : ∀ k ∈ t, M.Face d (f k) (g k) (a k)) :
    M.Face d (∏ k ∈ t, f k) (∏ k ∈ t, g k) (∑ k ∈ t, a k) := by
  induction t using Finset.induction_on with
  | empty => simpa using Face.one
  | insert k t hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    exact (h k (by simp)).mul (ih fun k h' => h k (by simp [h']))

variable {J : Type}

section
variable [Fintype J] (M) (y : J → M.Row) (u : ℝ)

def axis : M.Axis where
  toFun i := u * ∑ j, i (y j)
  map_zero' := by simp
  map_add' := by simp [Finset.sum_add_distrib,mul_add]

theorem face_fixed (h : ∀ j, M.Fresh (y j) f) :
    M.Face (M.axis y u) f f 0 := by
  refine ⟨fun i hi => ?_, by simp⟩
  by_contra hn
  exact hi (by simp [axis,(h _ hn)])

theorem face_X (hy : Function.Injective y) (j : J) :
    M.Face (M.axis y u) (M.X (y j)) (M.X (y j)) u := by
  refine ⟨fun i hi => ?_, by simp⟩
  simp only [coeff,M.ι_X, AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  rw [_root_.ite_eq_right]
  rintro rfl
  exact hi (by simp [axis,Finsupp.single_apply,hy.eq_iff])

end

/-! ## Substitution from a scalar model -/

variable (M)
variable (F : J → M.A) (y : J → M.Row)

private theorem mono_support (hF : ∀ j, M.aug (F j) = 0) (m : J →₀ ℕ)
    {i : M.Exp} (hi : M.coeff i (m.prod fun j k => F j ^ k) ≠ 0) :
    m.degree ≤ i.degree := by
  induction m using Finsupp.induction generalizing i with
  | zero => simp
  | single_add j n m _ _ ih =>
    rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]), Finsupp.prod_single_index (by simp)] at hi
    obtain ⟨p,q,rfl,hp,hq⟩ := M.mul_support hi
    rw [map_add,map_add,Finsupp.degree_single]
    exact Nat.add_le_add (M.pow_support (hF j) _ hp) (ih hq)

open MvPolynomial

private theorem expand [Finite J] (hF : ∀ j, M.aug (F j) = 0)
    (p : M.Exp) (P : MvPolynomial J ℚ) :
    M.coeff p (aeval F P) =
      ∑ m ∈ (Finsupp.finite_of_degree_le p.degree).toFinset,
        P.coeff m • M.coeff p (m.prod fun j k => F j ^ k) := by
  induction P using MvPolynomial.induction_on' with
  | add _ _ hp hq => simp [coeff_add,hp,hq,add_smul,Finset.sum_add_distrib]
  | monomial m c =>
    rw [aeval_monomial, ←Algebra.smul_def, coeff_smul]
    simp only [coeff_monomial,ite_smul,zero_smul,Finset.sum_ite_eq]
    split
    · rfl
    · rename_i hm
      rw [not_ne_iff.mp (mt (M.mono_support F hF m) (by simpa using hm)),smul_zero]

/-- Post-composition matrix for substitution. At requested row monomial i,
enumerate row indices (u,m) in the old and scalar-model games. These have
total row degree no larger; left operators do not depend on tap choices. -/
theorem substitute [Finite J] (hF : ∀ j, M.aug (F j) = 0) (i : M.Exp) :
    ∃ (n : ℕ) (u : Fin n → M.Exp) (m : Fin n → (J →₀ ℕ)) (r : Fin n → R),
      (∀ j, (u j).degree + (m j).degree ≤ i.degree) ∧
      ∀ (P : MvPolynomial J ℚ) (g : M.A), M.coeff i (aeval F P * g) =
        ∑ j, r j * (P.coeff (m j) • M.coeff (u j) g) := by
  let s (p : M.Exp) : Finset (J →₀ ℕ) := (Finsupp.finite_of_degree_le p.degree).toFinset
  let I := Σ x : Finset.antidiagonal i, ↥(s x.val.1)
  let e := (Fintype.equivFin I).symm
  let u (x : I) := x.1.val.2
  let m (x : I) := x.2.val
  let r (x : I) := M.coeff x.1.val.1 ((m x).prod fun j k => F j ^ k)
  refine ⟨_, u ∘ e, m ∘ e, r ∘ e, fun j => ?_, fun P g => ?_⟩
  · let x := e j
    have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp x.1.property)
    rw [←this,map_add,add_comm]
    exact Nat.add_le_add (by simpa only [s,Set.Finite.mem_toFinset] using! x.2.property) le_rfl
  · apply Eq.trans _ (e.sum_comp (fun x => r x * (P.coeff (m x) • M.coeff (u x) g))).symm
    rw [coeff_mul, ←Finset.sum_attach, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [expand M F hF, ←Finset.sum_attach,Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by rw [smul_mul_assoc,mul_smul_comm]

private theorem mono_X (m : J →₀ ℕ) :
    M.ι (m.prod fun j k => M.X (y j) ^ k) = .single (m.mapDomain y) 1 := by
  induction m using Finsupp.induction with
  | zero => simp [AddMonoidAlgebra.one_def]
  | single_add j n m _ _ ih =>
    rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]), Finsupp.prod_single_index (by simp),
      map_mul, M.ι_X_pow, ih, AddMonoidAlgebra.single_mul_single,
      mul_one, Finsupp.mapDomain_add,Finsupp.mapDomain_single]

theorem substitute_fresh (hy : Function.Injective y) (u : M.Exp) (m : J →₀ ℕ)
    (hu : ∀ j, u (y j) = 0) (P : MvPolynomial J ℚ) (hg : ∀ j, M.Fresh (y j) g) :
    M.coeff (m.mapDomain y + u) (aeval (M.X ∘ y) P * g) = P.coeff m • M.coeff u g := by
  induction P using MvPolynomial.induction_on' with
  | add _ _ hp hq => simp [add_mul,coeff_add,hp,hq,add_smul]
  | monomial n c =>
    rw [aeval_monomial, ←Algebra.smul_def, smul_mul_assoc,coeff_smul,coeff_monomial]
    simp only [Function.comp_apply]
    split
    · subst n
      rw [coeff,map_mul,mono_X,AddMonoidAlgebra.coeff_single_mul_add,one_mul]; rfl
    · rename_i ne
      rw [zero_smul]
      by_contra hz
      have hn : M.coeff (m.mapDomain y + u) ((n.prod fun j k => M.X (y j) ^ k) * g) ≠ 0 :=
        fun h => hz (by rw [h,smul_zero])
      obtain ⟨p,q,e,hp,hq⟩ := M.mul_support hn
      simp [coeff,mono_X,Finsupp.single_apply] at hp
      exact ne (Finsupp.ext fun j => by
        have h := congrArg (fun i => i (y j)) e
        simpa [←hp.1,hu j,hg j hq,Finsupp.mapDomain_apply_of_injective hy] using h.symm)

end Arena
end Press
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
