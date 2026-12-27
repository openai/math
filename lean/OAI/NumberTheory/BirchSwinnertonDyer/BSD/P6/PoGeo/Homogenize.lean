module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Poly

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open MvPolynomial

variable {R S : Type} [CommRing R] [CommRing S] {d n : ℕ}

def omitExp (i : Fin (d+1)) (u : Fin (d+1) →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (u ∘ i.succAbove)

@[simp]
lemma omitExp_apply (i : Fin (d+1)) (u : Fin (d+1) →₀ ℕ) (j : Fin d) :
    omitExp i u j = u (i.succAbove j) := rfl

lemma degree_omitExp (i : Fin (d+1)) (u : Fin (d+1) →₀ ℕ) :
    u i + (omitExp i u).degree = u.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succAbove u i]
  simp only [omitExp_apply]

def raiseExp (i : Fin (d+1)) (n : ℕ) (u : Fin d →₀ ℕ) : Fin (d+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (i.insertNth (n - u.degree) u)

@[simp]
lemma raiseExp_self (i : Fin (d+1)) (n : ℕ) (u : Fin d →₀ ℕ) :
    raiseExp i n u i = n - u.degree := by simp [raiseExp]

@[simp]
lemma raiseExp_succ (i : Fin (d+1)) (n : ℕ) (u : Fin d →₀ ℕ) (j : Fin d) :
    raiseExp i n u (i.succAbove j) = u j := by simp [raiseExp]

@[simp]
lemma omit_raise (i : Fin (d+1)) (n : ℕ) (u : Fin d →₀ ℕ) :
    omitExp i (raiseExp i n u) = u := by ext; simp

lemma degree_raise (i : Fin (d+1)) {u : Fin d →₀ ℕ} (h : u.degree ≤ n) :
    (raiseExp i n u).degree = n := by rw [← degree_omitExp i]; simp [h]

lemma raise_omit (i : Fin (d+1)) {u : Fin (d+1) →₀ ℕ} (h : u.degree = n) :
    raiseExp i n (omitExp i u) = u := by
  ext j
  induction j using Fin.succAboveCases i
  · rw [raiseExp_self, ← h, ← degree_omitExp i u]; simp
  · simp

/-- Homogenization to degree n (exact on degree ≤ n). -/
def raise (i : Fin (d+1)) (n : ℕ) :
    MvPolynomial (Fin d) R →ₗ[R] MvPolynomial (Fin (d+1)) R :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
    Finsupp.lmapDomain R R (raiseExp i n) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

lemma raise_monomial (i : Fin (d+1)) (n : ℕ) (u : Fin d →₀ ℕ) (a : R) :
    raise i n (monomial u a) = monomial (raiseExp i n u) a := by
  apply (AddMonoidAlgebra.coeffLinearEquiv R).injective
  exact Finsupp.mapDomain_single

/-- Dehomogenize at variable i. -/
def lower (i : Fin (d+1)) :
    MvPolynomial (Fin (d+1)) R →ₐ[R] MvPolynomial (Fin d) R :=
  aeval (i.insertNth 1 X)

lemma lower_monomial (i : Fin (d+1)) (u : Fin (d+1) →₀ ℕ) (a : R) :
    lower i (monomial u a) = monomial (omitExp i u) a := by
  rw [lower, aeval_monomial, monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_succAbove _ i,
    Finsupp.prod_fintype]
  all_goals simp

@[simp] lemma lower_X_self (i : Fin (d+1)) :
    lower i (X i : MvPolynomial _ R) = 1 := by simp [lower]

@[simp] lemma lower_X_succ (i : Fin (d+1)) (j : Fin d) :
    lower i (X (i.succAbove j) : MvPolynomial _ R) = X j := by simp [lower]

@[simp] lemma lower_C (i : Fin (d+1)) (a : R) : lower i (C a) = C a := by simp [lower]

@[simp]
lemma lower_raise (i : Fin (d+1)) (n : ℕ) (p : MvPolynomial (Fin d) R) :
    lower i (raise i n p) = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial => rw [raise_monomial, lower_monomial, omit_raise]
  | add _ _ hp hq => rw [map_add, map_add, hp, hq]

lemma raise_lower (i : Fin (d+1)) {p : MvPolynomial (Fin (d+1)) R}
    (h : p.IsHomogeneous n) : raise i n (lower i p) = p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [lower_monomial, raise_monomial, raise_omit i (h.degree_eq_sum_deg_support hu).symm]

lemma raise_homog (i : Fin (d+1)) {p : MvPolynomial (Fin d) R}
    (h : p.totalDegree ≤ n) : (raise i n p).IsHomogeneous n := by
  rw [p.as_sum, map_sum]
  rw [← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun u hu => ?_
  rw [raise_monomial]
  exact isHomogeneous_monomial _ (degree_raise i ((le_totalDegree hu).trans h))

lemma lower_degree_le (i : Fin (d+1)) (p : MvPolynomial (Fin (d+1)) R) :
    (lower i p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun u hu => ?_
  rw [lower_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hu))
  change (omitExp _ _).degree ≤ u.degree
  rw [← degree_omitExp i u]
  exact Nat.le_add_left ..

lemma raise_map (i : Fin (d+1)) (n : ℕ) (f : R →+* S) (p : MvPolynomial (Fin d) R) :
    raise i n (MvPolynomial.map f p) = MvPolynomial.map f (raise i n p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial => simp only [map_monomial, raise_monomial]
  | add p q hp hq => simp only [map_add, hp, hq]

lemma lower_map (i : Fin (d+1)) (f : R →+* S) (p : MvPolynomial (Fin (d+1)) R) :
    lower i (MvPolynomial.map f p) = MvPolynomial.map f (lower i p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial => simp only [map_monomial, lower_monomial]
  | add p q hp hq => simp only [map_add, hp, hq]

lemma eval_lower (i : Fin (d+1)) (p : MvPolynomial (Fin (d+1)) R) (x : Fin d → R) :
    eval x (lower i p) = eval (i.insertNth 1 x) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    induction j using Fin.succAboveCases i <;> simp [hp]

lemma raise_unique (i : Fin (d+1)) (p : MvPolynomial (Fin d) R)
    {q : MvPolynomial (Fin (d+1)) R} (h : q.IsHomogeneous n) (he : lower i q = p) :
    raise i n p = q := he ▸ raise_lower i h

lemma raise_mul (i : Fin (d+1)) {p q : MvPolynomial (Fin d) R} {m : ℕ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ m) :
    raise i (n + m) (p * q) = raise i n p * raise i m q :=
  raise_unique _ _ ((raise_homog i hp).mul (raise_homog i hq)) (by simp)

lemma raise_succ (i : Fin (d+1)) {p : MvPolynomial (Fin d) R} (hp : p.totalDegree ≤ n) :
    raise i (n+1) p = raise i n p * X i :=
  raise_unique _ _ ((raise_homog i hp).mul (isHomogeneous_X R i)) (by simp)

lemma eval_scale {ι : Type} {p : MvPolynomial ι R} (hp : p.IsHomogeneous n)
    (a : R) (x : ι → R) : eval (a • x) p = a^n * eval x p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [eval_monomial, eval_monomial, hp.degree_eq_sum_deg_support hu]
  unfold Finsupp.prod
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [mul_left_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
