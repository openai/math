module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Differential annihilator descent for Whittaker uniqueness
-/

@[expose] public section

noncomputable section

/-!
## A nilpotence lemma

A local algebra observation for Whittaker uniqueness on the rectangular model.
Suppose a test functional `T` obeys
`T(p f) = ∑ T(r_i D_i f)`, and the multipliers commute with the operators.
Then if each `r_i` is nilpotent on `T`, so is `p`.

Here tests simply mean smooth functions with specified support, not bundled.
We extend `T` arbitrarily (linearly) to all functions for convenience.
-/

namespace OAI.NumberTheory.Langlands.Arch.Boundary

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth with support inside `s`. -/
def Test (s : Set E) (f : E → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ tsupport f ⊆ s

variable {s : Set E} {f : E → ℂ}

lemma Test.mul (hf : Test s f) {a : E → ℂ} (ha : ContDiff ℝ ∞ a) :
    Test s (a * f) :=
  ⟨ha.mul hf.1, (tsupport_mul_subset_right ..).trans hf.2⟩

variable (s) (T : (E → ℂ) →ₗ[ℂ] ℂ)

/-- Multiplier nilpotent on a test functional. -/
def Nil (p : E → ℂ) : Prop :=
  ∃ n : ℕ, ∀ f, Test s f → T (p^n * f) = 0

lemma nil_of_reduction {ι : Type} [Fintype ι] (M : Submonoid (E → ℂ))
    (hM : ∀ q ∈ M, ContDiff ℝ ∞ q)
    {p : E → ℂ} (hp : p ∈ M) (r : ι → E → ℂ) (hr : ∀ i, r i ∈ M)
    (hn : ∀ i, Nil s T (r i))
    (D : ι → (E → ℂ) → E → ℂ)
    (hd : ∀ i f, Test s f → Test s (D i f))
    (h : ∀ q ∈ M, ∀ f, Test s f →
      T (p * q * f) = ∑ i, T (r i * q * D i f)) :
    Nil s T p := by
  classical
  choose N hN using hn
  suffices aux : ∀ (n : ℕ) (a : ι → ℕ), ∑ i, N i < n + ∑ i, a i →
      ∀ f, Test s f → T (p ^ n * (∏ i, r i ^ a i) * f) = 0 by
    refine ⟨(∑ i, N i)+1, fun f hf => ?_⟩
    simpa using aux ((∑ i, N i)+1) (fun _ => 0) (by simp) f hf
  intro n
  induction n with
  | zero =>
    intro a ha f hf
    obtain ⟨i, hi⟩ : ∃ i, N i < a i := by
      rw [zero_add] at ha
      by_contra! hn
      exact ha.not_ge (Finset.sum_le_sum (fun i _ => hn i))

    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi.le
    rw [pow_zero, one_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      hk, pow_add, mul_assoc (r i ^ N i), mul_assoc (r i ^ N i)]
    apply hN
    refine hf.mul (hM _ (M.mul_mem (M.pow_mem (hr _) _) ?_))
    exact M.prod_mem (fun i _ => M.pow_mem (hr i) _)
  | succ n ih =>
    intro a ha f hf
    rw [pow_succ', mul_assoc p]
    have hq : p ^ n * (∏ i, r i ^ a i) ∈ M :=
      M.mul_mem (M.pow_mem hp _) (M.prod_mem fun i _ => M.pow_mem (hr i) _)
    rw [h _ hq _ hf]
    refine Finset.sum_eq_zero fun i _ => ?_
    let b (j : ι) := (if j = i then 1 else 0) + a j
    have hb : ∑ j, b j = 1 + ∑ j, a j := by simp [b, Finset.sum_add_distrib]
    have hprod : ∏ j, r j ^ b j = r i * ∏ j, r j ^ a j := by
      simp only [b, pow_add, Finset.prod_mul_distrib]
      simp
    rw [mul_left_comm (r i), ← hprod]
    exact ih b (by omega) _ (hd i _ hf)

end OAI.NumberTheory.Langlands.Arch.Boundary

/-!
## Descending annihilators via differentiation

Suppose a test functional satisfies
`T(∂[(L x)u] f) = i ℓ(u) T(f)` for fixed vectors u; here the
derivative is in a fixed subspace V of directions, with varying
coefficients `L x`. We extend to u varying with x (constant in
V-directions). If all components of the direction vector are nilpotent
on T, the scalar `ℓ(u)` will be nilpotent too.
-/

namespace OAI.NumberTheory.Langlands.Arch.Boundary

open scoped ContDiff

variable {E V U : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

variable (s : Set E) (T : (E → ℂ) →ₗ[ℂ] ℂ)
  (ι : V →ₗ[ℝ] E) (L : E → U →ₗ[ℝ] V) (ell : U →ₗ[ℝ] ℝ)

/-- Differential covariance for all test functions with the specified support. -/
def Covariant : Prop :=
  ∀ u f, Test s f →
    T (fun x => fderiv ℝ f x (ι (L x u))) = Complex.I * ell u * T f

/-- Smooth multipliers constant along specified directions. -/
private def invM : Submonoid (E → ℂ) where
  carrier := { f | ContDiff ℝ ∞ f ∧ ∀ x v, f (x + ι v) = f x }
  one_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, fun x v => by simp [hf.2, hg.2]⟩

variable {s T ι L ell}

private lemma along {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (x d : E) :
    HasDerivAt (fun t : ℝ => f (x + t • d)) (fderiv ℝ f x d) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  simpa [Function.comp_def] using (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h

private lemma fderiv_mul {p : E → ℂ} (hp : p ∈ invM ι) {f : E → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : E) (v : V) :
    fderiv ℝ (p * f) x (ι v) = p x * fderiv ℝ f x (ι v) := by
  apply (along (f := p*f) (hp.1.mul hf) x (ι v)).unique
  have h (t : ℝ) : p (x + t • ι v) = p x := by rw [← map_smul, hp.2]
  simp only [Pi.mul_apply, h]
  exact (along hf x (ι v)).const_mul _

private lemma deriv_test (d : E) {f : E → ℂ} (hf : Test s f) :
    Test s (fun x => fderiv ℝ f x d) := by
  refine ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiff_const,
    Set.Subset.trans ?_ ((tsupport_fderiv_subset ℝ).trans hf.2)⟩
  refine closure_mono fun x hx h => hx ?_
  simp [h]

private lemma fixed (h : Covariant s T ι L ell)
    (u : U) {p : E → ℂ} (hp : p ∈ invM ι) {f : E → ℂ} (hf : Test s f) :
    T (fun x => ell u * (p x * f x)) =
      T (fun x => p x * (-Complex.I * fderiv ℝ f x (ι (L x u)))) := by
  rw [show (fun x => p x * (-Complex.I * fderiv ℝ f x (ι (L x u)))) =
    -Complex.I • (fun x => fderiv ℝ (p * f) x (ι (L x u))) from by
      ext x
      rw [Pi.smul_apply, fderiv_mul hp hf.1, smul_eq_mul, mul_left_comm]]
  rw [map_smul, h _ _ (hf.mul hp.1), smul_eq_mul]
  change T ((ell u : ℂ) • (p * f)) = _
  rw [map_smul, smul_eq_mul, ← mul_assoc, ← mul_assoc, neg_mul,
    Complex.I_mul_I, neg_neg, one_mul]

variable [FiniteDimensional ℝ U]

private lemma invM_coord {c : E → U} (hc : ContDiff ℝ ∞ c)
    (hi : ∀ x v, c (x + ι v) = c x) (z : U →ₗ[ℝ] ℝ) :
    (fun x => (z (c x) : ℂ)) ∈ invM ι :=
  ⟨Complex.ofRealCLM.contDiff.comp (z.toContinuousLinearMap.contDiff.comp hc),
    fun x v => by simp only [hi]⟩

private lemma varying (h : Covariant s T ι L ell)
    {c : E → U} (hc : ContDiff ℝ ∞ c) (hi : ∀ x v, c (x + ι v) = c x)
    {q : E → ℂ} (hq : q ∈ invM ι) {f : E → ℂ} (hf : Test s f) :
    T ((fun x => (ell (c x) : ℂ)) * q * f) =
    T (fun x => q x * (-Complex.I * fderiv ℝ f x (ι (L x (c x))))) := by
  let b := Module.finBasis ℝ U
  let t i x := b.repr (c x) i
  have he (x) : ∑ i, t i x • b i = c x := b.sum_repr _
  let p i := (fun x => (t i x : ℂ)) * q
  have hp i : p i ∈ invM ι := (invM ι).mul_mem (invM_coord hc hi (b.coord i)) hq
  calc
    _ = ∑ i, T (fun x => ell (b i) * (p i x * f x)) := by
      rw [← map_sum]
      congr 1
      ext x
      simp only [Pi.mul_apply, p, Finset.sum_apply]
      rw [← he x, map_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, Complex.ofReal_mul]
      ring
    _ = ∑ i, T (fun x => p i x * (-Complex.I * fderiv ℝ f x (ι (L x (b i))))) :=
      Finset.sum_congr rfl fun i _ => fixed h (b i) (hp i) hf
    _ = _ := by
      rw [← map_sum]
      congr 1
      ext x
      rw [Finset.sum_apply, ← he x, map_sum, map_sum, map_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [p, Pi.mul_apply, map_smul, Complex.real_smul]
      ring

/-- If all components `r i` of the direction `L x (c x)` are nilpotent,
so is `ell (c x)`, for smooth invariant coefficients. -/
lemma Covariant.nil (h : Covariant s T ι L ell)
    {c : E → U} (hc : ContDiff ℝ ∞ c) (hi : ∀ x v, c (x + ι v) = c x)
    {I : Type} [Fintype I] (r : I → E → ℝ) (b : I → V)
    (hr : ∀ i, ContDiff ℝ ∞ (r i))
    (hir : ∀ i x v, r i (x + ι v) = r i x)
    (he : ∀ x, (∑ i, r i x • b i) = L x (c x))
    (hn : ∀ i, Nil s T (fun x => (r i x : ℂ))) :
    Nil s T (fun x => (ell (c x) : ℂ)) := by
  refine nil_of_reduction s T (invM ι) (fun _ h => h.1)
    (invM_coord hc hi ell) (fun i x => (r i x : ℂ))
    (fun i => ⟨Complex.ofRealCLM.contDiff.comp (hr i), fun x v => by simp [hir]⟩)
    hn (fun i f x => -Complex.I * fderiv ℝ f x (ι (b i))) ?_ ?_
  · exact fun i _ hf => (deriv_test (ι (b i)) hf).mul (a := fun _ => -Complex.I) contDiff_const
  intro q hq f hf
  rw [varying h hc hi hq hf, ← map_sum]
  congr 1
  ext x
  rw [Finset.sum_apply, ← he x, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, Complex.real_smul, Pi.mul_apply]
  ring

end OAI.NumberTheory.Langlands.Arch.Boundary

/-!
## Initial-column minors and cofactors

Auxiliary algebra for Whittaker distribution uniqueness.
-/

namespace OAI.NumberTheory.Langlands.Arch.Boundary

open scoped ContDiff Matrix.Norms.Elementwise

variable {K : Type} [NormedField K] [NormedAlgebra ℝ K]
  {m n j : ℕ}

/-- Rectangular matrices. -/
abbrev M (m n : ℕ) (K : Type) := Matrix (Fin m) (Fin n) K

/-- Minor with selected rows and initial columns. -/
def minor (h : j ≤ n) (r : Fin j → Fin m) (x : M m n K) : K :=
  (x.submatrix r (Fin.castLE h)).det

private lemma contDiff_det (r : Fin j → Fin m) (c : Fin j → Fin n) :
    ContDiff ℝ ∞ (fun x : M m n K => (x.submatrix r c).det) := by
  simp only [Matrix.det_apply', Matrix.submatrix_apply]
  fun_prop

lemma contDiff_minor (h : j ≤ n) (r : Fin j → Fin m) :
    ContDiff ℝ ∞ (minor (K := K) h r) :=
  contDiff_det _ _

variable (h : j+1 ≤ n) (r : Fin j → Fin m)

/-- List of cofactors for expanding along a new last row. -/
def cof (x : M m n K) (a : Fin (j+1)) : K :=
  (-1) ^ (j + a.val) * (x.submatrix r (Fin.castLE h ∘ a.succAbove)).det

lemma contDiff_cof : ContDiff ℝ ∞ (cof (K := K) h r) :=
  contDiff_pi.mpr fun _ => contDiff_const.mul (contDiff_det _ _)

omit [NormedAlgebra ℝ K]

lemma cof_last (x : M m n K) :
    cof h r x (Fin.last j) = minor (le_of_lt h) r x := by
  rw [cof, Fin.val_last, Fin.succAbove_last, ← two_mul, pow_mul]
  norm_num
  rfl

lemma sum_cof (x : M m n K) (i : Fin m) :
    ∑ a, x i (Fin.castLE h a) * cof h r x a =
      minor h (Fin.snoc r i) x := by
  rw [minor, Matrix.det_succ_row _ (Fin.last j)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cof, Fin.val_last, Matrix.submatrix_apply, Fin.snoc_last,
    Matrix.submatrix_submatrix, Fin.succAbove_last]
  have he : Fin.snoc r i ∘ Fin.castSucc = r := by ext; simp
  rw [he]
  ring

end OAI.NumberTheory.Langlands.Arch.Boundary

/-!
## Rectangular boundary descent

Core algebraic argument for uniqueness of Whittaker functionals. A test functional
on rectangular matrices with differential Whittaker covariance cannot live on
the rank-drop boundary of the first columns (in a finite-order sense).

Suppose all real components of each minor in the first j+1 columns are nilpotent.
A cofactor vector lets us use the covariance equation (differentiating column j+2)
with direction entries of exactly this type. Its last coefficient is a j-column
minor; varying the scalar multiplier, we conclude all real components of those
minors are nilpotent. Descend to size zero.
-/

namespace OAI.NumberTheory.Langlands.Arch.Boundary

open scoped ContDiff Matrix.Norms.Elementwise

variable {K : Type} [NormedField K] [NormedAlgebra ℝ K]
  {m n j : ℕ}

/-- Insert a column. -/
def colEmb (k : Fin n) : (Fin m → K) →ₗ[ℝ] M m n K where
  toFun v := Matrix.of fun i j => if j = k then v i else 0
  map_add' _ _ := by ext; simp; split <;> simp
  map_smul' _ _ := by ext; simp

lemma colEmb_apply (k : Fin n) (v : Fin m → K) (i : Fin m) (a : Fin n) :
    colEmb k v i a = if a = k then v i else 0 := rfl

/-- Linear combination of first columns. -/
def mix (h : j ≤ n) (x : M m n K) :
    (Fin j → K) →ₗ[ℝ] (Fin m → K) where
  toFun u i := ∑ a, x i (Fin.castLE h a) * u a
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.smul_sum]


private lemma cols_inv (h : j < n) (x : M m n K) (v : Fin m → K) (i : Fin m) (a : Fin j) :
    (x + colEmb ⟨j,h⟩ v) i (Fin.castLE h.le a) = x i (Fin.castLE h.le a) := by
  rw [Matrix.add_apply, colEmb_apply, ite_eq_right, add_zero]
  exact fun he => a.isLt.ne (congrArg Fin.val he)

private lemma minor_inv (h : j < n) (r : Fin j → Fin m) (x : M m n K) (v : Fin m → K) :
    minor h.le r (x + colEmb ⟨j,h⟩ v) = minor h.le r x := by
  unfold minor
  congr 1
  ext
  exact cols_inv ..

private lemma cof_inv (h : j+1 < n) (r : Fin j → Fin m) (x : M m n K) (v : Fin m → K) :
    cof h.le r (x + colEmb ⟨j+1,h⟩ v) = cof h.le r x := by
  funext a
  unfold cof
  congr 2
  ext
  exact cols_inv ..

variable (s : Set (M m n K)) (T : (M m n K → ℂ) →ₗ[ℂ] ℂ)

/-- Nilpotence of all real components of initial-column minors of given size. -/
def MinorNil (h : j ≤ n) : Prop :=
  ∀ (r : Fin j → Fin m) (L : K →ₗ[ℝ] ℝ),
    Nil s T (fun x => (L (minor h r x) : ℂ))


/-- Differential Whittaker covariance, one column at a time. -/
def RectCovariant (l : K →ₗ[ℝ] ℝ) : Prop :=
  ∀ (j : ℕ) (h : j+1 < n),
    Covariant s T (colEmb ⟨j+1,h⟩) (mix h.le) (l.comp (LinearMap.proj (Fin.last j)))

variable [FiniteDimensional ℝ K] {l : K →ₗ[ℝ] ℝ}

lemma component (hl : l ≠ 0) (L : K →ₗ[ℝ] ℝ) :
    ∃ b : K, ∀ x, L x = l (b * x) := by
  let A : K →ₗ[ℝ] Module.Dual ℝ K :=
    { toFun := fun b => l.comp (LinearMap.mul ℝ K b)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  suffices Function.Surjective A by
    obtain ⟨b,rfl⟩ := this L
    exact ⟨b, fun _ => rfl⟩
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm, injective_iff_map_eq_zero]
  intro b hb
  by_contra hb'
  apply hl
  ext x
  have h : l (b * (x / b)) = 0 := DFunLike.congr_fun hb _
  rwa [mul_div_cancel₀ _ hb'] at h

variable {s T}

lemma MinorNil.pred (hl : l ≠ 0) (ht : RectCovariant s T l) (h : j+1 < n)
    (hn : MinorNil s T h.le) :
    MinorNil (j := j) s T (by omega) := by
  intro r L
  obtain ⟨a, ha⟩ := component hl L
  let c (x : M m n K) := a • cof h.le r x
  have hc : ContDiff ℝ ∞ c := (contDiff_const (c := a)).smul (contDiff_cof h.le r)
  have hi x v : c (x + colEmb ⟨j+1,h⟩ v) = c x := by
    unfold c
    rw [cof_inv]
  let ell : (Fin (j+1) → K) →ₗ[ℝ] ℝ := l.comp (LinearMap.proj (Fin.last j))
  have he x : L (minor (by omega) r x) = ell (c x) := by
    rw [ha]
    change _ = l (a * cof h.le r x _)
    rw [cof_last]
  simp_rw [he]
  let b := Module.finBasis ℝ K
  let L' i := (b.coord i).comp (LinearMap.mul ℝ K a)
  let mnr i := minor (K := K) h.le (Fin.snoc r i)
  have hm x i : mix h.le x (c x) i = a * mnr i x := by
    change ∑ k, x i (Fin.castLE h.le k) * c x k = _
    unfold mnr
    rw [← sum_cof, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact mul_left_comm _ a _

  refine (ht j h).nil hc hi
    (I := Fin m × Fin (Module.finrank ℝ K))
    (fun p x => L' p.2 (mnr p.1 x))
    (fun p => Pi.single p.1 (b p.2)) ?_ ?_ ?_ (fun p => hn _ (L' p.2))
  · exact fun p => (L' p.2).toContinuousLinearMap.contDiff.comp (contDiff_minor ..)
  · intro p x v
    unfold mnr
    rw [minor_inv]
  · intro x
    funext i
    rw [hm, Fintype.sum_prod_type]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      exact b.sum_repr _
    · intro k _ hki; simp [Ne.symm hki]
    · simp


/-- Descend from nilpotence of minors to vanishing on all tests. -/
theorem MinorNil.vanish (hl : l ≠ 0) (ht : RectCovariant s T l) (h : j < n)
    (hn : MinorNil s T h.le)
    {f : M m n K → ℂ} (hf : Test s f) : T f = 0 := by
  induction j with
  | zero =>
    obtain ⟨a,ha⟩ : ∃ a, l a ≠ 0 := by
      by_contra! e
      exact hl (LinearMap.ext e)
    let L := l.comp (LinearMap.mul ℝ K a)
    obtain ⟨d,hd⟩ := hn Fin.elim0 L
    have he : (fun x => (L (minor h.le Fin.elim0 x) : ℂ)) ^ d * f = (l a : ℂ)^d • f := by
      ext x
      simp [minor, L]
    have := hd f hf
    rw [he, map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (by exact_mod_cast ha))
  | succ j ih =>
    exact ih (by omega) (MinorNil.pred hl ht h hn)

end OAI.NumberTheory.Langlands.Arch.Boundary
