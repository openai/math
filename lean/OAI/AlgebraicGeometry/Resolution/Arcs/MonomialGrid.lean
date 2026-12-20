module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import OAI.Analysis.Nonarchimedean.NormedSpace.Orthogonality
public import OAI.Analysis.Nonarchimedean.SphericalCompleteness
public import OAI.LinearAlgebra.Unitriangular.Basic
public import OAI.RingTheory.Frobenius.Reindex
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.Finite
import OAI.Analysis.Nonarchimedean.NormedSpace.Basis

/-!
# Monomial grids and Cartier coefficients

A `MonomialGrid` consists of a p-basis of `L` and selected powers of its
elements that p-span the coefficient field `D`. On the selected (horizontal)
axes one reduces exponents modulo the corresponding powers of p. Bounding
the remaining (vertical) exponents by `N` gives a finite monomial basis for
the window of height `N`.

Cartier coefficients for the grid take the window of height `p * N` into
that of height `N`. For any polynomial p-basis, `MonomialGrid.exists_cartier_denominator`
gives a nonzero polynomial `J` such that each Cartier operator of that basis,
multiplied by `J`, preserves all sufficiently large windows of height `p * N`.

Suppose `D` is spherically complete and the coefficient ring contains units
of every positive norm. Then `MonomialGrid.exists_orthonormal_frame` pairs a
scaled monomial basis with an orthonormal one. The unitriangular change of
basis is used in the construction of Cartier frames.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius Filter

variable {p n : ℕ} {D L : Type*}

/-- A p-basis of `L` with selected p-powers of its coordinates lying in `D`.
These powers p-span `D`. Their exponents give the horizontal side lengths of
a monomial grid, leaving the other axes unbounded. -/
structure MonomialGrid [Field L] (p : ℕ) (D : Type*) [Field D] [Algebra D L] (r : Fin n → L) where
  /-- A power of p on horizontal axes and zero on vertical axes. -/
  side : Fin n → ℕ
  shape : ∀ i, side i = 0 ∨ ∃ k, side i = p ^ k
  parameter : Fin n → D
  root : ∀ i, r i ^ side i = algebraMap D L (parameter i)
  spanning : IsPSpanning p parameter
  pBasis : IsPBasis p r

namespace MonomialGrid

section

variable [Field D] [Field L] [Algebra D L] {r : Fin n → L} (g : MonomialGrid p D r)

/-! ## Exponents and reduction -/

def monomial {M : Type*} [CommMonoid M] (r : Fin n → M) (e : Fin n → ℕ) :=
  ∏ i, r i ^ e i

lemma monomial_add {M : Type*} [CommMonoid M] (r : Fin n → M) (e f : Fin n → ℕ) :
    monomial r (e + f) = monomial r e * monomial r f := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

lemma carry (e f : Fin n → ℕ) :
    algebraMap D L (monomial g.parameter f) * monomial r e = monomial r (g.side * f + e) := by
  rw [monomial_add]
  simp [monomial, pow_mul, g.root]

/-- The range of reduced exponents (no restriction on vertical exponents). -/
def fundamental : Set (Fin n → ℕ) :=
  {e | ∀ i, e i % g.side i = e i}

def reduce (e : Fin n → ℕ) : g.fundamental :=
  ⟨fun i => e i % g.side i, fun _ => Nat.mod_mod ..⟩

lemma factor (e : Fin n → ℕ) :
    monomial r e = algebraMap D L (monomial g.parameter (fun i => e i / g.side i)) *
      monomial r (g.reduce e).1 := by
  rw [g.carry]
  exact congrArg (monomial r) (funext fun i => (Nat.div_add_mod _ _).symm)

/-- Bound on vertical exponents only. -/
def HasVerticalBound (N : ℕ) (e : Fin n → ℕ) : Prop :=
  ∀ i, g.side i = 0 → e i ≤ N

lemma hasVerticalBound_reduce {N} {e} (h : g.HasVerticalBound N e) : g.HasVerticalBound N (g.reduce e).1 :=
  fun i hi => (Nat.mod_le ..).trans (h i hi)

lemma bounded (e : g.fundamental) {N} (h : g.HasVerticalBound N e.1) (i) :
    e.1 i < g.side i + N + 1 := by
  rcases (g.side i).eq_zero_or_pos with h0 | h0
  · have := h i h0
    omega
  · rw [← e.2 i]
    exact (Nat.mod_lt _ h0).trans (by omega)

lemma finite_hasVerticalBound (N : ℕ) : Finite {e : g.fundamental // g.HasVerticalBound N e.1} :=
  Finite.of_injective (fun e i => (⟨e.1.1 i, g.bounded _ e.2 i⟩ : Fin _))
    (fun _ _ he => Subtype.ext (Subtype.ext (funext fun i =>
      congrArg Fin.val (congrFun he i))))

private lemma comparable (k : ℕ) (i) :
    g.side i ∣ p ^ k ∨ p ^ k ∣ g.side i := by
  rcases g.shape i with h | ⟨j, h⟩
  · exact Or.inr (h ▸ dvd_zero _)
  rw [h]
  exact (le_total j k).imp (pow_dvd_pow _) (pow_dvd_pow _)

private lemma separates (k : ℕ) (e f : g.fundamental) (t : Fin n → ℕ)
    (hf : ∀ i, f.1 i < p ^ k)
    (h : ∀ i, (g.side i * t i + f.1 i) % (p ^ k) = e.1 i) :
    e = f := by
  apply Subtype.ext
  funext i
  rcases g.comparable k i with hdiv | ⟨a, ha⟩
  · rw [← e.2 i, ← h, Nat.mod_mod_of_dvd _ hdiv, Nat.mul_add_mod, f.2 i]
  · rw [← h, ha, mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (hf i)]

/-! ## Cartier coefficients of monomials -/

private lemma coeff_monomial_mem {q : ℕ} [NeZero q] (pBasis : IsPBasis q r)
    (i : Fin n → Fin q) (M : Submodule D L) (e : Fin n → ℕ)
    (h : (∀ j, e j % q = (i j).val) → monomial r (fun j => e j / q) ∈ M) :
    pBasis.coeff (monomial r e) i ∈ M := by
  let t (j) : Fin q := ⟨e j % q, Nat.mod_lt _ (NeZero.pos q)⟩
  have factor : monomial r e = monomial r (fun j => e j / q) ^ q * pMonomial r t := by
    simp only [monomial, pMonomial_eq, t, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← pow_mul', ← pow_add, Nat.div_add_mod]
  rw [factor, pBasis.coeff_pow_mul, pBasis.coeff_pMonomial, Pi.smul_apply]
  rcases eq_or_ne i t with rfl | hne
  · rw [Pi.single_eq_same, smul_eq_mul, mul_one]
    exact h (fun _ => rfl)
  · rw [Pi.single_eq_of_ne hne, smul_zero]
    exact M.zero_mem

/-- Cartier on a single term. Expand the scalar over q-th powers using horizontals.
The resulting shifts in exponents are horizontal and by whole side lengths. -/
private lemma coeff_term_mem {q : ℕ} [NeZero q] [IsFrobeniusExponent L q]
    (pBasis : IsPBasis q r) (hx : IsPSpanning q g.parameter)
    (i : Fin n → Fin q) (M : Submodule D L) (c : D) (e : Fin n → ℕ)
    (h : ∀ t : Fin n → ℕ,
      (∀ j, (g.side j * t j + e j) % q = (i j).val) →
      monomial r (fun j => (g.side j * t j + e j) / q) ∈ M) :
    pBasis.coeff (c • monomial r e) i ∈ M := by
  obtain ⟨d, rfl⟩ := hx c
  rw [Algebra.smul_def, pSum_eq, map_sum, Finset.sum_mul, pBasis.coeff_sum, Finset.sum_apply]
  apply M.sum_mem
  intro t _
  rw [map_mul, map_pow, mul_assoc, pBasis.coeff_pow_mul, Pi.smul_apply, smul_eq_mul,
    ← Algebra.smul_def]
  apply M.smul_mem
  rw [pMonomial_eq, ← monomial, g.carry]
  exact coeff_monomial_mem pBasis i M _ (h _)

/-- Distinct reduced exponents give D-linearly independent monomials. Use a
sufficiently large power q to separate their Cartier supports. -/
lemma linearIndependent [Fact p.Prime] [CharP D p] [CharP L p] :
    LinearIndependent D (fun e : g.fundamental => monomial r e.1) := by
  rw [linearIndependent_iff']
  intro s c h e he
  by_contra hne
  let k := s.sup (fun f => Finset.univ.sup f.val)
  have hk (f) (hf : f ∈ s) (j) : f.val j < p ^ k :=
    ((Finset.le_sup (f := f.val) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun f => Finset.univ.sup f.val) hf)).trans_lt
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  have pBasis := g.pBasis.pow k
  let i (j) : Fin (p ^ k) := ⟨_, hk e he j⟩
  have h' := congrArg (fun v => pBasis.coeff ((c e)⁻¹ • v) i) h
  rw [Finset.smul_sum, pBasis.coeff_sum, Finset.sum_apply,
    Finset.sum_eq_single_of_mem e he] at h'
  · rw [inv_smul_smul₀ hne, show monomial r e.val = pMonomial r i by rw [pMonomial_eq]; rfl,
      pBasis.coeff_pMonomial, Pi.single_eq_same, smul_zero, pBasis.coeff_zero, Pi.zero_apply] at h'
    exact one_ne_zero h'
  · intro f hf hne
    rw [smul_smul]
    exact g.coeff_term_mem pBasis (g.spanning.pow k) i ⊥ _ _
      (fun t h => False.elim (hne (g.separates k e f t (hk f hf) h).symm))

/-! ## Windows -/

section

variable (R : Type*) [CommRing R] [Algebra R L] {N M : ℕ}

/-- Span of monomials through vertical box degree N. -/
def window (N : ℕ) : Submodule R L :=
  Submodule.span R (monomial r '' {e | g.HasVerticalBound N e})

lemma window_mono : Monotone (g.window R) :=
  fun _ _ h => Submodule.span_mono
    (Set.image_mono (fun _ he i hi => (he i hi).trans h))

lemma monomial_mem {e} (h : g.HasVerticalBound N e) : monomial r e ∈ g.window R N :=
  Submodule.subset_span ⟨e, h, rfl⟩

lemma one_mem (N : ℕ) : 1 ∈ g.window R N := by
  simpa [monomial] using g.monomial_mem R (e := 0) (N := N) (by intro i hi; simp)

variable {R}

lemma mul_mem {x y} (hx : x ∈ g.window R N) (hy : y ∈ g.window R M) :
    x * y ∈ g.window R (N + M) := by
  have : g.window R N * g.window R M ≤ g.window R (N + M) := by
    unfold window
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨e, he, rfl⟩, _, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨e + f, fun i hi => add_le_add (he i hi) (hf i hi), monomial_add r e f⟩
  exact this (Submodule.mul_mem_mul hx hy)

variable (R)

/-- The ring consisting of the union of the windows. -/
def polynomial : Subring L where
  carrier := {x | ∀ᶠ N in atTop, x ∈ g.window R N}
  zero_mem' := Eventually.of_forall fun _ => Submodule.zero_mem _
  one_mem' := Eventually.of_forall (g.one_mem R)
  add_mem' hx hy := Eventually.mono (Eventually.and hx hy)
    (fun _ h => Submodule.add_mem _ h.1 h.2)
  neg_mem' hx := Eventually.mono hx (fun _ => Submodule.neg_mem _)
  mul_mem' hx hy := by
    obtain ⟨N, hx⟩ := Eventually.exists hx
    obtain ⟨M, hy⟩ := Eventually.exists hy
    exact (eventually_ge_atTop (N + M)).mono
      (fun _ h => g.window_mono R h (g.mul_mem hx hy))

lemma mem_polynomial {x} :
    x ∈ g.polynomial R ↔ ∀ᶠ N in atTop, x ∈ g.window R N :=
  Iff.rfl

lemma algebraMap_mem_polynomial (c : R) : algebraMap R L c ∈ g.polynomial R :=
  Eventually.of_forall fun N => by
    simpa [Algebra.smul_def] using (g.window R N).smul_mem c (g.one_mem R N)

lemma variable_mem_polynomial (i) : r i ∈ g.polynomial R :=
  (eventually_ge_atTop 1).mono fun N h => by
    let e : Fin n → ℕ := Pi.single i (1 : ℕ)
    have hm : monomial r e = r i := by
      rw [monomial, Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
      · simp [e]
      · intro j _ hj
        simp [e, hj]
    rw [← hm]
    apply g.monomial_mem
    intro j _
    rcases eq_or_ne j i with rfl | hne
    · simpa [e] using h
    · simp [e, hne]

variable {R}

lemma polynomial_le {S : Subring L}
    (hR : ∀ c, algebraMap R L c ∈ S) (hr : ∀ i, r i ∈ S) :
    g.polynomial R ≤ S := by
  intro x hx
  obtain ⟨N, hw⟩ := ((g.mem_polynomial R).mp hx).exists
  clear hx
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, -, rfl⟩ := hx
    exact prod_mem fun i _ => pow_mem (hr i) _
  | zero => exact S.zero_mem
  | add _ _ _ _ hx hy => exact S.add_mem hx hy
  | smul _ _ _ hx =>
    rw [Algebra.smul_def]
    exact S.mul_mem (hR _) hx

lemma window_mem_polynomial {x N}
    (hx : x ∈ g.window R N) : x ∈ g.polynomial R :=
  (eventually_ge_atTop N).mono fun _ h => g.window_mono R h hx

variable (R)

/-- The reduced monomials suffice for the window. -/
lemma window_eq_span (hx : ∀ i, ∃ c : R, algebraMap R L c = algebraMap D L (g.parameter i))
    (N : ℕ) :
    g.window R N = Submodule.span R (Set.range (
      fun e : {e : g.fundamental // g.HasVerticalBound N e.1} => monomial r e.1.1)) := by
  apply le_antisymm
  · rw [window, Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    choose d hd using hx
    have hc (f) : algebraMap D L (monomial g.parameter f) = algebraMap R L (monomial d f) := by
      simp [monomial, hd]
    rw [g.factor e, hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨g.reduce e, g.hasVerticalBound_reduce he⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    exact g.monomial_mem R e.2

end

section

variable [Fact p.Prime] [CharP L p]

/-- Cartier shrinks windows. -/
lemma coeff_mem_window {N : ℕ} {v} (hv : v ∈ g.window D (p * N)) (i) :
    g.pBasis.coeff v i ∈ g.window D N := by
  suffices ∀ c : D, g.pBasis.coeff (c • v) i ∈ g.window D N by
    simpa using this 1
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e, he, rfl⟩ := hv
    intro c
    apply g.coeff_term_mem g.pBasis g.spanning
    intro t _
    exact g.monomial_mem D (fun j hj => Nat.div_le_of_le_mul (by simpa [hj] using he j hj))
  | zero => simp
  | add x y _ _ hx hy =>
    intro c
    rw [smul_add, g.pBasis.coeff_add]
    exact Submodule.add_mem _ (hx c) (hy c)
  | smul d _ _ ih =>
    intro c
    rw [smul_smul]
    exact ih _

lemma coeff_mem_polynomial {v} (hv : v ∈ g.polynomial D) (i) :
    g.pBasis.coeff v i ∈ g.polynomial D := by
  rw [g.mem_polynomial] at *
  exact hv.mono fun _ h => g.coeff_mem_window
    (g.window_mono D (Nat.le_mul_of_pos_left _ (NeZero.pos p)) h) _

/-! ## A common denominator for Cartier coefficients -/

open scoped Matrix in
/-- A common denominator for the Cartier operators of a polynomial p-basis.
For large `N`, the cleared operators preserve the window of height `p * N`.
The reduction in height absorbs the degrees of the adjugate matrix entries. -/
lemma exists_cartier_denominator {b : Fin n → L} (hb : IsPBasis p b)
    (h : ∀ i, b i ∈ g.polynomial D) :
    ∃ J ∈ g.polynomial D, J ≠ 0 ∧
      ∀ᶠ N in atTop, ∀ v ∈ g.window D (p * N), ∀ i,
        J * hb.coeff v i ∈ g.window D (p * N) := by
  let T : Matrix (Fin n → Fin p) (Fin n → Fin p) L :=
    Matrix.of fun i j => g.pBasis.coeff (pMonomial b j) i
  have transition (v) : T *ᵥ hb.coeff v = g.pBasis.coeff v := by
    have h' := congrArg g.pBasis.coeff (hb.pSum_coeff v)
    rw [pSum_eq, g.pBasis.coeff_sum] at h'
    rw [← h']
    ext i
    simp only [g.pBasis.coeff_pow_mul]
    simp [T, Matrix.mulVec, dotProduct, mul_comm]
  have unit : IsUnit T.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
    intro v
    exact ⟨_, (transition _).trans (g.pBasis.coeff_pSum v)⟩
  have entry (i j) : T i j ∈ g.polynomial D := by
    apply g.coeff_mem_polynomial
    rw [pMonomial_eq]
    exact prod_mem (fun k _ => pow_mem (h k) _)
  have det_mem (A : Matrix (Fin n → Fin p) (Fin n → Fin p) L)
      (hA : ∀ i j, A i j ∈ g.polynomial D) :
      A.det ∈ g.polynomial D := by
    rw [Matrix.det_apply']
    exact sum_mem fun _ _ =>
      (g.polynomial D).mul_mem (intCast_mem _ _) (prod_mem fun _ _ => hA _ _)
  have adj : ∀ᶠ N in atTop, ∀ i j, T.adjugate i j ∈ g.window D N := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (g.mem_polynomial D).mp ?_
    rw [Matrix.adjugate_apply]
    apply det_mem
    intro k t
    rw [Matrix.updateRow_apply, Pi.single_apply]
    split
    · split
      · exact (g.polynomial D).one_mem
      · exact zero_mem _
    · exact entry k t
  refine ⟨T.det, det_mem _ entry, unit.ne_zero, ?_⟩
  filter_upwards [adj] with N hN v hv i
  have : T.det • hb.coeff v = T.adjugate *ᵥ g.pBasis.coeff v := by
    rw [← transition, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  change (T.det • hb.coeff v) i ∈ _
  rw [this]
  have hle : N + N ≤ p * N := by
    simpa only [two_mul] using Nat.mul_le_mul_right N (Fact.out : p.Prime).two_le
  apply g.window_mono D hle
  exact Submodule.sum_mem _ fun j _ => g.mul_mem (hN i j) (g.coeff_mem_window hv j)

end

/-! ## Relations over a coefficient subring -/

/-- A system defined over a subring of a field has kernel spanned by vectors
over the subring (elementary elimination one equation at a time). -/
private lemma span_kernel {ι κ : Type*} [Fintype ι] (R : Subring D)
    (f : κ → (ι → D) →ₗ[D] D)
    (hf : ∀ j u, (∀ i, u i ∈ R) → f j u ∈ R)
    (s : Finset κ) (x : ι → D) (hx : ∀ j ∈ s, f j x = 0) :
    x ∈ Submodule.span D {u | (∀ i, u i ∈ R) ∧ ∀ j ∈ s, f j u = 0} := by
  classical
  let sols t := {u | (∀ i, u i ∈ R) ∧ ∀ j ∈ (t : Finset κ), f j u = 0}
  change x ∈ Submodule.span D (sols s)
  induction s using Finset.induction_on with
  | empty =>
    have e : ∑ i, x i • Pi.single i (1 : D) = x := by
      ext j
      simp [Pi.single_apply]
    rw [← e]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    refine Submodule.subset_span ⟨fun t => ?_, by simp⟩
    rw [Pi.single_apply]
    split
    · exact R.one_mem
    · exact R.zero_mem
  | @insert j s _ ih =>
    rw [Finset.forall_mem_insert] at hx
    have hs := ih hx.2
    by_cases hr : ∀ v ∈ sols s, f j v = 0
    · exact Submodule.span_mono (show sols s ⊆ sols (insert j s) from
        fun v hv => ⟨hv.1, (Finset.forall_mem_insert ..).mpr ⟨hr v hv, hv.2⟩⟩) hs
    push Not at hr
    obtain ⟨v, hv, hn⟩ := hr
    -- Project into the new kernel, scaled so as to preserve coordinateRing solutions.
    let π : (ι → D) →ₗ[D] (ι → D) :=
      f j v • LinearMap.id - (f j).smulRight v
    have hle : Submodule.span D (sols s) ≤
        (Submodule.span D (sols (insert j s))).comap π := by
      rw [Submodule.span_le]
      intro u hu
      change f j v • u - f j u • v ∈ Submodule.span D (sols (insert j s))
      refine Submodule.subset_span
        ⟨fun i => R.sub_mem (R.mul_mem (hf _ _ hv.1) (hu.1 i))
          (R.mul_mem (hf _ _ hu.1) (hv.1 i)), ?_⟩
      simp only [map_sub, map_smul, smul_eq_mul, Finset.forall_mem_insert]
      exact ⟨sub_eq_zero.mpr (mul_comm ..),
        fun k hk => by rw [hu.2 k hk, hv.2 k hk, mul_zero, mul_zero, sub_self]⟩
    have h : π x ∈ Submodule.span D (sols (insert j s)) := hle hs
    simpa [π, hx.1, Submodule.smul_mem_iff _ hn] using h

/-- Every D-linear relation among polynomials over a subring containing
the horizontal powers is spanned by relations over that subring. -/
lemma mem_span_relations [Fact p.Prime] [CharP D p] [CharP L p]
    (R : Subring D) (hx : ∀ i, g.parameter i ∈ R)
    {ι : Type*} [Fintype ι] (y : ι → L)
    (hy : ∀ i, y i ∈ g.polynomial R)
    (c : ι → D) (hc : ∑ i, c i • y i = 0) :
    c ∈ Submodule.span D {z | (∀ i, z i ∈ R) ∧ ∑ i, z i • y i = 0} := by
  simp only [g.mem_polynomial] at hy
  obtain ⟨N, hN⟩ := (eventually_all.mpr hy).exists
  let J := {e : g.fundamental // g.HasVerticalBound N e.1}
  have : Finite J := g.finite_hasVerticalBound N
  let := Fintype.ofFinite J
  let v (e : J) := monomial r e.1.1
  have hv : LinearIndependent D v :=
    g.linearIndependent.comp _ Subtype.val_injective
  rw [g.window_eq_span R (fun i => ⟨⟨_, hx i⟩, rfl⟩)] at hN
  choose a ha using fun i =>
    (Submodule.mem_span_range_iff_exists_fun R (v := v)).mp (hN i)
  let f (e : J) : (ι → D) →ₗ[D] D :=
    ∑ i, (a i e : D) • LinearMap.proj i
  have hf (e : J) (u) (hu : ∀ i, u i ∈ R) : f e u ∈ R := by
    simp only [f, LinearMap.sum_apply]
    exact sum_mem fun i _ => R.mul_mem (a i e).2 (hu i)
  have kernel (z) : (∀ e ∈ Finset.univ, f e z = 0) ↔ ∑ i, z i • y i = 0 := by
    have h : ∑ i, z i • y i = ∑ e, f e z • v e := by
      simp_rw [← ha, Finset.smul_sum]
      rw [Finset.sum_comm]
      simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul, Finset.sum_smul]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, mul_smul]
        rfl
    rw [h]
    refine ⟨fun hz => Finset.sum_eq_zero fun e he => by rw [hz e he, zero_smul], ?_⟩
    exact fun hz e _ => Fintype.linearIndependent_iff.mp hv _ hz e
  simpa only [kernel] using span_kernel R f hf Finset.univ c ((kernel c).mpr hc)

end

/-!
## Orthonormal frames

Over a spherically complete field we can orthogonalize a finite independent
family by successive shears. Rescaling both families by units of the
coefficient ring gives an orthonormal family and preserves the original
span over that ring. Reversing the order makes the basis change upper
unitriangular.
-/

open OAI.Analysis.Nonarchimedean NormedSpace OAI.LinearAlgebra

variable [NormedField D] [NormedField L] [NormedAlgebra D L]

private lemma orthonormal_frame
    [IsUltrametricDist D] [IsUltrametricDist L] [SphericallyComplete D]
    (R : Subring D)
    (scale : ∀ t : ℝ, 0 < t → ∃ c ∈ R, c⁻¹ ∈ R ∧ ‖c‖ = t)
    {m : ℕ} {v : Fin m → L} (hv : LinearIndependent D v) :
    ∃ (y Y : Fin m → L) (g : Unitriangular m D),
      Y = (Unitriangular.map (algebraMap D L) g).actVec y ∧
      OrthonormalFamily D Y ∧
      Submodule.span R (Set.range v) = Submodule.span R (Set.range y) ∧
      Submodule.span D (Set.range v) = Submodule.span D (Set.range Y) := by
  obtain ⟨w, hw, hsh, -⟩ := exists_shear_nearOrthogonal
    (Nat.zero_le m) v (.isEmpty le_rfl)
    (le_refl 1) (.inr (inferInstance : SphericallyComplete D))
  have hp (i) : 0 < ‖w i‖ := by
    rw [norm_pos_iff]
    intro he
    apply hv.notMem_span i
    have := hsh (Submodule.span D (v '' {i}ᶜ)) i
      (fun j hj => Submodule.subset_span ⟨j, hj.ne, rfl⟩)
    simpa [he] using this
  choose c hc hi hn using fun i => scale _ (inv_pos.mpr (hp i))
  have hc0 (i) : c i ≠ 0 := by rw [← norm_pos_iff, hn]; exact inv_pos.mpr (hp i)
  let y (i : Fin m) := c i.rev • v i.rev
  let Y (i : Fin m) := c i.rev • w i.rev
  have recover (i) : v i = (c i)⁻¹ • y i.rev := by
    simp [y, inv_smul_smul₀ (hc0 _)]
  -- The shear becomes upper-triangular on reversing the tuple.
  let row (i : Fin m) (j : Fin m) := if i < j then y j else 0
  have mem (i) : Y i - y i ∈ Submodule.span D (Set.range (row i)) := by
    change c i.rev • w i.rev - c i.rev • v i.rev ∈ _
    rw [← smul_sub]
    apply Submodule.smul_mem
    apply hsh
    intro j hj
    rw [recover j]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨j.rev, ite_eq_left (Fin.rev_lt_rev.mp (by simpa using hj))⟩)
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun D).mp (mem i)
  let g : Unitriangular m D :=
    { toMatrix := Matrix.of fun i j =>
        (if i < j then a i j else 0) + (if i = j then 1 else 0)
      diag_one := by simp
      below_diag_zero := fun h => by simp [h.not_gt, h.ne'] }
  refine ⟨y, Y, g, ?_, ?_, ?_, ?_⟩
  · ext i
    rw [Unitriangular.actVec_apply]
    simp only [g, Unitriangular.map_apply, Matrix.of_apply, ← Algebra.smul_def, add_smul,
      Finset.sum_add_distrib]
    have h := ha i
    simp only [row, smul_ite, smul_zero] at h
    simp [ite_smul, h]
  · refine ⟨(hw.smul c).comp _ Fin.rev_involutive.injective, fun i => ?_⟩
    dsimp [Y]
    rw [norm_smul, hn]
    exact inv_mul_cancel₀ (hp _).ne'
  · apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨i, rfl⟩
      rw [recover]
      exact Submodule.smul_mem _ (⟨_, hi i⟩ : R)
        (Submodule.subset_span (Set.mem_range_self _))
    · rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ (⟨_, hc i.rev⟩ : R)
        (Submodule.subset_span (Set.mem_range_self _))
  · rw [← hsh.span_eq]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨i, rfl⟩
      simpa [Y, inv_smul_smul₀ (hc0 _)] using
        (Submodule.span D (Set.range Y)).smul_mem (c i)⁻¹
          (Submodule.subset_span (Set.mem_range_self i.rev))
    · rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

/-- A unitriangular matrix over `D` carries generators of the window over `R`
to an orthonormal basis of the window over `D`. -/
theorem exists_orthonormal_frame
    [Fact p.Prime] [CharP D p] [CharP L p]
    [IsUltrametricDist D] [IsUltrametricDist L] [SphericallyComplete D]
    {r : Fin n → L} (t : MonomialGrid p D r)
    (R : Subring D) (hx : ∀ i, t.parameter i ∈ R)
    (scale : ∀ u : ℝ, 0 < u → ∃ c ∈ R, c⁻¹ ∈ R ∧ ‖c‖ = u)
    (N : ℕ) :
    ∃ (m : ℕ) (y Y : Fin m → L) (g : Unitriangular m D),
      Y = (Unitriangular.map (algebraMap D L) g).actVec y ∧
      OrthonormalFamily D Y ∧
      t.window R N = Submodule.span R (Set.range y) ∧
      t.window D N = Submodule.span D (Set.range Y) := by
  have := t.finite_hasVerticalBound N
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin
    {e : t.fundamental // t.HasVerticalBound N e.1}
  let v := fun e : {e : t.fundamental // t.HasVerticalBound N e.1} => monomial r e.1.1
  have hi : LinearIndependent D v :=
    t.linearIndependent.comp _ Subtype.val_injective
  rw [t.window_eq_span R (fun i => ⟨⟨_, hx i⟩, rfl⟩),
    t.window_eq_span D (fun _ => ⟨_, rfl⟩),
    ← e.symm.surjective.range_comp v]
  exact ⟨m, orthonormal_frame R scale (hi.comp _ e.symm.injective)⟩

end MonomialGrid

end OAI.AlgebraicGeometry.Resolution.Arcs
