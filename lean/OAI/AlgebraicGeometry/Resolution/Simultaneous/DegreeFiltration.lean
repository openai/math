module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# Degree filtrations on affine domains

A finite-dimensional generating space containing one gives an increasing
degree filtration independent of any choice of basis. For each positive
`q`, finitely many digit monomials multiplied by `q`-th powers span the
filtration. This gives a uniform degree bound for finite families of
additive maps satisfying `f (x^q * y) = x * f y`.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A finite-dimensional space containing 1 and generating `A`. -/
structure Generators (A : Subalgebra k K) where
  space : Submodule k K
  finite : Module.Finite k space
  one_mem : (1 : K) ∈ space
  le : space ≤ A.toSubmodule
  spans : Algebra.adjoin k (space : Set K) = A

namespace Generators

attribute [instance] finite

variable {A : Subalgebra k K} (G : Generators A)
variable {d e : ℕ} {x y : K}

/-- Elements of degree at most `d`. -/
def level (d : ℕ) : Submodule k K := G.space ^ d

lemma level_zero : G.level 0 = 1 := pow_zero _

lemma level_one : G.level 1 = G.space := pow_one _

lemma level_add (d e : ℕ) : G.level (d + e) = G.level d * G.level e := pow_add _ _ _

lemma level_mul (d e : ℕ) : G.level (d * e) = G.level d ^ e := pow_mul _ _ _

lemma level_mono : Monotone G.level := pow_right_mono₀ (Submodule.one_le.mpr G.one_mem)

instance level_finite (d : ℕ) : Module.Finite k (G.level d) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp G.finite).pow d)

lemma mem_level_mono (h : d ≤ e) (hx : x ∈ G.level d) : x ∈ G.level e :=
  G.level_mono h hx

lemma mem_level_zero : x ∈ G.level 0 ↔ ∃ c : k, algebraMap k K c = x := by
  rw [level_zero]
  exact Submodule.mem_one

lemma mem_level_one : x ∈ G.level 1 ↔ x ∈ G.space := by rw [level_one]

lemma algebraMap_mem_level (c : k) (d : ℕ) : algebraMap k K c ∈ G.level d :=
  G.level_mono (Nat.zero_le d) (G.mem_level_zero.mpr ⟨_, rfl⟩)

lemma one_mem_level (d : ℕ) : (1 : K) ∈ G.level d := by
  simpa only [map_one] using G.algebraMap_mem_level 1 d

lemma mul_mem_level (hx : x ∈ G.level d) (hy : y ∈ G.level e) :
    x * y ∈ G.level (d + e) := by
  rw [level_add]
  exact Submodule.mul_mem_mul hx hy

lemma pow_mem_level (hx : x ∈ G.level d) (n : ℕ) : x ^ n ∈ G.level (d * n) := by
  rw [level_mul]
  exact Submodule.pow_mem_pow _ hx n

lemma prod_mem_level {ι : Type*} {s : Finset ι} {f : ι → K} {n : ι → ℕ}
    (hf : ∀ i ∈ s, f i ∈ G.level (n i)) :
    ∏ i ∈ s, f i ∈ G.level (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact G.one_mem_level 0
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact G.mul_mem_level (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

/-- Induction in a bounded degree level, tracking degree in the motive. -/
@[elab_as_elim]
lemma level_induction_on (hx : x ∈ G.level d)
    {motive : (d : ℕ) → (x : K) → x ∈ G.level d → Prop}
    (algebraMap : ∀ c : k, motive 0 (algebraMap k K c) (G.algebraMap_mem_level c 0))
    (add : ∀ d x y hx hy, motive d x hx → motive d y hy → motive d (x + y) (add_mem hx hy))
    (mul : ∀ d x y hx (hy : y ∈ G.space), motive d x hx →
      motive (d + 1) (x * y) (G.mul_mem_level hx (G.mem_level_one.mpr hy))) :
    motive d x hx :=
  G.space.pow_induction_on_right' (C := motive) algebraMap
    (fun x y n => add n x y)
    (fun d x hx ih y hy => mul d x y hx hy ih)
    hx

lemma level_le (d : ℕ) : G.level d ≤ A.toSubmodule := by
  intro x hx
  change x ∈ A
  induction d, x, hx using G.level_induction_on with
  | algebraMap => exact A.algebraMap_mem _
  | add _ _ _ _ _ hx hy => exact add_mem hx hy
  | mul _ _ _ _ hy hx => exact mul_mem hx (G.le hy)

lemma exists_level (hx : x ∈ A) : ∃ d, x ∈ G.level d := by
  have hx' : x ∈ Algebra.adjoin k (G.space : Set K) := by rw [G.spans]; exact hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem _ hx => exact ⟨1, G.mem_level_one.mpr hx⟩
  | algebraMap c => exact ⟨0, G.algebraMap_mem_level c 0⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨d, hd⟩ := hx
    obtain ⟨e, he⟩ := hy
    exact ⟨max d e, add_mem (G.level_mono (le_max_left d e) hd)
      (G.level_mono (le_max_right d e) he)⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨d, hd⟩ := hx
    obtain ⟨e, he⟩ := hy
    exact ⟨d + e, G.mul_mem_level hd he⟩

lemma exists_level_subset {s : Set K} (hs : s.Finite) (h : s ⊆ A) :
    ∃ d, s ⊆ G.level d := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨ha, h⟩ := Set.insert_subset_iff.mp h
    obtain ⟨d, hd⟩ := ih h
    obtain ⟨e, he⟩ := G.exists_level ha
    refine ⟨max d e, Set.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
    · exact G.level_mono (le_max_right d e) he
    · exact fun _ hx => G.level_mono (le_max_left d e) (hd hx)

lemma exists_level_le {M : Submodule k K} [hM : Module.Finite k M]
    (h : M ≤ A.toSubmodule) : ∃ d, M ≤ G.level d := by
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp hM)
  rw [← hspan] at h ⊢
  obtain ⟨d, hd⟩ := G.exists_level_subset hs (Submodule.span_le.mp h)
  exact ⟨d, Submodule.span_le.mpr hd⟩

lemma level_le_of_space_le {B : Subalgebra k K} (H : Generators B)
    (h : G.space ≤ H.level d) (n : ℕ) :
    G.level n ≤ H.level (d * n) := by
  rw [H.level_mul]
  exact pow_le_pow_left' h n

/-- Any two choices of degree are linearly comparable. -/
lemma level_le_mul {B : Subalgebra k K} (H : Generators B) (h : A ≤ B) :
    ∃ c : ℕ, ∀ n : ℕ, G.level n ≤ H.level (c * n) := by
  obtain ⟨c, hc⟩ := H.exists_level_le (M := G.space) (fun _ hx => h (G.le hx))
  exact ⟨_, G.level_le_of_space_le H hc⟩

variable (A) [Algebra.FiniteType k A]

lemma exists_with_space {s : Set K} (hs : s.Finite) (h : s ⊆ A) :
    ∃ G : Generators A, s ⊆ G.space := by
  obtain ⟨t, ht, ht'⟩ := Subalgebra.fg_def.mp (A.fg_iff_finiteType.mpr inferInstance)
  let M := Submodule.span k (insert 1 (s ∪ t))
  have one : (1 : K) ∈ M := Submodule.subset_span (Set.mem_insert _ _)
  have fin : Module.Finite k M :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span ((hs.union ht).insert _))
  have le : M ≤ A.toSubmodule :=
    Submodule.span_le.mpr (Set.insert_subset_iff.mpr
      ⟨A.one_mem, Set.union_subset h (Algebra.adjoin_le_iff.mp ht'.le)⟩)
  have tsub : t ⊆ M := fun _ hx =>
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_union_right _ hx))
  have spans := le_antisymm (Algebra.adjoin_le (show (M : Set K) ⊆ A from le))
    (ht'.ge.trans (Algebra.adjoin_mono tsub))
  exact ⟨⟨M, fin, one, le, spans⟩, fun _ hx => Submodule.subset_span
    (Set.mem_insert_of_mem _ (Set.mem_union_left _ hx))⟩

instance : Nonempty (Generators A) :=
  (exists_with_space A Set.finite_empty (Set.empty_subset _)).nonempty

end Generators

/-! ## Degree bounds from digit expansions -/

variable {A : Subalgebra k K}

namespace Generators

open scoped Pointwise

private lemma exists_exponent {s : Set K} [Fintype s] {n : ℕ} {x : K}
    (hx : x ∈ s ^ n) :
    ∃ e : s → ℕ, ∑ i, e i = n ∧ ∏ i : s, (i : K) ^ e i = x := by
  classical
  induction n generalizing x with
  | zero =>
    have h : x = 1 := by simpa using hx
    exact ⟨fun _ => 0, by simp, by simp [h]⟩
  | succ n ih =>
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨x, hx', y, hy, rfl⟩ := hx
    obtain ⟨e, he, rfl⟩ := ih hx'
    refine ⟨fun i => e i + if i = ⟨y, hy⟩ then 1 else 0, ?_, ?_⟩
    · simp [Finset.sum_add_distrib, he]
    · simp only [pow_add, Finset.prod_mul_distrib]
      simp

variable (G : Generators A)

/-- Monomials of individual degrees `< q` suffice to write a degree-`n`
element using `q`th powers of elements of degree at most `n / q`. -/
lemma exists_finite_digit_monomials {q : ℕ} (hq : 0 < q) :
    ∃ t : Set K, t.Finite ∧ t ⊆ A ∧ ∀ n,
      G.level n ≤ Submodule.span k {a ^ q * b | (a) (_ : a ∈ G.level (n / q)) (b) (_ : b ∈ t)} := by
  obtain ⟨s, hs, hs'⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp G.finite)
  have hsle : s ⊆ G.space := Submodule.span_le.mp hs'.le
  let := hs.fintype
  let f (e : s → Fin q) := ∏ i : s, (i : K) ^ (e i : ℕ)
  refine ⟨Set.range f, Set.finite_range _, ?_, fun n => ?_⟩
  · rintro _ ⟨e, rfl⟩
    exact prod_mem fun i _ => pow_mem (show (i : K) ∈ A from G.le (hsle i.2)) _
  · rw [level, ← hs', Submodule.span_pow]
    apply Submodule.span_mono
    intro x hx
    obtain ⟨e, he, rfl⟩ := exists_exponent hx
    let e' (i : s) : Fin q := ⟨e i % q, Nat.mod_lt _ hq⟩
    refine ⟨∏ i : s, (i : K) ^ (e i / q), ?_, f e', ⟨e', rfl⟩, ?_⟩
    · have h : ∑ i, (e i / q) ≤ n / q := by
        rw [Nat.le_div_iff_mul_le hq, Finset.sum_mul, ← he]
        exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
      apply G.level_mono h
      apply G.prod_mem_level
      intro i _
      simpa only [one_mul] using
        G.pow_mem_level (G.mem_level_one.mpr (hsle i.2)) (e i / q)
    · unfold f
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← pow_mul, ← pow_add]
      congr 1
      exact Nat.div_add_mod' (e i) q

lemma exists_degree_bound_of_frobenius {ι : Type*} [Finite ι] {q : ℕ} (hq : 0 < q)
    (hk : Function.Surjective fun x : k => x ^ q)
    (f : ι → K → K) (hadd : ∀ i x y, f i (x + y) = f i x + f i y)
    (hmul : ∀ i x y, f i (x ^ q * y) = x * f i y)
    (hmem : ∀ i x, x ∈ A → f i x ∈ A) :
    ∃ C : ℕ, ∀ ⦃n : ℕ⦄ ⦃x⦄, x ∈ G.level n → ∀ i, f i x ∈ G.level (n / q + C) := by
  obtain ⟨t, ht, sub, le⟩ := G.exists_finite_digit_monomials hq
  have h : (⋃ i, f i '' t) ⊆ A := by
    intro x hx
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    exact hmem _ _ (sub hy)
  obtain ⟨C, hC⟩ := G.exists_level_subset (Set.finite_iUnion (fun i => ht.image (f i))) h
  refine ⟨C, fun {n} {x} hx i => ?_⟩
  replace hx := le n hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [hmul]
    exact G.mul_mem_level ha (hC (Set.mem_iUnion.mpr ⟨i, b, hb, rfl⟩))
  | zero =>
    have : f i 0 = 0 := by simpa using hadd i 0 0
    rw [this]
    exact zero_mem _
  | add _ _ _ _ hx hy => rw [hadd]; exact add_mem hx hy
  | smul a x _ hx =>
    obtain ⟨b, rfl⟩ := hk a
    rw [Algebra.smul_def, map_pow, hmul, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx

end Generators

end OAI.AlgebraicGeometry.Resolution.Simultaneous
