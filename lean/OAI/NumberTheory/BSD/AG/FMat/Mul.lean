module

public import OAI.NumberTheory.BSD.AG.FMat.Basic
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Multiplication of finite-support matrices

The main entrywise lemmas for multiplication are:

* `hA.mul_apply`, if `hA : A.Cols t`, reduces `(A * B) i j` to a sum on `t`;
  likewise `hB.mul_apply` using `hB : B.Rows t`.
* `hA.slice_mul` reduces a slice of a product to a product of slices (same
  assumptions); likewise `hB.slice_mul`.

Also `FMat.mul_assoc` (etc.) for rectangular matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.FMat

open scoped Classical

variable {m n p q R S : Type*} {s : Finset m} {t : Finset n} {u : Finset p}

section mul
variable [Semiring R]

-- Same default instance convention as `Matrix`.
@[default_instance 100]
instance : HMul (FMat m n R) (FMat n p R) (FMat m p R) where
  hMul A B :=
    ⟨Matrix.of fun i j => ∑ᶠ k, A i k * B k j, by
      obtain ⟨s, h⟩ := A.exists_rows
      obtain ⟨u, g⟩ := B.exists_cols
      exact ⟨s, u, fun _ _ hi => by simp [h hi], fun _ _ hj => by simp [g hj]⟩⟩

instance : Mul (FMat m m R) := ⟨(· * ·)⟩

variable {A : FMat m n R} {B : FMat n p R}

theorem mul_apply (i j) : (A * B) i j = ∑ᶠ k, A i k * B k j := rfl

theorem Cols.mul_apply (hA : A.Cols t) (i j) :
    (A * B) i j = ∑ k ∈ t, A i k * B k j := by
  rw [FMat.mul_apply]
  refine finsum_eq_sum_of_support_subset _ fun k (hk : _ ≠ 0) => ?_
  by_contra he
  exact hk (by dsimp only; rw [hA he, zero_mul])

theorem Rows.mul_apply (hB : B.Rows t) (i j) :
    (A * B) i j = ∑ k ∈ t, A i k * B k j := by
  rw [FMat.mul_apply]
  refine finsum_eq_sum_of_support_subset _ fun k (hk : _ ≠ 0) => ?_
  by_contra he
  exact hk (by dsimp only; rw [hB he, mul_zero])

theorem Cols.slice_mul (hA : A.Cols t) :
    (A * B).slice s u = A.slice s t * B.slice t u := by
  ext
  simp only [slice_apply, Matrix.mul_apply]
  rw [hA.mul_apply, ← Finset.sum_attach]
  rfl

theorem Rows.slice_mul (hB : B.Rows t) :
    (A * B).slice s u = A.slice s t * B.slice t u := by
  ext
  simp only [slice_apply, Matrix.mul_apply]
  rw [hB.mul_apply, ← Finset.sum_attach]
  rfl

theorem Rows.mul (hA : A.Rows s) : (A * B).Rows s :=
  fun _ _ hi => by simp [FMat.mul_apply, hA hi]

theorem Cols.mul (hB : B.Cols u) : (A * B).Cols u :=
  fun _ _ hj => by simp [FMat.mul_apply, hB hj]

theorem On.mul {t' : Finset n} (hA : A.On s t) (hB : B.On t' u) :
    (A * B).On s u := ⟨hA.1.mul, hB.2.mul⟩

theorem In.mul {A B : FMat m m R} (hA : A.In s) (hB : B.In s) :
    (A * B).In s := On.mul hA hB

variable (A) (B)

@[simp] protected theorem zero_mul : (0 : FMat m n R) * B = 0 := by ext; simp [mul_apply]
@[simp] protected theorem mul_zero : A * (0 : FMat n p R) = 0 := by ext; simp [mul_apply]

protected theorem add_mul (A A' : FMat m n R) (B : FMat n p R) :
    (A + A') * B = A * B + A' * B := by
  obtain ⟨_, h⟩ := B.exists_rows
  ext; simp only [h.mul_apply, add_apply, add_mul, Finset.sum_add_distrib]

protected theorem mul_add (B' : FMat n p R) : A * (B + B') = A * B + A * B' := by
  obtain ⟨_, h⟩ := A.exists_cols
  ext; simp only [h.mul_apply, add_apply, mul_add, Finset.sum_add_distrib]

protected theorem mul_assoc (C : FMat p q R) : A * B * C = A * (B * C) := by
  obtain ⟨_, h⟩ := A.exists_cols
  obtain ⟨_, k⟩ := C.exists_rows
  ext
  rw [k.mul_apply, h.mul_apply] -- second `rw` matches rhs
  simp only [h.mul_apply, k.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

instance : NonUnitalSemiring (FMat m m R) where
  zero_mul := FMat.zero_mul
  mul_zero := FMat.mul_zero
  right_distrib := FMat.add_mul
  left_distrib := FMat.mul_add
  mul_assoc := FMat.mul_assoc

@[simp] theorem adj_mul [StarRing R] : (A * B).adj = B.adj * A.adj := by
  obtain ⟨_, h⟩ := A.exists_cols
  ext; simp [h.mul_apply, h.adj.mul_apply]

instance [StarRing R] : StarRing (FMat m m R) where
  star_mul A B := adj_mul A B
  star_add A B := adj_add A B

variable [Semiring S] [Module S R]

@[simp] protected theorem smul_mul [IsScalarTower S R R] (c : S)
    (A : FMat m n R) (B : FMat n p R) : (c • A) * B = c • (A * B) := by
  obtain ⟨_, h⟩ := B.exists_rows
  ext; simp only [smul_apply, h.mul_apply, smul_mul_assoc, Finset.smul_sum]

@[simp] protected theorem mul_smul [SMulCommClass S R R] (A : FMat m n R)
    (c : S) (B : FMat n p R) : A * (c • B) = c • (A * B) := by
  obtain ⟨_, h⟩ := A.exists_cols
  ext; simp only [smul_apply, h.mul_apply, mul_smul_comm, Finset.smul_sum]

instance [IsScalarTower S R R] : IsScalarTower S (FMat m m R) (FMat m m R) :=
  ⟨FMat.smul_mul⟩

instance [SMulCommClass S R R] : SMulCommClass S (FMat m m R) (FMat m m R) :=
  ⟨fun c A B => (FMat.mul_smul A c B).symm⟩

end mul

instance [Ring R] : NonUnitalRing (FMat m m R) where

section linear
variable [Semiring R] {ι : Type*}

theorem mul_sum (A : FMat m n R) (v : Finset ι) (B : ι → FMat n p R) :
    A * (∑ i ∈ v, B i) = ∑ i ∈ v, A * B i := by
  induction v using Finset.induction_on <;> simp_all [FMat.mul_add]

theorem sum_mul (v : Finset ι) (A : ι → FMat m n R) (B : FMat n p R) :
    (∑ i ∈ v, A i) * B = ∑ i ∈ v, A i * B := by
  induction v using Finset.induction_on <;> simp_all [FMat.add_mul]

end linear

section negative
variable [Ring R]

@[simp] protected theorem neg_mul (A : FMat m n R) (B : FMat n p R) :
    (-A) * B = -(A * B) := by
  rw [eq_neg_iff_add_eq_zero, ← FMat.add_mul, neg_add_cancel, FMat.zero_mul]

@[simp] protected theorem mul_neg (A : FMat m n R) (B : FMat n p R) :
    A * (-B) = -(A * B) := by
  rw [eq_neg_iff_add_eq_zero, ← FMat.mul_add, neg_add_cancel, FMat.mul_zero]

protected theorem sub_mul (A A' : FMat m n R) (B : FMat n p R) :
    (A - A') * B = A * B - A' * B := by simp [sub_eq_add_neg, FMat.add_mul]

protected theorem mul_sub (A : FMat m n R) (B B' : FMat n p R) :
    A * (B - B') = A * B - A * B' := by simp [sub_eq_add_neg, FMat.mul_add]

end negative

section single
variable [Semiring R]

/-- Single entry. -/
def single (i : m) (j : n) (r : R) : FMat m n R :=
  ⟨.of (fun a b => if a = i ∧ b = j then r else 0), {i}, {j},
    fun _ _ hi => by simp [mt Finset.mem_singleton.mpr hi],
    fun _ _ hj => by simp [mt Finset.mem_singleton.mpr hj]⟩

theorem single_apply [DecidableEq m] [DecidableEq n] (i : m) (j : n) (r : R) (a b) :
    single i j r a b = if a = i ∧ b = j then r else 0 := by
  simp [single]

@[simp] theorem single_self (i : m) (j : n) (r : R) : single i j r i j = r := by
  simp [single_apply]

theorem Rows.single {i : m} {j : n} {r : R} (hi : i ∈ s) :
    (single i j r).Rows s :=
  fun _ _ h => by simp [single_apply, ne_of_mem_of_not_mem hi h |>.symm]

theorem Cols.single {i : m} {j : n} {r : R} (hj : j ∈ t) :
    (single i j r).Cols t :=
  fun _ _ h => by simp [single_apply, ne_of_mem_of_not_mem hj h |>.symm]

theorem On.single {i : m} {j : n} {r : R} (hi : i ∈ s) (hj : j ∈ t) :
    (single i j r).On s t :=
  ⟨.single hi, .single hj⟩

theorem In.single {i j : m} {r : R} (hi : i ∈ s) (hj : j ∈ s) :
    (single i j r).In s := On.single hi hj

theorem single_mul_apply [DecidableEq m] (i : m) (j : n) (r : R)
    (A : FMat n p R) (a b) :
    (single i j r * A) a b = if a = i then r * A j b else 0 := by
  rw [(Cols.single (Finset.mem_singleton_self j)).mul_apply]
  simp [single_apply, ite_mul]

theorem mul_single_apply [DecidableEq p] (A : FMat m n R)
    (j : n) (k : p) (r : R) (a b) :
    (A * single j k r) a b = if b = k then A a j * r else 0 := by
  rw [(Rows.single (Finset.mem_singleton_self j)).mul_apply]
  simp [single_apply, mul_ite]

@[simp] theorem adj_single [StarRing R] (i : m) (j : n) (r : R) :
    (single i j r).adj = single j i (star r) := by
  ext
  simp [single_apply, and_comm, apply_ite star]

theorem On.sum_single {A : FMat m n R} (h : A.On s t) :
    ∑ i ∈ s, ∑ j ∈ t, FMat.single i j (A i j) = A := by
  apply (On.sum fun i hi => On.sum fun j hj => On.single hi hj).ext h
  intro i hi j hj
  simp [single_apply, ite_and, hi, hj]

end single

section diagonal
variable [Semiring R]

/-- Diagonal matrix on a given scope. -/
def diag (s : Finset m) (f : m → R) : FMat m m R :=
  ∑ i ∈ s, single i i (f i)

/-- Identity on a given scope. -/
def proj (s : Finset m) : FMat m m R := diag s (fun _ => 1)

theorem diag_apply [DecidableEq m] (s : Finset m) (f : m → R) (i j) :
    diag s f i j = if i ∈ s ∧ i = j then f i else 0 := by
  simp [diag, single_apply, ite_and, eq_comm (a := j)]

theorem proj_apply [DecidableEq m] (s : Finset m) (i j) :
    proj (R := R) s i j = if i ∈ s ∧ i = j then 1 else 0 :=
  diag_apply ..

@[simp] theorem In.diag {f : m → R} : (diag s f).In s := .sum fun _ hi => .single hi hi
@[simp] theorem In.proj : (proj (R := R) s).In s := .diag

theorem diag_mul_apply [DecidableEq m] (s : Finset m) (f : m → R) (A : FMat m n R) (i j) :
    (diag s f * A) i j = if i ∈ s then f i * A i j else 0 := by
  simp [diag, FMat.sum_mul, single_mul_apply]

theorem mul_diag_apply [DecidableEq n] (A : FMat m n R) (t : Finset n) (f : n → R) (i j) :
    (A * diag t f) i j = if j ∈ t then A i j * f j else 0 := by
  simp [diag, FMat.mul_sum, mul_single_apply]

theorem proj_mul_apply [DecidableEq m] (s : Finset m) (A : FMat m n R) (i j) :
    (proj (R := R) s * A) i j = if i ∈ s then A i j else 0 := by
  simp [proj, diag_mul_apply]

theorem mul_proj_apply [DecidableEq n] (A : FMat m n R) (t : Finset n) (i j) :
    (A * proj (R := R) t) i j = if j ∈ t then A i j else 0 := by
  simp [proj, mul_diag_apply]

theorem Rows.proj_mul {A : FMat m n R} (h : A.Rows s) :
    proj (R := R) s * A = A := by
  ext i j; rw [proj_mul_apply]
  split
  · rfl
  · exact (h ‹_›).symm

theorem Cols.mul_proj {A : FMat m n R} (h : A.Cols t) :
    A * proj (R := R) t = A := by
  ext i j; rw [mul_proj_apply]
  split
  · rfl
  · exact (h ‹_›).symm

@[simp] theorem proj_mul_self (s : Finset m) :
    proj (R := R) s * proj (R := R) s = proj s :=
  In.proj.1.proj_mul

@[simp] theorem slice_diag [DecidableEq m] (s : Finset m) (f : m → R) :
    (diag s f).slice s s = Matrix.diagonal (fun i : s => f i) := by
  ext
  simp [diag_apply, Matrix.diagonal_apply]

@[simp] theorem slice_proj [DecidableEq m] (s : Finset m) :
    (proj (R := R) s).slice s s = 1 := by
  ext; simp [proj_apply, Matrix.one_apply]

@[simp] theorem adj_diag [StarRing R] (s : Finset m) (f : m → R) :
    (diag s f).adj = diag s (fun i => star (f i)) := by
  ext i j
  by_cases h : i = j
  · subst i; simp [diag_apply, apply_ite star]
  · simp [diag_apply, h, Ne.symm h]

@[simp] theorem adj_proj [StarRing R] (s : Finset m) : (proj (R := R) s).adj = proj s := by
  simp [proj]

@[simp] theorem star_proj [StarRing R] (s : Finset m) : star (proj (R := R) s) = proj s :=
  adj_proj s

/-- Restrict rows and columns to scopes; unlike `slice`, remains an `FMat` on the
same axes. -/
def restrict (A : FMat m n R) (s : Finset m) (t : Finset n) : FMat m n R :=
  proj (R := R) s * A * proj (R := R) t

@[simp] theorem On.restrict {A : FMat m n R} : (A.restrict s t).On s t :=
  ⟨In.proj.1.mul.mul, In.proj.2.mul⟩

@[simp] theorem In.restrict {A : FMat m m R} : (A.restrict s s).In s := On.restrict

theorem restrict_apply [DecidableEq m] [DecidableEq n]
    (A : FMat m n R) (s : Finset m) (t : Finset n) (i j) :
    A.restrict s t i j = if i ∈ s ∧ j ∈ t then A i j else 0 := by
  rw [restrict, mul_proj_apply, proj_mul_apply, ← ite_and]
  simp only [and_comm]

theorem On.restrict_eq {A : FMat m n R} (h : A.On s t) : A.restrict s t = A := by
  rw [FMat.restrict, h.1.proj_mul, h.2.mul_proj]

@[simp] theorem slice_restrict (A : FMat m n R) :
    (A.restrict s t).slice s t = A.slice s t := by ext; simp [restrict_apply]

@[simp] theorem adj_restrict [StarRing R] (A : FMat m n R) :
    (A.restrict s t).adj = A.adj.restrict t s := by
  simp [restrict, FMat.mul_assoc]

end diagonal

section graph
variable [Semiring R]

/-- Rows in `s` contain a single unit entry in the column picked by `f`; other rows zero. -/
def graph (s : Finset m) (f : m → n) : FMat m n R :=
  ∑ i ∈ s, single i (f i) 1

theorem graph_apply [DecidableEq m] [DecidableEq n]
    (s : Finset m) (f : m → n) (i j) :
    graph (R := R) s f i j = if i ∈ s ∧ f i = j then 1 else 0 := by
  simp [graph, single_apply, ite_and, eq_comm (a := j)]

@[simp] theorem Rows.graph {f : m → n} : (graph (R := R) s f).Rows s :=
  .sum fun _ hi => .single hi

theorem Cols.graph {f : m → n} (h : ∀ i ∈ s, f i ∈ t) :
    (graph (R := R) s f).Cols t :=
  .sum fun i hi => .single (h i hi)

theorem On.graph {f : m → n} (h : ∀ i ∈ s, f i ∈ t) :
    (graph (R := R) s f).On s t :=
  ⟨.graph, .graph h⟩

theorem graph_mul_apply [DecidableEq m] (s : Finset m) (f : m → n) (A : FMat n p R) (i j) :
    (graph (R := R) s f * A) i j = if i ∈ s then A (f i) j else 0 := by
  simp [graph, FMat.sum_mul, single_mul_apply]

theorem graph_mul_graph {f : m → n} (h : ∀ i ∈ s, f i ∈ t) (g : n → p) :
    graph (R := R) s f * graph (R := R) t g = graph s (g ∘ f) := by
  ext i j
  by_cases hi : i ∈ s
  · simp [graph_mul_apply, hi, graph_apply, h i hi]
  · simp [graph_mul_apply, hi, graph_apply]

@[simp] theorem graph_id (s : Finset m) : graph (R := R) s id = proj s := rfl

theorem mul_adj_graph_apply [StarRing R] [DecidableEq p] (A : FMat m n R)
    (u : Finset p) (g : p → n) (i j) :
    (A * (graph (R := R) u g).adj) i j = if j ∈ u then A i (g j) else 0 := by
  conv_lhs => rw [← adj_adj (_ * _), adj_mul, adj_adj, adj_apply, graph_mul_apply]
  split <;> simp

theorem graph_mul_adj_self [StarRing R] {f : m → n}
    (h : Set.InjOn f s) :
    graph (R := R) s f * (graph (R := R) s f).adj = proj s := by
  ext i j
  rw [mul_adj_graph_apply, graph_apply, proj_apply]
  split_ifs <;> grind [Set.InjOn]

end graph

end OAI.NumberTheory.BSD.FMat
