module

public import OAI.NumberTheory.BSD.AG.FMat.Basic

/-!
# Minimal scopes

Existential scope lemmas (`A.exists_on`, `exists_in₂ A B`, etc.) often
suffice. When canonical scopes are wanted use `rscope`, `cscope`, `scope`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.FMat

open scoped Classical

variable {m n R : Type*} [Zero R] {s : Finset m} {t : Finset n}

theorem rfinite (A : FMat m n R) : Set.Finite {i | ∃ j, A i j ≠ 0} := by
  obtain ⟨s, h⟩ := A.exists_rows
  refine s.finite_toSet.subset ?_
  rintro i ⟨j, hn⟩
  exact Classical.byContradiction fun e => hn (h e)

/-- Minimal row scope. -/
def rscope (A : FMat m n R) : Finset m := (rfinite A).toFinset

/-- Minimal column scope. -/
def cscope (A : FMat m n R) : Finset n := A.transpose.rscope

/-- Minimal common row/column scope. -/
def scope (A : FMat m m R) : Finset m := A.rscope ∪ A.cscope

theorem mem_rscope {A : FMat m n R} {i} : i ∈ A.rscope ↔ ∃ j, A i j ≠ 0 :=
  Set.Finite.mem_toFinset _

theorem mem_cscope {A : FMat m n R} {j} : j ∈ A.cscope ↔ ∃ i, A i j ≠ 0 :=
  mem_rscope (A := A.transpose)

theorem mem_scope {A : FMat m m R} {i} : i ∈ A.scope ↔ i ∈ A.rscope ∨ i ∈ A.cscope :=
  Finset.mem_union

theorem Rows.rscope_subset {A : FMat m n R} (h : A.Rows s) : A.rscope ⊆ s := by
  intro i hi
  obtain ⟨_, hn⟩ := mem_rscope.mp hi
  exact Classical.byContradiction fun e => hn (h e)

theorem Cols.cscope_subset {A : FMat m n R} (h : A.Cols t) : A.cscope ⊆ t := by
  intro j hj
  obtain ⟨_, hn⟩ := mem_cscope.mp hj
  exact Classical.byContradiction fun e => hn (h e)

theorem In.scope_subset {A : FMat m m R} (h : A.In s) : A.scope ⊆ s :=
  Finset.union_subset h.1.rscope_subset h.2.cscope_subset

@[simp] theorem rows_rscope (A : FMat m n R) : A.Rows A.rscope :=
  fun _ _ hi => Classical.byContradiction fun hn => hi (mem_rscope.mpr ⟨_, hn⟩)

@[simp] theorem cols_cscope (A : FMat m n R) : A.Cols A.cscope :=
  fun _ _ hj => Classical.byContradiction fun hn => hj (mem_cscope.mpr ⟨_, hn⟩)

@[simp] theorem on_scopes (A : FMat m n R) : A.On A.rscope A.cscope :=
  ⟨A.rows_rscope, A.cols_cscope⟩

@[simp] theorem in_scope (A : FMat m m R) : A.In A.scope :=
  A.on_scopes.mono Finset.subset_union_left Finset.subset_union_right

theorem rscope_subset_iff {A : FMat m n R} : A.rscope ⊆ s ↔ A.Rows s :=
  ⟨A.rows_rscope.mono, Rows.rscope_subset⟩

theorem cscope_subset_iff {A : FMat m n R} : A.cscope ⊆ t ↔ A.Cols t :=
  ⟨A.cols_cscope.mono, Cols.cscope_subset⟩

theorem scope_subset_iff {A : FMat m m R} : A.scope ⊆ s ↔ A.In s :=
  ⟨A.in_scope.mono, In.scope_subset⟩

/-- A common scope for a finite family. -/
theorem exists_in_family {ι : Type*} [Finite ι] (f : ι → FMat m m R) :
    ∃ s, ∀ i, (f i).In s := by
  let := Fintype.ofFinite ι
  refine ⟨Finset.univ.biUnion (fun i => (f i).scope), fun i => scope_subset_iff.mp ?_⟩
  exact fun _ hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩

end OAI.NumberTheory.BSD.FMat
