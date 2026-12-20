module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.BudgetOps
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Budget operations on matrix families

Open `OAI.NumberTheory.BSD.RADCOM.Budget`. Used with e.g. `P := Low v h`, `P := Pays a`,
`P := Based g`. See also Mold files for specialization to `Mold.Mat`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Budget

open Filter
open scoped Kronecker Pointwise

variable {P Q R : Test} {m n l k : ℕ → Type*}
variable {s : ℕ → Set KB} {A A' : ∀ D, Matrix (m D) (n D) KB}

lemma entries_congr (e : ∀ᶠ D in divFilter, A D = A' D) : entries A =ᶠ[divFilter] entries A' := by
  filter_upwards [e] with D h
  simp only [entries,h]

lemma entries_values (A : ∀ D, Matrix (m D) (n D) KB) :
    entries A = values (fun D (ij : m D × n D) => A D ij.1 ij.2) := by
  ext
  simp [mem_entries, mem_values]

lemma entries_finite (A : ∀ D, Matrix (m D) (n D) KB) (D : ℕ)
    [Finite (m D)] [Finite (n D)] : (entries A D).Finite := by
  rw [entries_values]
  exact Set.finite_range _

lemma whole_entries :
    Whole (entries A) ↔ ∀ᶠ D in divFilter, ∀ i j, IsIntegral ℤ (A D i j) := by
  rw [whole_iff]
  simp

section
variable [Stable P]

lemma ent_of (hs : P s) (h : ∀ᶠ D in divFilter, ∀ i j, A D i j ∈ s D) :
    P (entries A) :=
  bsubset hs (by simpa)

lemma ent_congr (h : P (entries A)) (e : ∀ᶠ D in divFilter, A D = A' D) :
    P (entries A') :=
  bcongr h (entries_congr e)

lemma ent_zero : P (entries (m := m) (n := n) 0) :=
  ent_of bzero (by simp)

lemma ent_one [HasOne P] [∀ D, DecidableEq (m D)] :
    P (entries (m := m) (n := m) 1) := by
  apply ent_of (binsert bone)
  filter_upwards with D i j
  rcases eq_or_ne i j with rfl|h
  · simp
  · simp [h]

lemma ent_neg (h : P (entries A)) : P (entries (-A)) :=
  ent_of (bneg h) (Eventually.of_forall fun _ _ _ => Set.neg_mem_neg.mpr (entry_mem ..))

lemma ent_add (h : P (entries A)) (k : P (entries A')) : P (entries (A+A')) :=
  ent_of (badd h k) (Eventually.of_forall fun _ _ _ => Set.add_mem_add (entry_mem ..) (entry_mem ..))

lemma ent_sub (h : P (entries A)) (k : P (entries A')) : P (entries (A-A')) := by
  rw [sub_eq_add_neg]
  exact ent_add h (ent_neg k)

lemma ent_sum {ι : Type*} {S : Finset ι} {A : ι → ∀ D, Matrix (m D) (n D) KB}
    (h : ∀ i ∈ S, P (entries (A i))) :
    P (entries (∑ i ∈ S, A i)) :=
  Finset.sum_induction _ (fun B => P (entries B))
    (fun _ _ => ent_add) ent_zero h

lemma ent_transpose (h : P (entries A)) : P (entries (fun D => (A D).transpose)) :=
  ent_of h (Eventually.of_forall fun _ _ _ => entry_mem ..)

lemma ent_submatrix (h : P (entries A)) (i : ∀ D, l D → m D) (j : ∀ D, k D → n D) :
    P (entries (fun D => (A D).submatrix (i D) (j D))) :=
  ent_of h (Eventually.of_forall fun _ _ _ => entry_mem ..)

lemma ent_diagonal [∀ D, DecidableEq (m D)] {x : ∀ D, m D → KB}
    (h : P (values x)) : P (entries (fun D => Matrix.diagonal (x D))) := by
  apply ent_of (binsert h)
  filter_upwards with D i j
  by_cases hij : i = j <;> simp [hij, value_mem]

lemma ent_rows {B : ∀ D, Matrix (l D) (n D) KB}
    (ha : P (entries A)) (hb : P (entries B)) :
    P (entries (fun D => Matrix.fromRows (A D) (B D))) := by
  apply ent_of (bunion ha hb)
  filter_upwards with D
  rintro (i|i) j
  · exact Or.inl (entry_mem ..)
  · exact Or.inr (entry_mem ..)

lemma ent_cols {B : ∀ D, Matrix (m D) (k D) KB}
    (ha : P (entries A)) (hb : P (entries B)) :
    P (entries (fun D => Matrix.fromCols (A D) (B D))) := by
  apply ent_of (bunion ha hb)
  filter_upwards with D
  rintro i (j|j)
  · exact Or.inl (entry_mem ..)
  · exact Or.inr (entry_mem ..)

lemma ent_blocks {B : ∀ D, Matrix (m D) (k D) KB} {C : ∀ D, Matrix (l D) (n D) KB}
    {E : ∀ D, Matrix (l D) (k D) KB}
    (ha : P (entries A)) (hb : P (entries B)) (hc : P (entries C)) (he : P (entries E)) :
    P (entries (fun D => Matrix.fromBlocks (A D) (B D) (C D) (E D))) := by
  apply ent_congr (ent_rows (ent_cols ha hb) (ent_cols hc he))
  filter_upwards with D
  ext (i|i) (j|j) <;> rfl

end

/-- The entries of scalar-times-matrix. -/
lemma entries_smul (x : ℕ → KB) (A : ∀ D, Matrix (m D) (n D) KB) :
    entries (x • A) = scalar x * entries A := by
  funext D
  apply Set.Subset.antisymm
  · exact entries_subset.mpr fun _ _ => Set.mul_mem_mul rfl (entry_mem ..)
  · rintro y ⟨u,hu,-,⟨i,j,rfl⟩,rfl⟩
    rw [mem_scalar.mp hu]
    exact ⟨i,j,rfl⟩

section
variable [Times P Q R]

lemma ent_smul {x : ℕ → KB} (hx : P (scalar x)) (ha : Q (entries A)) :
    R (entries (x • A)) :=
  entries_smul x A ▸ bmul hx ha

variable [Stable R]

lemma ent_mul [∀ D, Fintype (n D)] {B : ∀ D, Matrix (n D) (k D) KB}
    (ha : P (entries A)) (hb : Q (entries B)) (hn : Subexp (fun D => Fintype.card (n D))) :
    R (entries (fun D => A D * B D)) := by
  apply ent_of (bsums (bmul ha hb) hn)
  filter_upwards with D i j
  rw [Matrix.mul_apply]
  exact sum_mem_sums (by simp) (fun _ _ => Set.mul_mem_mul (entry_mem ..) (entry_mem ..))

lemma ent_kron {B : ∀ D, Matrix (l D) (k D) KB}
    (ha : P (entries A)) (hb : Q (entries B)) :
    R (entries (fun D => A D ⊗ₖ B D)) :=
  ent_of (bmul ha hb) (Eventually.of_forall fun _ _ _ =>
    Set.mul_mem_mul (entry_mem ..) (entry_mem ..))

lemma val_mulVec [∀ D, Fintype (n D)] {x : ∀ D, n D → KB}
    (ha : P (entries A)) (hx : Q (values x)) (hn : Subexp (fun D => Fintype.card (n D))) :
    R (values (fun D => (A D).mulVec (x D))) := by
  apply val_of (bsums (bmul ha hx) hn)
  filter_upwards with D i
  exact sum_mem_sums (by simp) (fun _ _ => Set.mul_mem_mul (entry_mem ..) (value_mem ..))

end

section
variable [∀ D, Fintype (n D)] {B : ∀ D, Matrix (n D) (k D) KB}

lemma Within.mmul {S : Type*} [SetLike S KB] [SubringClass S KB] {s : S}
    (ha : Within s (entries A)) (hb : Within s (entries B)) :
    Within s (entries (fun D => A D * B D)) := by
  filter_upwards [ha,hb] with D ha hb
  rw [entries_subset] at ha hb ⊢
  exact fun i j => sum_mem fun t _ => mul_mem (ha i t) (hb t j)

lemma Whole.mmul (ha : Whole (entries A)) (hb : Whole (entries B)) :
    Whole (entries (fun D => A D * B D)) :=
  Within.mmul ha hb

lemma Based.mmul {g : Ground} (ha : Based g (entries A)) (hb : Based g (entries B)) :
    Based g (entries (fun D => A D * B D)) := by
  rw [based_via] at ha hb ⊢
  exact (ha.and hb).mono fun _ p => Within.mmul p.1 p.2

end

end OAI.NumberTheory.BSD.RADCOM.Budget
