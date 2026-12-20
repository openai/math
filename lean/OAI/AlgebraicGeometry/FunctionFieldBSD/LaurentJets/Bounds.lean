module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Jet order bounds and subalgebras

Use the predicates `z.X a` (i ≥ a), `z.Vert m` (j ≥ m), `z.Hor m`
(i+j ≥ m), definitionally `z.Bound .x a` etc. Lemmas live in
`Jet.Bound` and so are available by dot notation on proofs.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

namespace Jet

variable {k S : Type} [Field k] {d : ℕ} {w : Option ℕ}
variable {z z' : Jet k S d w} {i j : ℤ}


/-- Degree directions. -/
inductive Dir | x | vert | hor

@[simp] def Dir.wt : Dir → ℤ → ℤ → ℤ
  | .x, i, _ => i
  | .vert, _, j => j
  | .hor, i, j => i + j

/-- Lower degree bound on support. -/
def Bound (D : Dir) (m : ℤ) (z : Jet k S d w) : Prop :=
  ∀ ⦃i j⦄, cf i j z ≠ 0 → m ≤ D.wt i j

abbrev X (a : ℤ) (z : Jet k S d w) := z.Bound .x a
abbrev Vert (m : ℤ) (z : Jet k S d w) := z.Bound .vert m
abbrev Hor (m : ℤ) (z : Jet k S d w) := z.Bound .hor m

variable {D : Dir} {m n : ℤ}

namespace Bound

lemma mono (h : z.Bound D m) (hle : n ≤ m) : z.Bound D n :=
  fun _ _ hne ↦ hle.trans (h hne)

lemma cf_zero (h : z.Bound D m) (hlt : D.wt i j < m) : cf i j z = 0 :=
  by_contra fun hne ↦ hlt.not_ge (h hne)

@[simp] lemma zero : Bound D m (0 : Jet k S d w) :=
  fun _ _ h ↦ (h (map_zero _)).elim

lemma add (h : z.Bound D m) (h' : z'.Bound D m) : (z + z').Bound D m := by
  intro i j hne
  by_contra! hlt
  exact hne (by rw [map_add, h.cf_zero hlt, h'.cf_zero hlt, add_zero])

lemma smul (h : z.Bound D m) (c : k) : (c • z).Bound D m := by
  intro i j hne
  by_contra! hlt
  exact hne (by rw [map_smul, h.cf_zero hlt, smul_zero])

lemma neg (h : z.Bound D m) : (-z).Bound D m := by
  simpa using h.smul (-1)

lemma sub (h : z.Bound D m) (h' : z'.Bound D m) : (z-z').Bound D m := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma mul (h : z.Bound D m) (h' : z'.Bound D n) : (z*z').Bound D (m+n) := by
  intro i j hne
  obtain ⟨a,b,h1,h2⟩ := supp_mul hne
  have := add_le_add (h h1) (h' h2)
  cases D <;> simp only [Dir.wt] at * <;> omega

lemma mul_right (h : z.Bound D m) (h' : z'.Bound D 0) : (z*z').Bound D m := by
  simpa using h.mul h'

lemma mul_left (h : z.Bound D m) (h' : z'.Bound D 0) : (z'*z).Bound D m := by
  simpa using h'.mul h

end Bound

lemma bound_mono : Bound D (D.wt i j) (mono i j : Jet k S d w) := by
  intro a b h
  rw [cf_mono] at h
  split_ifs at h with he
  · rw [he.2.1, he.2.2]
  · exact (h rfl).elim

@[simp] lemma Bound.one : Bound D 0 (1 : Jet k S d w) := by
  cases D <;> rw [← mono_zero] <;> exact bound_mono

lemma Bound.algebraMap (c : k) : Bound D 0 (algebraMap k (Jet k S d w) c) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Bound.one.smul c

@[simp] lemma bound_cn (c : S → k) : Bound D 0 (cn c : Jet k S d w) := by
  intro a b h
  rw [cf_cn] at h
  split_ifs at h with he
  · rw [he.2.1, he.2.2]
    cases D <;> exact le_rfl
  · exact (h rfl).elim

variable (k S d) in
/-- Degree filtration. -/
def filtration (w : Option ℕ) (D : Dir) (m : ℤ) : Submodule k (Jet k S d w) where
  carrier := {z | z.Bound D m}
  zero_mem' := Bound.zero
  add_mem' := Bound.add
  smul_mem' c _ h := Bound.smul h c

@[simp] lemma mem_filtration : z ∈ filtration k S d w D m ↔ z.Bound D m := .rfl

lemma Bound.sum {ι : Type*} {s : Finset ι} {f : ι → Jet k S d w}
    (h : ∀ i ∈ s, (f i).Bound D m) : (∑ i ∈ s, f i).Bound D m :=
  (filtration k S d w D m).sum_mem h

variable (k S d) in
/-- Subalgebra of nonnegative degree. -/
def regular (w : Option ℕ) (D : Dir) : Subalgebra k (Jet k S d w) where
  carrier := {z | z.Bound D 0}
  algebraMap_mem' := Bound.algebraMap
  add_mem' := Bound.add
  mul_mem' := Bound.mul_right

@[simp] lemma mem_regular : z ∈ regular k S d w D ↔ z.Bound D 0 := .rfl

variable (k S d) in
/-- Vertically regular. -/
abbrev V (w : Option ℕ := none) := regular k S d w .vert

variable (k S d) in
/-- Horizontally regular. -/
abbrev H (w : Option ℕ := none) := regular k S d w .hor

lemma Bound.pow (h : z.Bound D m) (n : ℕ) : (z^n).Bound D (n*m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

lemma Bound.prod {ι : Type*} {s : Finset ι} {f : ι → Jet k S d w} {m : ι → ℤ}
    (h : ∀ i ∈ s, (f i).Bound D (m i)) :
    (∏ i ∈ s, f i).Bound D (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

@[simp] lemma X0 (z : Jet k S d w) : z.X 0 :=
  fun _ _ h ↦ (cf_box h).1

lemma exists_vert (z : Jet k S d w) : ∃ m, z.Vert m := by
  obtain ⟨m,h⟩ := z.bdd_cf
  exact ⟨m, fun i j ↦ h i j⟩

@[simp] lemma hor_band {b : ℕ} (z : Band k S d b) : z.Hor 0 :=
  fun _ _ h ↦ (box_some.mp (cf_box h)).2.2.1

lemma Bound.toHor (h : z.Vert m) : z.Hor m :=
  fun _ _ he ↦ (h he).trans (le_add_of_nonneg_left (cf_box he).1)

lemma Bound.toHor' (h : z.Vert m) (hx : z.X n) : z.Hor (n+m) :=
  fun _ _ he ↦ add_le_add (hx he) (h he)

lemma Bound.toVert (h : z.Hor m) (hle : n + (d : ℤ) ≤ m + 1) : z.Vert n := by
  intro i j he
  have hd := (cf_box he).2.1
  have := h he
  simp only [Dir.wt] at *
  omega

lemma Bound.vanish (h : z.X m) (hle : d ≤ m) : z = 0 := by
  refine ext_box fun _ _ hp ↦ ?_
  rw [map_zero]
  exact h.cf_zero (hp.2.1.trans_le hle)

lemma Bound.mul_X_left (h : z.X m) (u : Jet k S d w) : (u*z).X m :=
  h.mul_left u.X0

lemma Bound.mul_X_right (h : z.X m) (u : Jet k S d w) : (z*u).X m :=
  h.mul_right u.X0

@[simp] lemma X_x : X 1 (x : Jet k S d w) := bound_mono
@[simp] lemma vert_x : Vert 0 (x : Jet k S d w) := bound_mono
@[simp] lemma hor_x : Hor 1 (x : Jet k S d w) := bound_mono
@[simp] lemma X_e : X 1 (e : Jet k S d w) := bound_mono
@[simp] lemma vert_e : Vert (-1) (e : Jet k S d w) := bound_mono
lemma hor_e : Hor 0 (e : Jet k S d w) := bound_mono

@[simp] lemma vert_t : Vert m (t m : Jet k S d w) := bound_mono
@[simp] lemma hor_t : Hor m (t m : Jet k S d w) := by
  simpa only [Dir.wt, zero_add] using!
    (bound_mono (k := k) (S := S) (d := d) (w := w) (D := .hor) (i := 0) (j := m))

private lemma bound_t_mul {z : Jet k S d} (a : ℤ) :
    (t a * z).Bound D m ↔ z.Bound D (m - D.wt 0 a) := by
  constructor
  · intro h
    have he := (bound_mono (i := 0) (j := -a)).mul h
    rw [← t, ← mul_assoc, t_mul, neg_add_cancel, t_zero, one_mul] at he
    exact he.mono (by cases D <;> simp only [Dir.wt] <;> omega)
  · intro h
    exact ((bound_mono (i := 0) (j := a)).mul h).mono (by omega)

@[simp] lemma X_t_mul {z : Jet k S d} (a : ℤ) : (t a * z).X m ↔ z.X m := by
  rw [X, bound_t_mul, Dir.wt, sub_zero]

@[simp] lemma vert_t_mul {z : Jet k S d} (a : ℤ) : (t a * z).Vert m ↔ z.Vert (m-a) :=
  bound_t_mul _

@[simp] lemma hor_t_mul {z : Jet k S d} (a : ℤ) : (t a * z).Hor m ↔ z.Hor (m-a) := by
  rw [Hor, bound_t_mul, Dir.wt, zero_add]

end Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
