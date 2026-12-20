module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Algebra

/-!
# Coordinates, support and elementary matrices

Selector matrices, local identities, linear maps and matrix units.
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ γ δ : Type}

section Linear

def toMatrixLinearEquiv [Finite ι] [Finite κ] :
    QMat ι κ ≃ₗ[ℝ] Matrix ι κ ℍ where
  toFun := toMatrix
  invFun := ofMatrix
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Finite ι] [Finite κ] : FiniteDimensional ℝ (QMat ι κ) :=
  toMatrixLinearEquiv.symm.finiteDimensional

theorem finrank [Finite ι] [Finite κ] :
    Module.finrank ℝ (QMat ι κ) = 4 * Nat.card ι * Nat.card κ := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [toMatrixLinearEquiv.finrank_eq, Module.finrank_matrix, Quaternion.finrank_eq_four,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, _root_.mul_comm _ 4,
    ← _root_.mul_assoc]

theorem toMatrix_mul [Fintype κ] (A : QMat ι κ) (B : QMat κ γ) :
    (A * B).toMatrix = A.toMatrix * B.toMatrix :=
  Matrix.ext (fun i j => mul_apply_fintype _ _ i j)

def mulLinear : QMat ι κ →ₗ[ℝ] QMat κ γ →ₗ[ℝ] QMat ι γ :=
  LinearMap.mk₂ ℝ (fun A B => A * B) add_mul smul_mul mul_add (fun r A => mul_smul A r)

@[simp] theorem mulLinear_apply (A : QMat ι κ) (B : QMat κ γ) :
    mulLinear A B = A * B := rfl

def adjLinearEquiv : QMat ι κ ≃ₗ[ℝ] QMat κ ι where
  toFun := adj
  invFun := adj
  left_inv := adj_adj
  right_inv := adj_adj
  map_add' := adj_add
  map_smul' := adj_smul

@[simp] theorem adjLinearEquiv_apply (A : QMat ι κ) :
    adjLinearEquiv A = A.adj := rfl

def entry (i : ι) (j : κ) : QMat ι κ →ₗ[ℝ] ℍ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem entry_apply (i : ι) (j : κ) (A : QMat ι κ) :
    entry i j A = A i j := rfl

def trLinear : QMat ι ι →ₗ[ℝ] ℝ where
  toFun := tr
  map_add' := tr_add
  map_smul' := tr_smul

@[simp] theorem trLinear_apply (A : QMat ι ι) :
    trLinear A = A.tr := rfl

variable {α : Type*}

@[simp] theorem sum_apply (s : Finset α) (f : α → QMat ι κ) (i j) :
    (∑ x ∈ s, f x) i j = ∑ x ∈ s, f x i j :=
  map_sum (entry i j) _ _

@[simp] theorem adj_sum (s : Finset α) (f : α → QMat ι κ) :
    (∑ x ∈ s, f x).adj = ∑ x ∈ s, (f x).adj :=
  map_sum adjLinearEquiv _ _

@[simp] theorem tr_sum (s : Finset α) (f : α → QMat ι ι) :
    (∑ x ∈ s, f x).tr = ∑ x ∈ s, (f x).tr :=
  map_sum trLinear _ _

theorem mul_sum (A : QMat ι κ) (s : Finset α) (f : α → QMat κ γ) :
    A * (∑ x ∈ s, f x) = ∑ x ∈ s, A * f x :=
  map_sum (mulLinear A) _ _

theorem sum_mul (s : Finset α) (f : α → QMat ι κ) (B : QMat κ γ) :
    (∑ x ∈ s, f x) * B = ∑ x ∈ s, f x * B :=
  map_sum (mulLinear.flip B) _ _

end Linear

section LocalId

theorem diagId_mul_apply [DecidableEq ι] (s : Finset ι) (A : QMat ι κ) (i j) :
    (diagId s * A) i j = if i ∈ s then A i j else 0 := by
  rw [mul_apply, finsum_eq_single _ i]
  · simp [diagId_apply]
  · intro k hk
    simp [diagId_apply, hk.symm]

theorem mul_diagId_apply [DecidableEq κ] (A : QMat ι κ) (t : Finset κ) (i j) :
    (A * diagId t) i j = if j ∈ t then A i j else 0 := by
  rw [mul_apply, finsum_eq_single _ j]
  · simp [diagId_apply]
  · intro k hk
    simp [diagId_apply, hk]

@[simp] theorem adj_diagId (s : Finset ι) : (diagId s).adj = diagId s := by
  classical
  refine ext fun i j => ?_
  by_cases h : i = j
  · subst j; by_cases hi : i ∈ s <;> simp [diagId_apply, hi]
  · simp [diagId_apply, h, Ne.symm h]

@[simp] theorem rows_diagId (s : Finset ι) : (diagId s).Rows s := by
  classical
  intro i j p
  by_contra hi
  exact p (by simp [diagId_apply, hi])

@[simp] theorem cols_diagId (s : Finset ι) : (diagId s).Cols s := by
  rw [← adj_diagId]
  exact (rows_diagId s).adj

@[simp] theorem on_diagId (s : Finset ι) : (diagId s).On s :=
  ⟨rows_diagId s, cols_diagId s⟩

@[simp] theorem tr_diagId (s : Finset ι) : (diagId s).tr = s.card := by
  classical
  rw [tr_of_rows (rows_diagId s)]
  trans ∑ _ ∈ s, (1 : ℝ)
  · exact Finset.sum_congr rfl fun i hi => by simp [diagId_apply, hi]
  · simp

@[simp] theorem diagId_univ [Fintype ι] :
    diagId (Finset.univ : Finset ι) = 1 := by
  classical
  exact ext fun _ _ => by simp [diagId_apply, one_apply]

@[simp] theorem tr_one [Finite ι] : (1 : QMat ι ι).tr = Nat.card ι := by
  let := Fintype.ofFinite ι
  rw [← diagId_univ, tr_diagId, Finset.card_univ, Nat.card_eq_fintype_card]

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

theorem Rows.diagId_mul (hA : A.Rows s) : diagId s * A = A := by
  classical
  refine ext fun i j => ?_
  rw [diagId_mul_apply]
  split
  · rfl
  · next hi => exact (hA.eq_zero hi j).symm

theorem Cols.mul_diagId (hA : A.Cols t) : A * diagId t = A := by
  classical
  refine ext fun i j => ?_
  rw [mul_diagId_apply]
  split
  · rfl
  · next hj => exact (hA.eq_zero hj i).symm

@[simp] theorem diagId_mul_eq_self : diagId s * A = A ↔ A.Rows s :=
  ⟨fun h => by rw [← h]; exact (rows_diagId s).mul _, Rows.diagId_mul⟩

@[simp] theorem mul_diagId_eq_self : A * diagId t = A ↔ A.Cols t :=
  ⟨fun h => by rw [← h]; exact (cols_diagId t).mul _, Cols.mul_diagId⟩

theorem diagId_mul_diagId [DecidableEq ι] (s t : Finset ι) :
    diagId s * diagId t = diagId (s ∩ t) := by
  refine ext fun i j => ?_
  by_cases h : i ∈ s <;> simp [diagId_mul_apply, diagId_apply, h]

@[simp] theorem diagId_self (s : Finset ι) : diagId s * diagId s = diagId s :=
  (rows_diagId s).diagId_mul

@[simp] theorem diagId_empty : diagId (∅ : Finset ι) = 0 := by
  classical
  exact ext fun _ _ => by simp [diagId_apply]

theorem mul_eq_zero_of_disjoint_support {u : Finset κ} {B : QMat κ γ}
    (hA : A.Cols t) (hB : B.Rows u) (hd : Disjoint t u) :
    A * B = 0 := by
  classical
  rw [← hA.mul_diagId, ← hB.diagId_mul, mul_assoc, ← mul_assoc (diagId _),
    diagId_mul_diagId, Finset.disjoint_iff_inter_eq_empty.mp hd, diagId_empty,
    zero_mul, mul_zero]

end LocalId

section Support

variable {A B : QMat ι κ} {C D : QMat ι ι}
variable {s : Finset ι} {t : Finset κ}

@[simp] theorem rows_zero (s : Finset ι) : (0 : QMat ι κ).Rows s :=
  fun _ _ p => (p rfl).elim

@[simp] theorem cols_zero (t : Finset κ) : (0 : QMat ι κ).Cols t :=
  fun _ _ p => (p rfl).elim

@[simp] theorem rows_adj : A.adj.Rows t ↔ A.Cols t :=
  ⟨fun h => by simpa only [adj_adj] using h.adj, Cols.adj⟩

@[simp] theorem cols_adj : A.adj.Cols s ↔ A.Rows s :=
  ⟨fun h => by simpa only [adj_adj] using h.adj, Rows.adj⟩

@[simp] theorem rows_neg : (-A).Rows s ↔ A.Rows s := by
  simp [Rows]

@[simp] theorem cols_neg : (-A).Cols t ↔ A.Cols t := by
  simp [Cols]

theorem Cols.add (hA : A.Cols t) (hB : B.Cols t) : (A+B).Cols t := by
  rw [← rows_adj, adj_add]
  exact hA.adj.add hB.adj

theorem Rows.sub (hA : A.Rows s) (hB : B.Rows s) : (A-B).Rows s := by
  rw [sub_eq_add_neg]
  exact hA.add (rows_neg.mpr hB)

theorem Cols.sub (hA : A.Cols t) (hB : B.Cols t) : (A-B).Cols t := by
  rw [sub_eq_add_neg]
  exact hA.add (cols_neg.mpr hB)

theorem Cols.smul (hA : A.Cols t) (r : ℝ) : (r • A).Cols t := by
  rw [← rows_adj, adj_smul]
  exact hA.adj.smul r

@[simp] theorem on_zero (s : Finset ι) : (0 : QMat ι ι).On s :=
  ⟨rows_zero s, cols_zero s⟩

@[simp] theorem on_univ [Fintype ι] (A : QMat ι ι) : A.On Finset.univ :=
  ⟨rows_univ _, cols_univ _⟩

theorem On.mono (hC : C.On s) {s'} (hs : s ⊆ s') : C.On s' :=
  ⟨hC.1.mono hs, hC.2.mono hs⟩

@[simp] theorem on_adj : C.adj.On s ↔ C.On s := by simp [On, and_comm]

theorem On.adj (hC : C.On s) : C.adj.On s := on_adj.mpr hC

theorem On.add (hC : C.On s) (hD : D.On s) : (C+D).On s :=
  ⟨hC.1.add hD.1, hC.2.add hD.2⟩

@[simp] theorem on_neg : (-C).On s ↔ C.On s := by simp [On]

theorem On.sub (hC : C.On s) (hD : D.On s) : (C-D).On s :=
  ⟨hC.1.sub hD.1, hC.2.sub hD.2⟩

theorem On.smul (hC : C.On s) (r : ℝ) : (r • C).On s :=
  ⟨hC.1.smul r, hC.2.smul r⟩

theorem On.mul (hC : C.On s) (hD : D.On s) : (C * D).On s :=
  ⟨hC.1.mul D, hD.2.mul C⟩

open Filter

theorem eventually_rows (A : QMat ι κ) : ∀ᶠ s in atTop, A.Rows s := by
  obtain ⟨s, h⟩ := A.exists_rows
  exact (eventually_ge_atTop s).mono fun _ hs => h.mono hs

theorem eventually_cols (A : QMat ι κ) : ∀ᶠ t in atTop, A.Cols t := by
  obtain ⟨t, h⟩ := A.exists_cols
  exact (eventually_ge_atTop t).mono fun _ ht => h.mono ht

theorem eventually_on (C : QMat ι ι) : ∀ᶠ s in atTop, C.On s :=
  (eventually_rows C).and (eventually_cols C)

end Support

section Select

@[simp] theorem select_mul_apply [Finite ι] (f : ι → κ)
    (A : QMat κ γ) (i j) :
    (select f * A) i j = A (f i) j := by
  classical
  rw [mul_apply, finsum_eq_single _ (f i)]
  · simp [select_apply]
  · intro k hk
    simp [select_apply, hk.symm]

@[simp] theorem mul_adj_select_apply [Finite κ] (A : QMat ι γ)
    (f : κ → γ) (i j) :
    (A * (select f).adj) i j = A i (f j) := by
  rw [← adj_adj (A * _), adj_mul, adj_adj, adj_apply,
    select_mul_apply, adj_apply, star_star]

@[simp] theorem select_mul [Finite ι] [Finite κ] (f : ι → κ) (g : κ → γ) :
    select f * select g = select (g ∘ f) :=
  ext fun _ _ => by rw [select_mul_apply]; rfl

@[simp] theorem select_id [Finite ι] :
    select (id : ι → ι) = 1 := rfl

theorem select_mul_adj [Finite ι] {f : ι → κ} (hf : Function.Injective f) :
    select f * (select f).adj = 1 := by
  classical
  exact ext fun _ _ => by
    rw [mul_adj_select_apply, select_apply, one_apply, hf.eq_iff]

theorem cols_select [Finite ι] {f : ι → κ} {t} (h : ∀ i, f i ∈ t) :
    (select f).Cols t := by
  classical
  intro i j p
  have H : f i = j := by
    by_contra hij
    exact p (by simp [select_apply, hij])
  exact H ▸ h i

theorem adj_mul_select [Finite ι] {f : ι → κ} {t : Finset κ} (hf : Function.Injective f)
    (ht : Set.range f = t) :
    (select f).adj * select f = diagId t := by
  classical
  have hs : (select f).Cols t :=
    cols_select fun i => show f i ∈ (t : Set κ) from ht ▸ Set.mem_range_self (f := f) i
  refine ext fun i j => ?_
  by_cases hi : i ∈ t
  · obtain ⟨k, rfl⟩ : i ∈ Set.range f := ht.symm ▸ hi
    rw [← select_mul_apply, ← mul_assoc, select_mul_adj hf, one_mul,
      diagId_apply, select_apply]
    simp [hi]
  · rw [diagId_apply, ite_eq_right (fun h => hi h.1)]
    exact (hs.adj.mul _).eq_zero hi _

/-- Restriction to a finite subset of axes. -/
def pick (s : Finset ι) : QMat (↑s) ι := select Subtype.val

@[simp] theorem pick_mul_apply (s : Finset ι) (A : QMat ι κ) (i j) :
    (pick s * A) i j = A i j :=
  select_mul_apply _ _ _ _

@[simp] theorem mul_adj_pick_apply (A : QMat ι κ) (t : Finset κ) (i j) :
    (A * (pick t).adj) i j = A i j :=
  mul_adj_select_apply _ _ _ _

@[simp] theorem cols_pick (s : Finset ι) : (pick s).Cols s :=
  cols_select fun i => i.prop

@[simp] theorem pick_mul_adj (s : Finset ι) :
    pick s * (pick s).adj = 1 :=
  select_mul_adj Subtype.val_injective

@[simp] theorem adj_mul_pick (s : Finset ι) :
    (pick s).adj * pick s = diagId s :=
  adj_mul_select Subtype.val_injective Subtype.range_val

end Select

section Scalar

@[simp] theorem scalar_zero : scalar 0 = 0 := rfl

@[simp] theorem scalar_one : scalar 1 = 1 := by
  refine ext ?_
  rintro ⟨⟩ ⟨⟩
  simp [one_apply]

@[simp] theorem scalar_add (p q : ℍ) : scalar (p+q) = scalar p + scalar q := rfl

@[simp] theorem scalar_neg (p : ℍ) : scalar (-p) = -scalar p := rfl

@[simp] theorem scalar_sub (p q : ℍ) : scalar (p-q) = scalar p - scalar q := by
  simp only [sub_eq_add_neg, scalar_add, scalar_neg]

theorem scalar_mul (p q : ℍ) : scalar (p*q) = scalar p * scalar q :=
  ext fun _ _ => by simp [mul_apply_fintype]

@[simp] theorem scalar_smul (r : ℝ) (q : ℍ) : scalar (r • q) = r • scalar q := rfl

@[simp] theorem scalar_real (r : ℝ) : scalar (r : ℍ) = r • 1 := by
  have h : (r : ℍ) = r • (1 : ℍ) := by simp [← Quaternion.coe_mul_eq_smul]
  rw [h, scalar_smul, scalar_one]

@[simp] theorem adj_scalar (p : ℍ) : (scalar p).adj = scalar (star p) := rfl

theorem scalar_injective : Function.Injective scalar :=
  fun _ _ h => congrArg (fun A => A () ()) h

@[simp] theorem scalar_inj {p q : ℍ} : scalar p = scalar q ↔ p = q :=
  scalar_injective.eq_iff

@[simp] theorem scalar_eq_zero {p : ℍ} : scalar p = 0 ↔ p = 0 :=
  scalar_inj (q := 0)

@[simp] theorem scalar_entry_self (A : QMat Unit Unit) :
    scalar (A () ()) = A := ext fun | (), () => rfl

@[simp] theorem scalar_mul_apply (p : ℍ) (v : QRow ι) (i j) :
    (scalar p * v) i j = p * v () j := by
  simp [mul_apply_fintype]

@[simp] theorem mul_scalar_apply (v : QCol ι) (p : ℍ) (i j) :
    (v * scalar p) i j = v i () * p := by
  simp [mul_apply_fintype]

theorem col_mul_row_apply (u : QCol ι) (v : QRow κ) (i j) :
    (u * v) i j = u i () * v () j := by
  simp [mul_apply_fintype]

end Scalar

section Units

@[simp] theorem adj_single (i : ι) (j : κ) (q : ℍ) :
    (single i j q).adj = single j i (star q) := by
  classical
  refine ext fun _ _ => ?_
  rw [adj_apply, single_apply, single_apply]
  simp [and_comm, apply_ite star]

@[simp] theorem single_eq_zero {i : ι} {j : κ} {q : ℍ} :
    single i j q = 0 ↔ q = 0 := by

  classical
  constructor
  · intro h; simpa [single_apply] using congrArg (fun A => A i j) h
  · rintro rfl; exact ext fun _ _ => by simp [single_apply]

theorem rows_single {s : Finset ι} {i} (hi : i ∈ s) (j : κ) (q : ℍ) :
    (single i j q).Rows s := by
  classical
  intro k l h
  rw [single_apply] at h
  split at h
  · next e => exact e.1.symm ▸ hi
  · contradiction

theorem cols_single {t : Finset κ} (i : ι) {j} (hj : j ∈ t) (q : ℍ) :
    (single i j q).Cols t := by
  rw [← rows_adj, adj_single]
  exact rows_single hj _ _

theorem unitRow_apply [DecidableEq ι] (j : ι) (k l) :
    unitRow j k l = if l = j then 1 else 0 := by
  cases k; simp [unitRow, single_apply]

theorem unitCol_apply [DecidableEq ι] (i : ι) (k l) :
    unitCol i k l = if k = i then 1 else 0 := by
  cases l; simp [unitCol, single_apply]

@[simp] theorem adj_unitRow (i : ι) : (unitRow i).adj = unitCol i := by
  simp [unitRow, unitCol]

@[simp] theorem adj_unitCol (i : ι) : (unitCol i).adj = unitRow i := by
  simp [unitRow, unitCol]

theorem rows_unitCol {s : Finset ι} {i} (hi : i ∈ s) : (unitCol i).Rows s :=
  rows_single hi _ _

theorem cols_unitRow {s : Finset ι} {i} (hi : i ∈ s) : (unitRow i).Cols s :=
  cols_single _ hi _

@[simp] theorem unitRow_mul_apply (i : ι) (A : QMat ι κ) (k j) :
    (unitRow i * A) k j = A i j := by
  classical
  rw [mul_apply, finsum_eq_single _ i]
  · simp [unitRow_apply]
  · intro l hl; simp [unitRow_apply, hl]

@[simp] theorem mul_unitCol_apply (A : QMat ι κ) (j : κ) (i k) :
    (A * unitCol j) i k = A i j := by
  classical
  rw [mul_apply, finsum_eq_single _ j]
  · simp [unitCol_apply]
  · intro l hl; simp [unitCol_apply, hl]

theorem unitRow_mul_unitCol [DecidableEq ι] (i j : ι) :
    unitRow i * unitCol j = if i = j then 1 else 0 := by
  refine ext ?_
  rintro ⟨⟩ ⟨⟩
  rw [unitRow_mul_apply, unitCol_apply]
  split <;> simp [one_apply]

@[simp] theorem unitRow_mul_unitCol_self (i : ι) :
    unitRow i * unitCol i = 1 := by
  classical
  simp [unitRow_mul_unitCol]

theorem unitCol_mul_unitRow (i : ι) (j : κ) :
    unitCol i * unitRow j = single i j 1 := by
  classical
  refine ext fun k l => ?_
  by_cases h : k = i <;>
    simp [col_mul_row_apply, unitCol_apply, unitRow_apply, single_apply, h]

theorem single_eq (i : ι) (j : κ) (q : ℍ) :
    single i j q = unitCol i * scalar q * unitRow j := by
  classical
  refine ext fun k l => ?_
  rw [col_mul_row_apply, mul_scalar_apply]
  by_cases h : k = i <;>
    simp [single_apply, unitCol_apply, unitRow_apply, h]

theorem scalar_entry (A : QMat ι κ) (i j) :
    scalar (A i j) = unitRow i * A * unitCol j :=
  ext fun _ _ => by rw [mul_unitCol_apply, unitRow_mul_apply, scalar_apply]

theorem ext_row {A B : QMat ι κ}
    (h : ∀ i : ι, unitRow i * A = unitRow i * B) : A = B :=
  ext fun i j => by rw [← unitRow_mul_apply _ _ () j, h, unitRow_mul_apply]

theorem ext_col {A B : QMat ι κ}
    (h : ∀ j : κ, A * unitCol j = B * unitCol j) : A = B :=
  ext fun i j => by rw [← mul_unitCol_apply _ _ i (), h, mul_unitCol_apply]

theorem diagId_eq_sum_single (s : Finset ι) : diagId s = ∑ i ∈ s, single i i 1 := by
  classical
  refine ext fun i j => ?_
  rw [diagId_apply, sum_apply]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp [single_apply, hi, eq_comm]
    · intro k _ hk; simp [single_apply, hk.symm]
  · rw [ite_eq_right (fun h => hi h.1)]
    refine (Finset.sum_eq_zero ?_).symm
    intro k hk
    have : i ≠ k := by rintro rfl; contradiction
    simp [single_apply, this]


theorem diagId_eq_sum (s : Finset ι) : diagId s = ∑ i ∈ s, unitCol i * unitRow i := by
  simp only [diagId_eq_sum_single, unitCol_mul_unitRow]

theorem sum_single {A : QMat ι κ} {s : Finset ι} {t : Finset κ}
    (hA : A.Rows s) (hB : A.Cols t) :
    ∑ i ∈ s, ∑ j ∈ t, single i j (A i j) = A := by
  calc
    _ = diagId s * A * diagId t := by
      rw [diagId_eq_sum s, diagId_eq_sum t, sum_mul, sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [single_eq, scalar_entry]
      simp only [mul_assoc]
    _ = A := by rw [hA.diagId_mul, hB.mul_diagId]

end Units

end OAI.NumberTheory.BSD.RADCOM.QMat
