module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-!
# Coefficient subrings
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ γ δ : Type}

variable {S : Type} [SetLike S ℍ] {s : S}
variable {A B : QMat ι κ}

theorem EntriesIn.mono {t : S} (hA : A.EntriesIn s) (h : (s : Set ℍ) ⊆ t) :
    A.EntriesIn t :=
  fun i j => h (hA i j)

@[simp] theorem entriesIn_scalar {q : ℍ} : (scalar q).EntriesIn s ↔ q ∈ s :=
  ⟨fun h => h () (), fun h _ _ => h⟩

theorem EntriesIn.adj [StarMemClass S ℍ] (hA : A.EntriesIn s) :
    A.adj.EntriesIn s :=
  fun i j => star_mem (hA j i)

@[simp] theorem entriesIn_adj [StarMemClass S ℍ] :
    A.adj.EntriesIn s ↔ A.EntriesIn s :=
  ⟨fun h => by simpa only [adj_adj] using h.adj, EntriesIn.adj⟩

section Subring

variable [SubringClass S ℍ]

@[simp] theorem entriesIn_zero (s : S) : (0 : QMat ι κ).EntriesIn s :=
  fun _ _ => zero_mem s

theorem EntriesIn.add (hA : A.EntriesIn s) (hB : B.EntriesIn s) :
    (A+B).EntriesIn s := by
  intro i j
  rw [add_apply]; exact add_mem (hA i j) (hB i j)

theorem EntriesIn.neg (hA : A.EntriesIn s) : (-A).EntriesIn s := by
  intro i j
  rw [neg_apply]; exact neg_mem (hA i j)

@[simp] theorem entriesIn_neg : (-A).EntriesIn s ↔ A.EntriesIn s :=
  ⟨fun h => by simpa only [neg_neg] using h.neg, EntriesIn.neg⟩

theorem EntriesIn.sub (hA : A.EntriesIn s) (hB : B.EntriesIn s) :
    (A-B).EntriesIn s := by
  intro i j
  rw [sub_apply]; exact sub_mem (hA i j) (hB i j)

theorem EntriesIn.smul (hA : A.EntriesIn s) {r : ℝ} (hr : (r : ℍ) ∈ s) :
    (r • A).EntriesIn s := by
  intro i j
  rw [smul_apply, ← Quaternion.coe_mul_eq_smul]
  exact mul_mem hr (hA i j)

theorem EntriesIn.mul {B : QMat κ γ} (hA : A.EntriesIn s) (hB : B.EntriesIn s) :
    (A * B).EntriesIn s := by
  obtain ⟨t, ht⟩ := A.exists_cols
  intro i j
  rw [mul_apply_of_cols ht]
  exact sum_mem (fun k _ => mul_mem (hA i k) (hB k j))

theorem entriesIn_sum {α : Type*} {t : Finset α} {f : α → QMat ι κ}
    (h : ∀ x ∈ t, (f x).EntriesIn s) :
    (∑ x ∈ t, f x).EntriesIn s := by
  intro i j
  rw [sum_apply]
  exact sum_mem (fun x hx => h x hx i j)

@[simp] theorem entriesIn_select (s : S) [Finite ι] (f : ι → κ) :
    (select f).EntriesIn s := by
  classical
  intro i j
  rw [select_apply]
  split
  · exact one_mem s
  · exact zero_mem s

@[simp] theorem entriesIn_pick (s : S) (t : Finset ι) :
    (pick t).EntriesIn s :=
  entriesIn_select s _

@[simp] theorem entriesIn_one (s : S) [Finite ι] :
    (1 : QMat ι ι).EntriesIn s :=
  entriesIn_select s _

@[simp] theorem entriesIn_diagId (s : S) (t : Finset ι) :
    (diagId t).EntriesIn s := by
  classical
  intro i j
  rw [diagId_apply]
  split
  · exact one_mem s
  · exact zero_mem s

@[simp] theorem entriesIn_single {i : ι} {j : κ} {q : ℍ} :
    (single i j q).EntriesIn s ↔ q ∈ s := by
  classical
  constructor
  · intro h; simpa [single_apply] using h i j
  · intro h k l
    rw [single_apply]
    split
    · exact h
    · exact zero_mem s

@[simp] theorem entriesIn_unitRow (s : S) (i : ι) : (unitRow i).EntriesIn s :=
  entriesIn_single.mpr (one_mem s)

@[simp] theorem entriesIn_unitCol (s : S) (i : ι) : (unitCol i).EntriesIn s :=
  entriesIn_single.mpr (one_mem s)

end Subring

section Subfield

variable [SubfieldClass S ℍ]

theorem EntriesIn.rat_smul (hA : A.EntriesIn s) (r : ℚ) :
    (r • A).EntriesIn s := by
  intro i j
  rw [rat_smul_apply, Rat.smul_def]
  exact mul_mem (SubfieldClass.ratCast_mem s r) (hA i j)

variable [StarMemClass S ℍ]

theorem subfield_re_mem {q : ℍ} (h : q ∈ s) : (q.re : ℍ) ∈ s := by
  have H : (2 : ℍ) ∈ s := by simp
  have H2 : (2 : ℍ) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℝ ℍ)]
    exact ((map_ne_zero _).mpr (by norm_num : (2 : ℝ) ≠ 0))
  have hh := mul_mem (inv_mem H) (add_mem h (star_mem h))
  rwa [Quaternion.self_add_star, inv_mul_cancel_left₀ H2] at hh

theorem EntriesIn.tr_mem {A : QMat ι ι} (hA : A.EntriesIn s) :
    (A.tr : ℍ) ∈ s := by
  obtain ⟨t, ht⟩ := A.exists_rows
  change (algebraMap ℝ ℍ) A.tr ∈ s
  rw [tr_of_rows ht, map_sum]
  exact sum_mem (fun i _ => subfield_re_mem (hA i i))

end Subfield

end OAI.NumberTheory.BSD.RADCOM.QMat
