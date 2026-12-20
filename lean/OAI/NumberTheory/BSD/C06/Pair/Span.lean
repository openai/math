module

public import OAI.NumberTheory.BSD.AG.Widths.Sq

/-!
# Marker spans for paired modules

Choose axis names for two rows of markers, vertical `y` and horizontal `z`.
These spans are indexed by an arbitrary finite type (also used to index
the vertical packet data).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Pair
open scoped ComplexOrder

/-- A homogeneous row of divided axes. -/
structure Row (c : Color) (ι : Type) where
  get : ι → Axis
  inj : Function.Injective get
  color (i) : (get i).color = c
  div (i) : (get i).div = true
  scope : Scope
  mem_scope_iff {x} : x ∈ scope ↔ ∃ i, get i = x

variable {c : Color} {ι : Type}

instance : CoeFun (Row c ι) (fun _ => ι → Axis) := ⟨Row.get⟩

namespace Row
variable (r : Row c ι)

@[simp] theorem mem_scope (i) : r i ∈ r.scope :=
  r.mem_scope_iff.mpr ⟨i, rfl⟩

theorem allDiv : AllDiv r.scope := by
  intro x hx
  obtain ⟨i, rfl⟩ := r.mem_scope_iff.mp hx
  exact r.div i

theorem uniform : Uniform r.scope c := by
  refine ⟨?_, r.allDiv⟩
  intro x hx
  obtain ⟨i, rfl⟩ := r.mem_scope_iff.mp hx
  exact r.color i

theorem goodRow (i) : GoodRowIn r.scope c (r i).row :=
  .axis (r.mem_scope i) (r.color i) (r.div i)

def equiv : ι ≃ r.scope :=
  Equiv.ofBijective (fun i => ⟨r i, r.mem_scope i⟩)
    ⟨fun _ _ e => r.inj (congrArg Subtype.val e), by
      rintro ⟨x, hx⟩
      obtain ⟨i, rfl⟩ := r.mem_scope_iff.mp hx
      exact ⟨i, rfl⟩⟩

@[simp] theorem coe_equiv (i) : (r.equiv i).val = r i := rfl

@[simp] theorem get_symm (x : r.scope) : r (r.equiv.symm x) = x := by
  rw [← r.coe_equiv, Equiv.apply_symm_apply]

@[implicit_reducible] def fintype : Fintype ι := Fintype.ofEquiv _ r.equiv.symm

def diagR (a : ι → ℝ) : Width :=
  letI := r.fintype
  ∑ i, (a i) • (r i).sq

theorem diagR_sum [g : Fintype ι] (a) : r.diagR a = ∑ i, (a i) • (r i).sq := by
  rw [Subsingleton.elim g r.fintype]
  rfl

def diag (a : ι → ℚ) : Width := r.diagR (fun i => a i)

theorem diagR_in (a) : (r.diagR a).In r.scope := by
  let := r.fintype
  exact .sum (fun i _ => .smul (.sq (r.mem_scope i)) _)

theorem diag_in (a) : (r.diag a).In r.scope := r.diagR_in _

@[simp] theorem diagR_zero : r.diagR 0 = 0 := by
  let := r.fintype
  exact Finset.sum_eq_zero (fun i _ => zero_smul ℝ (r i).sq)

@[simp] theorem diag_zero : r.diag 0 = 0 := by
  simp only [diag, Pi.zero_apply, Rat.cast_zero]
  exact r.diagR_zero

theorem diagR_add (a b) : r.diagR (a + b) = r.diagR a + r.diagR b := by
  let := r.fintype
  simp only [diagR_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => add_smul (a i) (b i) (r i).sq

theorem diag_add (a b) : r.diag (a + b) = r.diag a + r.diag b := by
  simp [diag, ← r.diagR_add]
  rfl

theorem diagR_smul (t : ℝ) (a) : r.diagR (t • a) = t • r.diagR a := by
  let := r.fintype
  simp [diagR_sum, mul_smul, Finset.smul_sum]

theorem diag_smul (t : ℚ) (a) : r.diag (t • a) = (t : ℝ) • r.diag a := by
  simp [diag, ← r.diagR_smul]
  rfl

theorem diagR_off (a) {i j} (ne : i ≠ j) : r.diagR a i j = 0 := by
  let := r.fintype
  simp only [diagR_sum, FMat.sum_apply, FMat.smul_apply, Axis.sq_off _ ne, smul_zero,
    Finset.sum_const_zero]

theorem diag_off (a) {i j} (ne : i ≠ j) : r.diag a i j = 0 :=
  r.diagR_off _ ne

@[simp] theorem diagR_apply (a) (i) : r.diagR a (r i) (r i) = a i := by
  classical
  let := r.fintype
  simp only [diagR_sum, FMat.sum_apply, FMat.smul_apply, Axis.sq_apply, r.inj.eq_iff]
  simp

@[simp] theorem diag_apply (a) (i) : r.diag a (r i) (r i) = a i := by
  simp [diag]

theorem diagR_eq {a} (f : Axis → ℂ) (h : ∀ i, f (r i) = (a i : ℝ)) :
    r.diagR a = FMat.diag r.scope f := by
  refine (r.diagR_in a).ext FMat.In.diag ?_
  intro i hi j _
  rw [FMat.diag_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left ⟨hi, rfl⟩]
    obtain ⟨x, rfl⟩ := r.mem_scope_iff.mp hi
    rw [r.diagR_apply, h]
  · rw [r.diagR_off _ hij, ite_eq_right fun t => hij t.2]

theorem diag_eq {a} (f : Axis → ℂ) (h : ∀ i, f (r i) = (a i : ℚ)) :
    r.diag a = FMat.diag r.scope f :=
  r.diagR_eq _ (by simpa only [Complex.ofReal_ratCast])

theorem diagR_single [DecidableEq ι] (i : ι) (x : ℝ) :
    r.diagR (Pi.single i x) = x • (r i).sq := by
  let := r.fintype
  rw [diagR_sum]
  rw [Finset.sum_eq_single i, Pi.single_eq_same]
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne]
    exact zero_smul ℝ (r j).sq
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem diag_single [DecidableEq ι] (i : ι) (x : ℚ) :
    r.diag (Pi.single i x) = (x : ℝ) • (r i).sq := by
  rw [← r.diagR_single, diag]
  congr 1
  funext j
  by_cases e : j = i <;> simp [e]

end Row

/-- Two sides with disjoint axes. -/
structure Span (c : Color) (ι : Type) where
  y : Row c ι
  z : Row .M ι
  sep : Disjoint y.scope z.scope

namespace Span
variable (S : Span c ι)

def scope : Scope := S.y.scope ∪ S.z.scope

theorem allDiv : AllDiv S.scope := by
  intro x hx
  rcases Finset.mem_union.mp hx with hy | hz
  · exact S.y.allDiv hy
  · exact S.z.allDiv hz

theorem y_sub : S.y.scope ⊆ S.scope := Finset.subset_union_left
theorem z_sub : S.z.scope ⊆ S.scope := Finset.subset_union_right

@[simp] theorem y_mem (i) : S.y i ∈ S.scope := S.y_sub (S.y.mem_scope i)
@[simp] theorem z_mem (i) : S.z i ∈ S.scope := S.z_sub (S.z.mem_scope i)

@[simp] theorem y_not_mem (i) : S.y i ∉ S.z.scope :=
  Finset.disjoint_left.mp S.sep (S.y.mem_scope i)

@[simp] theorem z_not_mem (i) : S.z i ∉ S.y.scope :=
  Finset.disjoint_left.mp S.sep.symm (S.z.mem_scope i)

theorem apart (i j) : S.y i ≠ S.z j := by
  intro e
  exact S.y_not_mem i (e.symm ▸ S.z.mem_scope j)

def diagR (a b : ι → ℝ) : Width := S.y.diagR a + S.z.diagR b
def diag (a b : ι → ℚ) : Width := S.y.diag a + S.z.diag b

theorem diag_cast (a b) : S.diag a b = S.diagR (fun i => a i) (fun i => b i) := rfl

theorem diagR_in (a b) : (S.diagR a b).In S.scope :=
  .add (FMat.In.mono (S.y.diagR_in a) S.y_sub) (FMat.In.mono (S.z.diagR_in b) S.z_sub)

theorem diag_in (a b) : (S.diag a b).In S.scope := S.diagR_in _ _

theorem diagR_add (a a' b b') :
    S.diagR (a + a') (b + b') = S.diagR a b + S.diagR a' b' := by
  unfold diagR
  rw [Row.diagR_add, Row.diagR_add, add_add_add_comm]

theorem diag_add (a a' b b') :
    S.diag (a + a') (b + b') = S.diag a b + S.diag a' b' := by
  unfold diag
  rw [Row.diag_add, Row.diag_add, add_add_add_comm]

theorem diagR_off (a b) {i j} (ne : i ≠ j) : S.diagR a b i j = 0 := by
  rw [diagR, FMat.add_apply, S.y.diagR_off _ ne, S.z.diagR_off _ ne, add_zero]

theorem diag_off (a b) {i j} (ne : i ≠ j) : S.diag a b i j = 0 :=
  S.diagR_off _ _ ne

@[simp] theorem diagR_y (a b) (i) : S.diagR a b (S.y i) (S.y i) = a i := by
  rw [diagR, FMat.add_apply, Row.diagR_apply, (S.z.diagR_in _).1 (S.y_not_mem i), add_zero]

@[simp] theorem diagR_z (a b) (i) : S.diagR a b (S.z i) (S.z i) = b i := by
  rw [diagR, FMat.add_apply, S.z.diagR_apply, (S.y.diagR_in _).1 (S.z_not_mem i), zero_add]

@[simp] theorem diag_y (a b) (i) : S.diag a b (S.y i) (S.y i) = a i := by
  simp [diag_cast]

@[simp] theorem diag_z (a b) (i) : S.diag a b (S.z i) (S.z i) = b i := by
  simp [diag_cast]

theorem mem_scope_iff {x} :
    x ∈ S.scope ↔ (∃ i, S.y i = x) ∨ ∃ i, S.z i = x := by
  rw [scope, Finset.mem_union, Row.mem_scope_iff, Row.mem_scope_iff]

theorem diag_ext {W V : Width} (hW : W.In S.scope) (hV : V.In S.scope)
    (hw : ∀ ⦃i j⦄, i ≠ j → W i j = 0) (hv : ∀ ⦃i j⦄, i ≠ j → V i j = 0)
    (hy : ∀ i, W (S.y i) (S.y i) = V (S.y i) (S.y i))
    (hz : ∀ i, W (S.z i) (S.z i) = V (S.z i) (S.z i)) : W = V := by
  apply hW.ext hV
  intro i hi j _
  rcases eq_or_ne i j with rfl | ne
  · rcases S.mem_scope_iff.mp hi with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hy i
    · exact hz i
  · rw [hw ne, hv ne]

theorem diagR_eq {a b} (f : Axis → ℂ)
    (hy : ∀ i, f (S.y i) = (a i : ℝ)) (hz : ∀ i, f (S.z i) = (b i : ℝ)) :
    S.diagR a b = FMat.diag S.scope f := by
  apply S.diag_ext (S.diagR_in _ _) FMat.In.diag (fun _ _ => S.diagR_off _ _)
  · intro i j ne
    simp [FMat.diag_apply, ne]
  · simp [FMat.diag_apply, hy]
  · simp [FMat.diag_apply, hz]

theorem diag_eq {a b} (f : Axis → ℂ)
    (hy : ∀ i, f (S.y i) = (a i : ℚ)) (hz : ∀ i, f (S.z i) = (b i : ℚ)) :
    S.diag a b = FMat.diag S.scope f :=
  S.diagR_eq _ (by simp [hy]) (by simp [hz])

theorem diagR_const (t : ℝ) :
    S.diagR (fun _ => t) (fun _ => t) = t • projW S.scope := by
  rw [S.diagR_eq (fun _ => t) (fun _ => rfl) (fun _ => rfl)]
  ext1
  simp [FMat.diag_apply, projW, FMat.proj_apply]

theorem diag_const (t : ℚ) :
    S.diag (fun _ => t) (fun _ => t) = (t : ℝ) • projW S.scope :=
  S.diagR_const _

variable (c ι) in
theorem exists_span [Fintype ι] : Nonempty (Span c ι) := by
  let t : (Bool × ι) ↪ ℝ := (Fintype.equivFin _).toEmbedding.trans
    (Function.Embedding.trans ⟨Fin.val, Fin.val_injective⟩ (Infinite.natEmbedding ℝ))
  let row (d : Color) (b : Bool) : Row d ι := {
    get := fun i => ⟨d, true, t (b, i)⟩
    inj := by
      intro i j e
      exact congrArg Prod.snd (t.injective (congrArg Axis.tag e))
    color := fun _ => rfl
    div := fun _ => rfl
    scope := Finset.univ.image fun i => ⟨d, true, t (b, i)⟩
    mem_scope_iff := by simp
  }
  refine ⟨⟨row c false, row .M true, Finset.disjoint_left.mpr ?_⟩⟩
  intro x hx hx'
  obtain ⟨i, rfl⟩ := (row _ _).mem_scope_iff.mp hx
  obtain ⟨j, e⟩ := (row _ _).mem_scope_iff.mp hx'
  have ne : true = false := congrArg Prod.fst (t.injective (congrArg Axis.tag e))
  cases ne

end Span
end OAI.NumberTheory.BSD.C06.Pair
