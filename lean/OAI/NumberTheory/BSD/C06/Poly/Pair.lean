module

public import OAI.NumberTheory.BSD.AG.Widths.Basic
public import Mathlib.Analysis.Quaternion

/-!
# Quaternionic pairings indexed by marks

We use left quaternionic rows; forms are left-linear in their first entry.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD
public section

open scoped Quaternion

abbrev QRow := Axis →₀ ℍ

@[expose] def Axis.qrow (i : Axis) : QRow := Finsupp.single i 1

/-- Embedding via the standard complex subalgebra. -/
def MarkRow.toQ (x : MarkRow) : QRow :=
  Finsupp.mapRange Quaternion.ofComplex (map_zero _) x

@[simp] theorem MarkRow.toQ_apply (x : MarkRow) (i : Axis) :
    x.toQ i = Quaternion.ofComplex (x i) := by rfl

@[simp] theorem MarkRow.toQ_support (x : MarkRow) : x.toQ.support = x.support := by
  ext i
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, toQ_apply, map_ne_zero_iff]
  exact Quaternion.ofComplex.injective

@[simp] theorem MarkRow.toQ_add (x y : MarkRow) :
    MarkRow.toQ (x + y) = x.toQ + y.toQ :=
  Finsupp.ext fun i => map_add Quaternion.ofComplex (x i) (y i)

@[simp] theorem MarkRow.toQ_zero : MarkRow.toQ 0 = 0 :=
  Finsupp.ext fun _ => map_zero Quaternion.ofComplex

@[simp] theorem MarkRow.toQ_complex_smul (c : ℂ) (x : MarkRow) :
    MarkRow.toQ (c • x) = Quaternion.ofComplex c • x.toQ :=
  Finsupp.ext fun i => map_mul Quaternion.ofComplex c (x i)

@[simp] theorem MarkRow.toQ_smul (c : ℝ) (x : MarkRow) :
    MarkRow.toQ (c • x) = c • x.toQ :=
  Finsupp.ext fun i => map_smul Quaternion.ofComplex c (x i)

@[expose] def MarkRow.toQL : MarkRow →ₗ[ℝ] QRow where
  toFun := MarkRow.toQ
  map_add' := MarkRow.toQ_add
  map_smul' := MarkRow.toQ_smul

@[simp] theorem MarkRow.toQ_neg (x : MarkRow) :
    MarkRow.toQ (-x) = -x.toQ := map_neg MarkRow.toQL x

@[simp] theorem MarkRow.toQ_sub (x y : MarkRow) :
    MarkRow.toQ (x - y) = x.toQ - y.toQ := map_sub MarkRow.toQL x y

@[simp] theorem MarkRow.toQ_sum {ι : Type*} (s : Finset ι) (f : ι → MarkRow) :
    MarkRow.toQ (∑ i ∈ s, f i) = ∑ i ∈ s, (f i).toQ :=
  map_sum MarkRow.toQL f s

@[simp] theorem Axis.toQ_row (i : Axis) : i.row.toQ = i.qrow := by
  simp [Axis.row, MarkRow.toQ, Axis.qrow]

theorem QRow.single_eq (i : Axis) (q : ℍ) :
    Finsupp.single i q = q • i.qrow := by simp [Axis.qrow, Finsupp.smul_single]

theorem QRow.sum_repr {s : Scope} {x : QRow} (h : x.support ⊆ s) :
    (∑ i ∈ s, x i • i.qrow) = x := by
  simp_rw [← QRow.single_eq]
  rw [← Finsupp.sum_of_support_subset x h Finsupp.single (by simp), Finsupp.sum_single]

theorem QRow.sum_support (x : QRow) :
    (∑ i ∈ x.support, x i • i.qrow) = x := QRow.sum_repr (le_refl _)

/-- Row substitution. -/
def QRow.map (A : Width) : QRow →ₗ[ℍ] QRow :=
  Finsupp.linearCombination ℍ (fun i => MarkRow.toQ (A.rf i))

@[simp] theorem QRow.map_qrow (A : Width) (i : Axis) :
    QRow.map A i.qrow = MarkRow.toQ (A.rf i) := by
  simp [QRow.map, Axis.qrow, Finsupp.linearCombination_single]

theorem QRow.map_apply_of_support (A : Width) {x : QRow} {s : Scope} (h : x.support ⊆ s)
    (j : Axis) :
    QRow.map A x j = ∑ i ∈ s, x i * Quaternion.ofComplex (A i j) := by
  calc
    _ = QRow.map A (∑ i ∈ s, x i • i.qrow) j := by rw [sum_repr h]
    _ = _ := by
      simp only [map_sum, map_smul, map_qrow, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, smul_eq_mul, MarkRow.toQ_apply, FMat.rf_apply]

theorem QRow.map_apply {A : Width} {s : Scope} (ha : A.Rows s) (x : QRow) (j : Axis) :
    QRow.map A x j = ∑ i ∈ s, x i * Quaternion.ofComplex (A i j) := by
  rw [map_apply_of_support A (Finset.subset_union_left (s₂ := s))]
  symm
  apply Finset.sum_subset Finset.subset_union_right
  intro i _ hi
  rw [ha hi, map_zero, mul_zero]

theorem MarkRow.toQ_vecMul (A : Width) (x : MarkRow) :
    MarkRow.toQ (FMat.vecMul x A) = QRow.map A x.toQ := by
  obtain ⟨s, hs⟩ := A.exists_rows
  refine Finsupp.ext fun j => ?_
  rw [toQ_apply, hs.vecMul_apply, QRow.map_apply hs]
  simp only [map_sum, map_mul, toQ_apply]

/-- Hermitian form laws. -/
structure QPairLaw (f : QRow → QRow → ℍ) : Prop where
  herm : ∀ x y, star (f x y) = f y x
  add_left : ∀ x y z, f (x + y) z = f x z + f y z
  smul_left : ∀ (q : ℍ) x y, f (q • x) y = q * f x y

theorem qstar_smul (c : ℝ) (x : ℍ) : star (c • x) = c • star x := by
  ext <;> simp

private def pairs : Submodule ℝ (QRow → QRow → ℍ) where
  carrier := {f | QPairLaw f}
  zero_mem' := ⟨fun _ _ => star_zero _, fun _ _ _ => (add_zero _).symm,
                 fun _ _ _ => (mul_zero _).symm⟩
  add_mem' := by
    intro f g (hf : QPairLaw f) (hg : QPairLaw g)
    exact {
      herm := fun x y => by simp only [Pi.add_apply, star_add, hf.herm, hg.herm]
      add_left := fun x y z => by
        simp only [Pi.add_apply]
        rw [hf.add_left, hg.add_left, add_add_add_comm]
      smul_left := fun q x y => by
        simp only [Pi.add_apply]
        rw [hf.smul_left, hg.smul_left, mul_add]
    }
  smul_mem' := by
    intro c f (hf : QPairLaw f)
    exact {
      herm := fun x y => by simp only [Pi.smul_apply, qstar_smul, hf.herm]
      add_left := fun x y z => by simp only [Pi.smul_apply, hf.add_left, smul_add]
      smul_left := fun q x y => by
        simp only [Pi.smul_apply]
        rw [hf.smul_left, mul_smul_comm]
    }

/-- Quaternion Hermitian forms. -/
def QPair : Type := pairs

namespace QPair

def toFun (f : QPair) : QRow → QRow → ℍ := f.val

instance : CoeFun QPair (fun _ => QRow → QRow → ℍ) := ⟨toFun⟩
@[no_expose] instance : AddCommGroup QPair := inferInstanceAs (AddCommGroup pairs)
@[no_expose] instance : Module ℝ QPair := inferInstanceAs (Module ℝ pairs)
instance : Inhabited QPair := ⟨0⟩

@[no_expose] instance : TopologicalSpace QPair := inferInstanceAs (TopologicalSpace pairs)
instance : T2Space QPair := inferInstanceAs (T2Space pairs)
instance : IsTopologicalAddGroup QPair := inferInstanceAs (IsTopologicalAddGroup pairs)
instance : ContinuousSMul ℝ QPair := inferInstanceAs (ContinuousSMul ℝ pairs)

theorem isEmbedding : Topology.IsEmbedding (fun f : QPair => f.toFun) := .subtypeVal

theorem continuous_apply (x y : QRow) : Continuous (fun f : QPair => f x y) :=
  (_root_.continuous_apply y).comp ((_root_.continuous_apply x).comp isEmbedding.continuous)

def mk (f : QRow → QRow → ℍ) (h : QPairLaw f) : QPair := ⟨f, h⟩

@[simp] theorem mk_apply {f : QRow → QRow → ℍ} (h : QPairLaw f) (x y : QRow) :
    mk f h x y = f x y := by rfl

theorem ext {f g : QPair} (h : ∀ x y, f x y = g x y) : f = g :=
  Subtype.ext (funext fun x => funext (h x))

variable (f g : QPair)

theorem law : QPairLaw f.toFun := f.property

@[simp] theorem zero_apply (x y : QRow) : (0 : QPair) x y = 0 := by rfl
@[simp] theorem add_apply (x y : QRow) : (f + g) x y = f x y + g x y := by rfl
@[simp] theorem neg_apply (x y : QRow) : (-f) x y = -f x y := by rfl
@[simp] theorem sub_apply (x y : QRow) : (f - g) x y = f x y - g x y := by rfl
@[simp] theorem smul_apply (r : ℝ) (x y : QRow) : (r • f) x y = r • f x y := by rfl

theorem herm (x y : QRow) : star (f x y) = f y x := f.law.herm x y

@[simp] theorem add_left (x y z : QRow) : f (x + y) z = f x z + f y z := f.law.add_left x y z

theorem smul_left (q : ℍ) (x y : QRow) : f (q • x) y = q * f x y :=
  f.law.smul_left q x y

@[simp] theorem add_right (x y z : QRow) : f x (y + z) = f x y + f x z := by
  rw [← f.herm, f.add_left, star_add, f.herm, f.herm]

theorem smul_right (q : ℍ) (x y : QRow) : f x (q • y) = f x y * star q := by
  rw [← f.herm, f.smul_left, star_mul, f.herm]

/-- Quaternion-linear map in first argument. -/
@[expose] def atRight (y : QRow) : QRow →ₗ[ℍ] ℍ where
  toFun x := f x y
  map_add' x x' := f.add_left x x' y
  map_smul' q x := f.smul_left q x y

theorem smul_left' (r : ℝ) (x y : QRow) : f (r • x) y = r • f x y :=
  (f.atRight y).map_smul_of_tower r x

theorem smul_right' (r : ℝ) (x y : QRow) : f x (r • y) = r • f x y := by
  rw [← f.herm, f.smul_left', qstar_smul, f.herm]

/-- Real-linear map in second argument. -/
@[expose] def atLeft (x : QRow) : QRow →ₗ[ℝ] ℍ where
  toFun y := f x y
  map_add' := f.add_right x
  map_smul' r y := f.smul_right' r x y

@[simp] theorem zero_left (x : QRow) : f 0 x = 0 := (f.atRight x).map_zero
@[simp] theorem zero_right (x : QRow) : f x 0 = 0 := (f.atLeft x).map_zero
@[simp] theorem neg_left (x y : QRow) : f (-x) y = -f x y := (f.atRight y).map_neg x
@[simp] theorem neg_right (x y : QRow) : f x (-y) = -f x y := (f.atLeft x).map_neg y

@[simp] theorem sub_left (x y z : QRow) : f (x-y) z = f x z - f y z := (f.atRight z).map_sub x y
@[simp] theorem sub_right (x y z : QRow) : f x (y-z) = f x y - f x z := (f.atLeft x).map_sub y z

theorem sum_left {ι : Type*} (s : Finset ι) (x : ι → QRow) (y : QRow) :
    f (∑ i ∈ s, x i) y = ∑ i ∈ s, f (x i) y := map_sum (f.atRight y) x s

theorem sum_right {ι : Type*} (s : Finset ι) (x : QRow) (y : ι → QRow) :
    f x (∑ i ∈ s, y i) = ∑ i ∈ s, f x (y i) := map_sum (f.atLeft x) y s

/-- Real diagonal. -/
@[expose] def diag (x : QRow) : ℝ := (f x x).re

theorem self_eq_diag (x : QRow) : f x x = (f.diag x : ℍ) :=
  Quaternion.star_eq_self.mp (f.herm x x)

/-- Matrix entry. -/
@[expose] def entry (i j : Axis) : ℍ := f i.qrow j.qrow

theorem apply_eq_sum {s t : Scope} {x y : QRow} (hx : x.support ⊆ s) (hy : y.support ⊆ t) :
    f x y = ∑ i ∈ s, ∑ j ∈ t, x i * (f.entry i j * star (y j)) := by
  conv_lhs => rw [← QRow.sum_repr hx, ← QRow.sum_repr hy]
  rw [sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_left, smul_right, entry]

theorem ext_entry_on {f g : QPair} {s t : Scope}
    (h : ∀ i ∈ s, ∀ j ∈ t, f.entry i j = g.entry i j)
    {x y : QRow} (hx : x.support ⊆ s) (hy : y.support ⊆ t) : f x y = g x y := by
  rw [f.apply_eq_sum hx hy, g.apply_eq_sum hx hy]
  refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
  rw [h i hi j hj]

@[ext] theorem ext_entry {f g : QPair} (h : ∀ i j, f.entry i j = g.entry i j) : f = g :=
  ext fun _ _ => ext_entry_on (fun i _ j _ => h i j) Finset.Subset.rfl Finset.Subset.rfl

/-- Nonnegative form. -/
@[expose] def Pos : Prop := ∀ x, 0 ≤ f.diag x

/-- Supported on the indicated scope. -/
@[expose] def On (s : Scope) : Prop := ∀ ⦃i⦄, i ∉ s → ∀ j, f.entry i j = 0

/-- Precomposition. -/
@[expose] def comp (L : QRow →ₗ[ℍ] QRow) : QPair :=
  mk (fun x y => f (L x) (L y)) {
    herm := fun _ _ => f.herm ..
    add_left := fun _ _ _ => by rw [map_add, add_left]
    smul_left := fun _ _ _ => by rw [map_smul, smul_left]
  }

@[simp] theorem comp_apply (L : QRow →ₗ[ℍ] QRow) (x y : QRow) :
    f.comp L x y = f (L x) (L y) := mk_apply ..

end QPair
end
end OAI.NumberTheory.BSD
