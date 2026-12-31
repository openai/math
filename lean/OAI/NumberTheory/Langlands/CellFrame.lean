module

public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.SupIndep
import Mathlib.Data.Fintype.Powerset

/-! # Cell frames

A bounded lattice homomorphism from sets into a lattice.
Used for indexing a direct-sum decomposition. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Set

variable (L : Type*) [Lattice L] [BoundedOrder L]

/-- Choice of direct decomposition indexed by cells. Intended primarily
for finite cell types. -/
structure CellFrame (ι : Type*) extends BoundedLatticeHom (Set ι) L

namespace CellFrame

variable {L} {ι κ ρ : Type*}

instance : FunLike (CellFrame L ι) (Set ι) L where
  coe A := A.toFun
  coe_injective := by
    rintro ⟨⟩ ⟨⟩ h
    congr
    exact DFunLike.coe_injective h

instance : BoundedLatticeHomClass (CellFrame L ι) (Set ι) L where
  map_sup A := A.map_sup'
  map_inf A := A.map_inf'
  map_top A := A.map_top'
  map_bot A := A.map_bot'

variable (A : CellFrame L ι)

@[ext] theorem ext {A B : CellFrame L ι} (h : ∀ s, A s = B s) : A = B := DFunLike.ext _ _ h

@[simp] theorem coe_toBoundedLatticeHom : ⇑A.toBoundedLatticeHom = A := rfl

@[simp] theorem empty : A ∅ = ⊥ := map_bot A
@[simp] theorem univ : A univ = ⊤ := map_top A

theorem union (s t) : A (s ∪ t) = A s ⊔ A t := map_sup _ _ _
theorem inter (s t) : A (s ∩ t) = A s ⊓ A t := map_inf _ _ _

theorem mono : Monotone A := OrderHomClass.monotone _

/-- Summand at a single cell. -/
def cell (i : ι) : L := A {i}

theorem cell_le {i} {s} (h : i ∈ s) : A.cell i ≤ A s :=
  A.mono (singleton_subset_iff.mpr h)

theorem sup_cell (s : Finset ι) : s.sup A.cell = A s := by
  change s.sup (⇑A ∘ fun i => {i}) = _
  rw [← map_finset_sup, Finset.sup_eq_iSup]
  congr
  ext
  simp

theorem full [Fintype ι] : Finset.univ.sup A.cell = ⊤ := by simp [sup_cell]

theorem indep (s : Finset ι) : s.SupIndep A.cell := by
  intro t _ i _ h
  rw [sup_cell, disjoint_iff, cell, ← inter]
  have : ({i} : Set ι) ∩ t = ∅ := by ext; simp; rintro rfl; exact h
  rw [this, empty]

theorem ext_cell [Finite ι] {A B : CellFrame L ι} (h : ∀ i, A.cell i = B.cell i) :
    A = B := by
  refine ext fun s => ?_
  rw [← (finite_univ.subset (subset_univ s)).coe_toFinset, ← sup_cell, ← sup_cell, funext h]

/-- Pushforward along a map on cells (grouping summands). -/
def push (f : ι → κ) : CellFrame L κ where
  toFun s := A (f ⁻¹' s)
  map_sup' _ _ := map_sup _ _ _
  map_inf' _ _ := map_inf _ _ _
  map_bot' := map_bot A
  map_top' := map_top A

@[simp] theorem push_apply (f : ι → κ) (s) : A.push f s = A (f ⁻¹' s) := rfl

@[simp] theorem push_id : A.push id = A := rfl

theorem push_push (f : ι → κ) (g : κ → ρ) :
    (A.push f).push g = A.push (g ∘ f) := rfl

theorem cell_le_push (f : ι → κ) (i : ι) : A.cell i ≤ (A.push f).cell (f i) :=
  cell_le A (s := f ⁻¹' {f i}) rfl

/-- Criterion for a cell map to give a refinement. -/
theorem push_unique [IsModularLattice L] [Finite ι] (f : ι → κ) (B : CellFrame L κ)
    (h : ∀ i, A.cell i ≤ B.cell (f i)) : A.push f = B := by
  -- in modular lattice only, via complements cancellation
  have m (s : Set κ) : A.push f s ≤ B s := by
    rw [push_apply, ← (finite_univ.subset (subset_univ (f ⁻¹' s))).coe_toFinset, ← sup_cell]
    exact Finset.sup_le fun i hi => (h i).trans (B.cell_le (by simpa using hi))
  refine ext fun s => ?_
  have e : A.push f sᶜ ⊓ B s = ⊥ := by
    refine bot_unique <| (inf_le_inf_right _ (m sᶜ)).trans ?_
    rw [← inter, compl_inter_self, empty]
  simpa only [← union, union_compl_self, univ, top_inf_eq, e, sup_bot_eq] using
    (sup_inf_assoc_of_le (m s) (y := A.push f sᶜ)).symm

variable {L' : Type*} [Lattice L'] [BoundedOrder L']
variable {F : Type*} [FunLike F L L'] [BoundedLatticeHomClass F L L']

/-- Postcompose with a lattice homomorphism. -/
def map (f : F) : CellFrame L' ι where
  toFun s := f (A s)
  map_sup' s t := by simp only [map_sup]
  map_inf' s t := by simp only [map_inf]
  map_bot' := by simp only [map_bot]
  map_top' := by simp only [map_top]

@[simp] theorem map_apply (f : F) (s) : A.map f s = f (A s) := rfl
@[simp] theorem map_cell (f : F) (i) : (A.map f).cell i = f (A.cell i) := rfl

theorem map_push (f : F) (g : ι → κ) :
    (A.push g).map f = (A.map f).push g := rfl

end CellFrame
end OAI.NumberTheory.Langlands
