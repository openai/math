module

public import OAI.NumberTheory.Langlands.Transverse.Rank
public import OAI.CategoryTheory.Langlands.Slicing.Score

/-!
# Finite selector
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open MeasureTheory Set Filter Topology
open scoped NumberTheory.Langlands.Ac

set_option autoImplicit false

open NumberTheory.Langlands.Transverse

open scoped Classical

lemma onTape {g : Grid} {s : Set g.Cell} {r x y : ℝ}
    (h : Sharp s.toFinset r x y) : OnTape r g s x y := by
  unfold OnTape defect Grid.fraction
  rw [Set.ncard_eq_toFinset_card']
  refine ⟨h.1, h.2.trans ((half_le_self (Real.sqrt_nonneg _)).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))))⟩
  nlinarith [sq_nonneg (x/r - 1/2)]

namespace Selector

open NumberTheory.Langlands

variable {B : Ac.{0}} [Tensor B] {X : B}

variable {m : ℕ} (p : Splinter X m)

def read (i : Fin m) : Mor (X ⊗ₒ p.C) p.S :=
  p.split.hom ≫ₐ bipro.proj _ i

lemma ext_read {Y : B} {f g : Mor Y (X ⊗ₒ p.C)}
    (h : ∀ i, f ≫ₐ read p i = g ≫ₐ read p i) :
    f = g := by
  have e : f ≫ₐ p.split.hom = g ≫ₐ p.split.hom := bipro.ext_in fun i => by
    rw [Mor.seq_assoc, Mor.seq_assoc]; exact h i
  simpa using congrArg (· ≫ₐ p.split.inv) e

variable (I : Finset (Fin m))

lemma row_proj (i : I) : p.row I ≫ₐ bipro.proj _ i = read p i := by
  rw [Splinter.row, Mor.seq_assoc, bipro.lift_proj, read]

def back : Mor (bipro (fun _ : I => p.S)) (X ⊗ₒ p.C) :=
  bipro.lift (fun i => if h : i ∈ I then bipro.proj _ ⟨i,h⟩ else 0) ≫ₐ p.split.inv

lemma back_read (i : Fin m) :
    back p I ≫ₐ read p i = if h : i ∈ I then bipro.proj _ ⟨i,h⟩ else 0 := by
  rw [back, read, Mor.seq_assoc, IsoA.inv_hom_seq, bipro.lift_proj]

lemma back_row : back p I ≫ₐ p.row I = aid _ := by
  apply bipro.ext_in
  intro i
  rw [Mor.seq_assoc, row_proj, back_read, dite_eq_left i.prop, Mor.aid_seq]

lemma back_monic {G : Ac.{0}} [Abel G] (F : AF B G) : (F.map (back p I)).Monic := by
  apply Mor.Monic.of_seq (g := F.map (p.row I))
  rw [← AF.map_seq, back_row, AF.map_aid]
  exact (IsoA.refl _).hom_monic

def select (s : Set (Fin m)) : Mor (X ⊗ₒ p.C) (X ⊗ₒ p.C) :=
  p.row s.toFinset ≫ₐ back p s.toFinset

lemma select_read (s : Set (Fin m)) (i) :
    select p s ≫ₐ read p i = if i ∈ s then read p i else 0 := by
  rw [select, Mor.seq_assoc, back_read]
  split
  · rename_i h
    rw [row_proj, ite_eq_left (mem_toFinset.mp h)]
  · rename_i h
    rw [Mor.seq_zero, ite_eq_right (mt mem_toFinset.mpr h)]

lemma select_top : select p ⊤ = aid _ :=
  ext_read p fun i => by simp [select_read]

lemma select_compl (s) : select p sᶜ = aid _ - select p s :=
  ext_read p fun i => by
    by_cases k : i ∈ s <;> simp [select_read, k, Mor.sub_seq]

lemma select_inf (s t) : select p (s ⊓ t) = select p s ≫ₐ select p t :=
  ext_read p fun i => by
    by_cases k : i ∈ t <;> simp [select_read, k]

end Selector

end OAI.CategoryTheory.Langlands.Slicing
