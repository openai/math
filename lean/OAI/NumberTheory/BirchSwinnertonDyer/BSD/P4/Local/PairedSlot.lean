module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy

/-!
# Local slots on the lanes of a paired complex
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local

open P3.Paired
open _root_.CategoryTheory CategoryTheory Limits Category Subobject

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

structure PairedSlot [HasLimitsOfShape ℕᵒᵖ C] (p : Nat.Primes) (H : Pair C ℤ) where
  lane (i : ℤ) : Slot p (H.R i)

section
variable (H : Pair C ℤ)

/-- Basic differential of the pairing on the terms of H. -/
def refComplex : CochainComplex C ℤ :=
  (Blocks.basic H.R).complex (Blocks.basic_isDiff H.R)

def refD (i j : ℤ) : H.complex.X i ⟶ H.complex.X j := (refComplex H).d i j

def refBack (j i : ℤ) (e : i+1 = j) : H.complex.X j ⟶ H.complex.X i :=
  backward (fun _ => 𝟙 _) (show i = j - 1 by omega) (std H.R j) (std H.R i)

lemma refD_next (i : ℤ) :
    refD H i (i+1) = (Blocks.basic H.R).d (std H.R) i :=
  Blocks.complex_d ..

lemma refD_sq (i j k : ℤ) : refD H i j ≫ refD H j k = 0 :=
  (refComplex H).d_comp_d ..

lemma refD_shape (i j : ℤ) (h : i+1 ≠ j) : refD H i j = 0 :=
  (refComplex H).shape i j h

lemma ref_contracts (i j k : ℤ) (h : i+1 = j) (f : j+1 = k) :
    refD H j k ≫ refBack H k j f + refBack H j i h ≫ refD H i j = 𝟙 _ := by
  subst k j
  rw [refD_next, refD_next, refBack, refBack, Blocks.d, Blocks.d]
  rw [backward_formula]
  simp [off]; rfl

end

namespace PairedSlot

variable [HasLimitsOfShape ℕᵒᵖ C] {p : Nat.Primes} {H : Pair C ℤ} (A : PairedSlot p H)

abbrev U (r t : ℝ) (i : ℤ) := (A.lane i).U r t

def term (j : ℤ) : Slot p (H.complex.X j) :=
  (A.lane (j-1)).sum (A.lane j) (std H.R j)

lemma term_height (j : ℤ) :
    (A.term j).height = max (A.lane (j-1)).height (A.lane j).height := rfl

/-- Estimate on the perturbation. -/
def Takes (r s t u : ℝ) : Prop :=
  Pass (H.blocks - Blocks.basic H.R) (A.U r t) (A.U s u)

/-- After shifting cutoff by k, gain a factor 1000 in extra depth plus M. -/
def Gain (k M : ℝ) : Prop :=
  ∀ ⦃r s t u : ℝ⦄, 0 ≤ r → r+k ≤ s → 0 ≤ t → u ≤ 1000*t+M → A.Takes r s t u

lemma le {r s t u : ℝ} (rs : r ≤ s) (ut : u ≤ t) :
    A.U r t ≤ A.U s u :=
  fun i => (A.lane i).le rs ut

lemma refD_maps (r t : ℝ) (i j : ℤ) :
    MapsTo (refD H i j) ((A.term i).U r t) ((A.term j).U r t) := by
  by_cases e : i + 1 = j
  · subst j
    rw [refD_next]
    exact (Pass.basic (U := A.U r t) le_rfl).d ..
  · rw [refD_shape _ _ _ e]
    exact MapsTo.zero ..

lemma refBack_maps (r t : ℝ) (j i : ℤ) (e : i+1 = j) :
    MapsTo (refBack H j i e) ((A.term j).U r t) ((A.term i).U r t) := by
  have e' : i = j - 1 := by omega
  subst i
  refine ((std H.R j).mapsTo_mat _).mpr
    ⟨MapsTo.zero .., MapsTo.zero .., ?_, MapsTo.zero ..⟩
  rw [comp_id, eqToHom_refl]
  exact MapsTo.id _

lemma x_refD (n : ℕ) (i j : ℤ) :
    (A.term i).x n ≫ refD H i j = refD H i j ≫ (A.term j).x n := by
  by_cases e : i + 1 = j
  · subst j
    rw [refD_next]
    exact (Blocks.basic_inter (fun i => (A.lane i).x n)).d ..
  · rw [refD_shape _ _ _ e, comp_zero, zero_comp]

lemma x_refBack (n : ℕ) (j i : ℤ) (e : i+1 = j) :
    (A.term j).x n ≫ refBack H j i e = refBack H j i e ≫ (A.term i).x n := by
  have e' : i = j - 1 := by omega
  subst i
  rw [term, term, Slot.sum_x, Slot.sum_x, refBack, backward, BinSum.map_mat, BinSum.mat_map]
  simp

variable {A} {r s t u : ℝ}

lemma Takes.pass (h : A.Takes r s t u) :
    Pass (H.blocks - Blocks.basic H.R) (A.U r t) (A.U s u) := h

lemma Takes.d_sub (h : A.Takes r s t u) (i j : ℤ) :
    MapsTo (H.complex.d i j - refD H i j) ((A.term i).U r t) ((A.term j).U s u) := by
  by_cases e : i + 1 = j
  · subst j
    rw [refD_next, H.complex_d, ← Blocks.sub_d]
    exact h.pass.d ..
  · rw [refD_shape _ _ _ e, H.complex.shape _ _ e, sub_zero]
    exact MapsTo.zero ..

lemma Takes.unperturbed (h : A.Takes r s t u) (rs : r ≤ s) (ut : u ≤ t) :
    Pass H.blocks (A.U r t) (A.U s u) :=
  h.pass.of_sub_basic (A.le rs ut)

lemma Takes.d (h : A.Takes r s t u) (rs : r ≤ s) (ut : u ≤ t) (i j : ℤ) :
    MapsTo (H.complex.d i j) ((A.term i).U r t) ((A.term j).U s u) := by
  by_cases e : i + 1 = j
  · subst j
    rw [H.complex_d]
    exact (h.unperturbed rs ut).d ..
  · rw [H.complex.shape _ _ e]
    exact MapsTo.zero ..

end PairedSlot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local
