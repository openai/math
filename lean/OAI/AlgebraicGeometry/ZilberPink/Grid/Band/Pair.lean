module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Concatenate

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.ValuedLattice
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Band

variable [M : World] [Arith M] [MergeKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}
variable {i j : Ix} {J K L : Band}
variable {A : Wire}

section
variable (x : b.Obj (K.wire i)) (y : b.Obj (K.wire j))

def pair : b.Obj (K.wire (i.sum j)) := push (K.merge i j) (prod x y)

theorem pair_part : pair x y = pull (K.part i j) (prod x y) := by
  rw [← pull_push (part_bij K i j).inj (pair x y),pair,← push_comp,part_merge,push_id]

@[simp] theorem size_pair : size (pair x y) = size x + size y := by
  rw [pair,size_push_inj (merge_bij ..).inj,size_prod]

theorem pair_arr (f : Hom (K.wire (i.sum j)) A) (z : b.Obj A) :
    Arr f (pair x y) z ↔ Arr (f.comp (K.inl i j)) x z ∧ Arr (f.comp (K.inr i j)) y z := by
  simp only [pair,push_arr,prod_arr,Hom.comp_assoc,merge_inl,merge_inr]

theorem arr_pair (f : Hom A (K.wire (i.sum j))) (z : b.Obj A) :
    Arr f z (pair x y) ↔ Arr ((K.fst i j).comp f) z x ∧ Arr ((K.snd i j).comp f) z y := by
  simp only [pair_part,arr_pull,arr_prod,← Hom.comp_assoc,fst_part,snd_part]

theorem pair_le (z : b.Obj (K.wire (i.sum j))) :
    pair x y ≤ z ↔ Arr (K.inl i j) x z ∧ Arr (K.inr i j) y z := by rw [← arr_id]; simp [pair_arr]
theorem le_pair (z : b.Obj (K.wire (i.sum j))) :
    z ≤ pair x y ↔ Arr (K.fst i j) z x ∧ Arr (K.snd i j) z y := by rw [← arr_id]; simp [arr_pair]

theorem pair_eq_sup : pair x y = push (K.inl i j) x ⊔ push (K.inr i j) y := push_coprod ..
theorem pair_eq_inf : pair x y = pull (K.fst i j) x ⊓ pull (K.snd i j) y :=
  (pair_part x y).trans (pull_pair ..)

@[simp] theorem pull_inl_pair : pull (K.inl i j) (pair x y) = x := by
  simp [pair_part,← pull_comp]
@[simp] theorem push_fst_pair : push (K.fst i j) (pair x y) = x := by
  simp [pair,← push_comp]

theorem arr_inl_pair : Arr (K.inl i j) x (pair x y) := by simp [← le_pull]
theorem arr_fst_pair : Arr (K.fst i j) (pair x y) x := by simp [← push_le]

@[simp] theorem pull_inr_pair : pull (K.inr i j) (pair x y) = y := by
  simp [pair_part,← pull_comp]
@[simp] theorem push_snd_pair : push (K.snd i j) (pair x y) = y := by
  simp [pair,← push_comp]

theorem arr_inr_pair : Arr (K.inr i j) y (pair x y) := by simp [← le_pull]
theorem arr_snd_pair : Arr (K.snd i j) (pair x y) y := by simp [← push_le]

theorem restrict_pair : restrict J (pair x y) = pair (restrict J x) (restrict J y) :=
  le_antisymm ((le_pair ..).mpr ⟨(twines_fst ..).arr J (arr_fst_pair x y),
    (twines_snd ..).arr J (arr_snd_pair x y)⟩)
  ((pair_le ..).mpr ⟨(twines_inl ..).arr J (arr_inl_pair x y),
    (twines_inr ..).arr J (arr_inr_pair x y)⟩)

theorem push_band_inl : push (K.inl i j) x = pair x ⊥ := by simp [pair_eq_sup]
theorem push_band_inr : push (K.inr i j) y = pair ⊥ y := by simp [pair_eq_sup]
theorem pull_band_fst : pull (K.fst i j) x = pair x ⊤ := by simp [pair_eq_inf]
theorem pull_band_snd : pull (K.snd i j) y = pair ⊤ y := by simp [pair_eq_inf]

@[simp] theorem pair_bot : pair (⊥ : b.Obj (K.wire i)) (⊥ : b.Obj (K.wire j)) = ⊥ := by simp [pair]
@[simp] theorem pair_top : pair (⊤ : b.Obj (K.wire i)) (⊤ : b.Obj (K.wire j)) = ⊤ := by simp [pair_part]

variable (x' : b.Obj (K.wire i)) (y' : b.Obj (K.wire j))

theorem gap_pair : gap (pair x y) (pair x' y') = gap x x' + gap y y' := by
  rw [pair,pair,gap_push_inj (merge_bij ..).inj,gap_prod]

@[simp] theorem pair_le_pair : pair x y ≤ pair x' y' ↔ x ≤ x' ∧ y ≤ y' := by
  rw [pair_le]; simp [← le_pull]

theorem pair_sup : pair (x ⊔ x') (y ⊔ y') = pair x y ⊔ pair x' y' := by simp [pair,prod_sup,push_sup]
theorem pair_inf : pair (x ⊓ x') (y ⊓ y') = pair x y ⊓ pair x' y' := by simp [pair_part,prod_inf,pull_inf]

@[gcongr] theorem pair_mono (h : x ≤ x') (g : y ≤ y') : pair x y ≤ pair x' y' :=
  (pair_le_pair ..).mpr ⟨h,g⟩

end

end OAI.AlgebraicGeometry.ZilberPink.Grid.ValuedLattice
