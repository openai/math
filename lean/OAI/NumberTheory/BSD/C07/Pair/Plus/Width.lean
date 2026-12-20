module

public import OAI.NumberTheory.BSD.AG.Widths.Add
public import OAI.NumberTheory.BSD.AG.Widths.Sq

/-!
# Diagonal width shorthand

For a finite scope `J`, the diagonal width `diagW d` given a rational
width function `d : J → ℚ`. For one axis `i`, write simply `i.w r`.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder
namespace OAI.NumberTheory.BSD

variable {J : Scope} {i : Axis} {W : Width}

def Axis.w (i : Axis) (r : ℚ) : Width := r • i.sq

def diagW (d : J → ℚ) : Width := ∑ i : J, i.val.w (d i)

namespace Axis

variable (i : Axis) (r s : ℚ)

@[simp] theorem w_zero : i.w 0 = 0 := zero_smul ℚ i.sq
@[simp] theorem w_one : i.w 1 = i.sq := one_smul _ _
theorem w_natCast (n : ℕ) : i.w n = n • i.sq := Nat.cast_smul_eq_nsmul ℚ n i.sq
theorem w_two : i.w 2 = 2 • i.sq := by simpa using i.w_natCast 2
theorem w_add : i.w (r+s) = i.w r + i.w s := add_smul r s i.sq
theorem w_sub : i.w (r-s) = i.w r - i.w s := sub_smul r s i.sq
theorem w_neg : i.w (-r) = -i.w r := neg_smul r i.sq
theorem w_mul : i.w (r*s) = r • i.w s := mul_smul ..

theorem w_apply (j k : Axis) : i.w r j k = if j = i ∧ k = i then (r : ℂ) else 0 := by
  rw [w, FMat.smul_apply, sq_apply, smul_ite]; simp [Rat.smul_def]

@[simp] theorem w_self : i.w r i i = r := by simp [w_apply]


theorem w_off {j k} (h : j ≠ k) : i.w r j k = 0 := by
  rw [w_apply, ite_eq_right (fun e => h (e.1.trans e.2.symm))]

theorem w_injective : Function.Injective i.w := by
  intro r s eq
  apply Rat.cast_injective (α := ℂ)
  rw [← w_self i, ← w_self i, eq]

end Axis

variable {r s : ℚ}

theorem RealMatrix.w : RealMatrix (i.w r) := by
  intro j k
  rw [Axis.w_apply]
  split <;> simp

theorem GoodWidth.w (hi : i.div) : GoodWidth (i.w r) where
  cross _ _ h := i.w_off _ (ne_of_apply_ne _ h)
  real _ _ _ := RealMatrix.w _ _
  herm := by
    ext1 j k
    rw [FMat.star_apply, Axis.w_apply, Axis.w_apply]
    simp only [and_comm]
    split <;> simp
  ordinary _ _ _ := i.w_off _
  rat j k := by rw [Axis.w_apply]; split <;> simp
  even j hj := by
    have : j ≠ i := by rintro rfl; simp [hj] at hi
    simp [Axis.w_apply, this]

theorem FMat.In.w (hi : i ∈ J) : (i.w r).In J := .smul (.sq hi) r

theorem GoodWidthIn.w (hi : i ∈ J) (hd : i.div) : GoodWidthIn J (i.w r) :=
  ⟨.w hd, .w hi⟩

variable (d e : J → ℚ)

@[simp] theorem diagW_zero : diagW (0 : J → ℚ) = 0 := by simp [diagW]
theorem diagW_add : diagW (d+e) = diagW d + diagW e := by
  simp [diagW, Axis.w_add, Finset.sum_add_distrib]
theorem diagW_sub : diagW (d-e) = diagW d - diagW e := by
  simp [diagW, Axis.w_sub, Finset.sum_sub_distrib]
theorem diagW_neg : diagW (-d) = -diagW d := by simp [diagW, Axis.w_neg]
theorem diagW_smul (r : ℚ) : diagW (r • d) = r • diagW d := by
  simp [diagW, Axis.w_mul, Finset.smul_sum]

theorem diagW_single (i : J) (q : ℚ) :
    diagW (Pi.single i q) = i.val.w q := by
  simp [diagW, Pi.single_apply, apply_ite]

theorem diagW_update (i : J) (q : ℚ) :
    diagW (Function.update d i q) = diagW d + i.val.w (q-d i) := by
  rw [← diagW_single, ← diagW_add]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem diagW_update_add (i : J) (q : ℚ) :
    diagW (Function.update d i (d i + q)) = diagW d + i.val.w q := by
  rw [diagW_update, add_sub_cancel_left]

theorem diagW_off {j k : Axis} (h : j ≠ k) : diagW d j k = 0 := by
  simp [diagW, fun (i : Axis) (q : ℚ) => i.w_off q h]

@[simp] theorem diagW_self (i : J) : diagW d i i = d i := by
  simp [diagW, Axis.w_apply]

theorem diagW_self' (hi : i ∈ J) : diagW d i i = d ⟨i,hi⟩ :=
  diagW_self _ ⟨i,hi⟩

theorem diagW_slice :
    (diagW d).slice J J = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext1 i j
  by_cases h : i = j
  · subst j; simp
  · simp [h, diagW_off d (mt Subtype.ext h)]

theorem diagW_det :
    (diagW d).det J = ∏ i, (d i : ℂ) := by
  rw [FMat.det_eq, diagW_slice, Matrix.det_diagonal]

theorem diagW_singleton (d : ({i} : Scope) → ℚ) :
    diagW d = i.w (d ⟨i,by simp⟩) := by
  unfold diagW
  rw [Fintype.sum_eq_single ⟨i,by simp⟩]
  exact fun j hj => (hj (Subsingleton.elim _ _)).elim

variable {d e}

theorem diagW_injective : Function.Injective (@diagW J) := by
  intro d e eq
  funext i
  apply Rat.cast_injective (α := ℂ)
  rw [← diagW_self, ← diagW_self, eq]

theorem RealMatrix.diagW : RealMatrix (diagW d) :=
  .sum (fun _ _ => .w)

theorem FMat.In.diagW : (diagW d).In J :=
  .sum (fun i _ => .w i.property)

theorem GoodWidthIn.diagW (h : AllDiv J) : GoodWidthIn J (diagW d) :=
  .sum (fun i _ => .w i.property (h i.property))

theorem eq_diagW (h : W.In J)
    (hoff : ∀ i j, i ≠ j → W i j = 0)
    (hdiag : ∀ i : J, W i i = d i) :
    W = BSD.diagW d := by
  refine h.ext FMat.In.diagW fun i hi j _ => ?_
  by_cases hij : i = j
  · subst j
    exact (hdiag ⟨i,hi⟩).trans (diagW_self' d hi).symm
  rw [hoff i j hij, diagW_off d hij]

theorem GoodWidthIn.exists_diagW (h : GoodWidthIn J W)
    (hoff : ∀ i j, i ≠ j → W i j = 0) :
    ∃ d : J → ℚ, W = BSD.diagW d := by
  have aux (i : J) : ∃ q : ℚ, W i i = q := by
    apply real_mem_QI (h.1.rat i i)
    exact Complex.conj_eq_iff_im.mp (show (star W) i i = _ by rw [h.1.herm])
  choose d hd using aux
  exact ⟨d, eq_diagW h.2 hoff hd⟩

theorem GoodWidthIn.exists_w (h : GoodWidthIn {i} W) :
    ∃ r, W = i.w r := by
  obtain ⟨d,rfl⟩ := h.exists_diagW (fun j k ne => by
    by_cases hj : j = i
    · subst j; exact h.2.2 (by simp [Ne.symm ne])
    exact h.2.1 (by simp [hj]))
  exact ⟨_, diagW_singleton d⟩

theorem diagW_pd : (diagW d).PD J ↔ ∀ i, 0 < d i := by
  have h : ((diagW d).slice J J).PosDef ↔ ∀ i, 0 < d i := by
    rw [diagW_slice, Matrix.posDef_diagonal_iff]
    simp [← Complex.ofReal_ratCast]
  exact ⟨fun hpd => h.mp hpd.slice, fun hp => ⟨.diagW, h.mpr hp⟩⟩

theorem diagW_nonneg : 0 ≤ diagW d ↔ ∀ i, 0 ≤ d i := by
  have hmat : (diagW d).mat = Matrix.diagonal (fun i => diagW d i i) := by
    ext1 i j
    rw [Matrix.diagonal_apply]
    split
    · subst j; rfl
    exact diagW_off d ‹_›
  rw [FMat.nonneg_iff, FMat.PSD, hmat, Matrix.posSemidef_diagonal_iff]
  have h (q : ℚ) : 0 ≤ (q : ℂ) ↔ 0 ≤ q := by
    simp [← Complex.ofReal_ratCast]
  constructor
  · intro g i
    apply (h _).mp
    rw [← diagW_self]
    exact g i
  · intro g i
    by_cases hi : i ∈ J
    · rw [diagW_self' _ hi, h]
      exact g _
    · rw [FMat.In.diagW.1 hi]

theorem diagW_le : diagW d ≤ diagW e ↔ d ≤ e := by
  rw [← sub_nonneg, ← diagW_sub, diagW_nonneg, Pi.le_def]
  simp

theorem DiagonalWidth.diagW (hd : AllDiv J) (h : ∀ i, 0 ≤ d i) :
    DiagonalWidth (diagW d) where
  toGoodWidth := (GoodWidthIn.diagW hd).1
  off _ _ := diagW_off d
  nonneg := diagW_nonneg.mpr h

theorem DiagonalWidth.exists_diagW (h : DiagonalWidth W) (hw : W.In J) :
    ∃ d : J → ℚ, (∀ i, 0 ≤ d i) ∧ W = BSD.diagW d := by
  obtain ⟨d,rfl⟩ := GoodWidthIn.exists_diagW ⟨h.toGoodWidth,hw⟩ (fun _ _ ne => h.off ne)
  exact ⟨d, diagW_nonneg.mp h.nonneg, rfl⟩

theorem unary_diagW (i : Axis) (q : ℚ) :
    diagW (fun _ : ({i} : Scope) => q) = i.w q := diagW_singleton _

theorem Axis.w_pd : (i.w r).PD {i} ↔ 0 < r := by
  rw [← unary_diagW, diagW_pd]
  simp

theorem Axis.w_nonneg : 0 ≤ i.w r ↔ 0 ≤ r := by
  rw [← unary_diagW, diagW_nonneg]
  simp

theorem Axis.w_le : i.w r ≤ i.w s ↔ r ≤ s := by
  rw [← sub_nonneg, ← w_sub, w_nonneg, sub_nonneg]

theorem diagW_one : diagW (1 : J → ℚ) = projW J := by
  refine (eq_diagW FMat.In.proj ?_ ?_).symm
  · intro i j ne
    simp [FMat.proj_apply, ne]
  · simp [FMat.proj_apply]

theorem diagW_const (J : Scope) (q : ℚ) : diagW (fun _ : J => q) = q • projW J := by
  rw [← diagW_one, ← diagW_smul]
  congr 1
  ext i
  simp

theorem diagW_pair {i j : Axis} (h : i ≠ j) (d : ({i,j} : Scope) → ℚ) :
    diagW d = i.w (d ⟨i, by simp⟩) + j.w (d ⟨j, by simp⟩) := by
  symm
  refine eq_diagW (FMat.In.add (.w (by simp)) (.w (by simp))) ?_ ?_
  · intro x y ne
    rw [FMat.add_apply, Axis.w_off _ _ ne, Axis.w_off _ _ ne, add_zero]
  · rintro ⟨x,hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    obtain rfl | rfl := hx <;> simp [Axis.w_apply, h, Ne.symm h]

end OAI.NumberTheory.BSD
