module

public import OAI.NumberTheory.Langlands.DG.Raw
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.BigOperators

/-!
# Explicit shifts and cones
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.tw

open CategoryTheory.Langlands

universe u

variable {D : DGCat.{u}}

@[instance_reducible] def Frame.sh (X : Frame D) (n : ℤ) : Frame D :=
  { X with shift := fun i => X.shift i + n }

variable (A B : Object D)

@[instance_reducible] def sh (n : ℤ) : Object D where
  toFrame := A.toFrame.sh n
  δ i j := sign n • A.δ i j
  good := by
    obtain ⟨d,h,l,t⟩ := good_iff.mp A.good
    rw [good_iff]
    simp only [Frame.sh]
    refine ⟨fun i j => ?_, fun i j => ?_, l, fun i j e => ?_⟩
    · rw [show _ + _ - _ = 1 + A.shift j - A.shift i by omega]
      exact (d _ _).smul _
    · simpa only [sign_add, map_smul, LinearMap.smul_apply, smul_smul, mul_assoc,
        sign_sq, mul_one, one_smul] using h i j
    · rw [t i j e, smul_zero]

theorem sh_deg (n) :
    @MDeg _ A.toFrame (sh A n).toFrame (-n) (ident A.toFrame) ∧
      @MDeg _ (sh A n).toFrame A.toFrame n (ident A.toFrame) := by
  constructor
  · intro i j
    simp only [sh, Frame.sh]
    rw [show _ + _ - _ = 0 + A.shift j - A.shift i by omega]
    exact MDeg.ident A.toFrame i j
  · intro i j
    simp only [sh, Frame.sh]
    rw [show _ + _ - _ = 0 + A.shift j - A.shift i by omega]
    exact MDeg.ident A.toFrame i j

theorem sh_diff (n) : diff A (sh A n) (-n) (ident A.toFrame) = 0 := by
  apply sub_eq_zero.mpr
  have h : @baseD _ A.toFrame (sh A n).toFrame (ident A.toFrame) = 0 := by
    funext i j
    have h0 : (D.hom _ _).d (ident A.toFrame i j) = 0 := by
      by_cases e : i = j
      · subst j; rw [ident_diag, D.d_id]
      · rw [ident_off _ e, map_zero]
    rw [baseD_entry]; exact (congrArg (_ • ·) h0).trans (smul_zero _)
  rw [h, zero_add, sign_neg]
  change mul (sign n • A.δ) (ident A.toFrame) = sign n • mul (ident A.toFrame) A.δ
  rw [mul_ident, ident_mul]

@[instance_reducible] def coneFrame : Frame D where
  idx := .sum A.idx B.idx
  term := Sum.elim A.term B.term
  shift := Sum.elim (fun i => A.shift i + 1) B.shift

def coneδ (f : Arr A B) : Mat (coneFrame A B) (coneFrame A B)
  | .inl i, .inl j => -A.δ i j
  | .inl i, .inr j => f i j
  | .inr _, .inl _ => 0
  | .inr i, .inr j => B.δ i j

private theorem bounded (ι : Type) [Finite ι] (l : ι → ℤ) :
    ∃ n : ℤ, ∀ i, l i ≤ n := by
  obtain ⟨n, h⟩ := (Set.finite_range l).bddAbove
  exact ⟨n, fun i => h ⟨i, rfl⟩⟩

private theorem cone_tri (f : Arr A B) :
    ∃ level : (coneFrame A B).idx → ℤ, ∀ i j, level i ≤ level j → coneδ A B f i j = 0 := by
  obtain ⟨x,p⟩ := A.good.tri
  obtain ⟨y,q⟩ := B.good.tri
  obtain ⟨a,ha⟩ := bounded _ (fun i => -x i)
  obtain ⟨b,hb⟩ := bounded _ y
  refine ⟨Sum.elim (fun i => x i + (a+b+1)) y, ?_⟩
  rintro (i|i) (j|j) e
  · exact neg_eq_zero.mpr (p _ _ (le_of_add_le_add_right e))
  · change _ + _ ≤ y j at e
    have := ha i; have := hb j; omega
  · rfl
  · exact q _ _ e

/-- Characterization used in both directions: cones and detected triangle. -/
theorem good_cone_iff (f : Arr A B) : Good (coneδ A B f) ↔ Closed A B f := by
  rw [good_iff, and_iff_left (cone_tri A B f)]
  refine and_congr ?_ ?_
  · constructor
    · intro H i j
      have := H (.inl i) (.inr j)
      simp only [coneFrame, Sum.elim_inl, Sum.elim_inr] at this
      rw [show 0 + _ - _ = 1 + B.shift j - (A.shift i + 1) by omega]
      exact this
    · intro H
      rintro (i|i) (j|j)
      · simp only [coneFrame, Sum.elim_inl]
        rw [show _ + _ - _ = 1 + A.shift j - A.shift i by omega]
        exact (A.good.deg i j).neg
      · simp only [coneFrame, Sum.elim_inl, Sum.elim_inr]
        rw [show _ + _ - _ = 0 + B.shift j - A.shift i by omega]
        exact H _ _
      · exact Deg.zero _ _
      · exact B.good.deg _ _
  · rw [funext_iff]
    simp only [funext_iff, coneFrame, Fidx.el, Fintype.sum_sum_type]
    simp only [Sum.forall, Pi.add_apply, mul, baseD_entry]
    unfold coneδ
    delta coneFrame Sum.elim
    dsimp +instances only [Fidx.el]
    have perm {R : Type} [AddCommGroup R] (x y z : R) :
        x + (-y + z) = 0 ↔ x + z = y := by
      rw [add_comm (-y), ← add_assoc, ← sub_eq_add_neg, sub_eq_zero]
    simp only [map_neg, map_zero, LinearMap.neg_apply, LinearMap.zero_apply, neg_neg,
      smul_zero, Finset.sum_const_zero, add_zero, zero_add, sign_add, sign_one, mul_neg_one,
      neg_smul, smul_neg, Finset.sum_neg_distrib, perm, forall_and]
    rw [and_iff_left, and_iff_right]
    · exact (good_iff.mp A.good).2.1
    · exact ⟨fun _ _ => trivial, (good_iff.mp B.good).2.1⟩

@[instance_reducible] def cone (f : Arr A B) (h : Closed A B f) : Object D :=
  ⟨_, _, (good_cone_iff A B f).mpr h⟩

def coneI : Mat B.toFrame (coneFrame A B)
  | _, .inl _ => 0
  | i, .inr j => ident B.toFrame i j
def coneJ : Mat A.toFrame (coneFrame A B)
  | i, .inl j => ident A.toFrame i j
  | _, .inr _ => 0
def coneP : Mat (coneFrame A B) B.toFrame
  | .inl _, _ => 0
  | .inr i, j => ident B.toFrame i j
def coneQ : Mat (coneFrame A B) A.toFrame
  | .inl i, j => ident A.toFrame i j
  | .inr _, _ => 0

theorem cone_deg :
    MDeg 0 (coneI A B) ∧ MDeg (-1) (coneJ A B) ∧
    MDeg 0 (coneP A B) ∧ MDeg 1 (coneQ A B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro i (j|j)
    · exact Deg.zero _ _
    · exact MDeg.ident B.toFrame i j
  · rintro i (j|j)
    · exact (sh_deg A 1).1 i j
    · exact Deg.zero _ _
  · rintro (i|i) j
    · exact Deg.zero _ _
    · exact MDeg.ident B.toFrame i j
  · rintro (i|i) j
    · exact (sh_deg A 1).2 i j
    · exact Deg.zero _ _

theorem apply_ident (X : Frame D) {Y : D.Obj} (i)
    (f : ∀ j, D.hom (X.term j) Y) :
    ∑ j, D.comp (f j) (ident X i j) = f i := by
  rw [Finset.sum_eq_single i, ident_diag, D.comp_id]
  · intro j _ h; rw [ident_off _ h.symm, map_zero]
  · simp

theorem ident_apply (Y : Frame D) {X : D.Obj} (i)
    (f : ∀ j, D.hom X (Y.term j)) :
    ∑ j, D.comp (ident Y j i) (f j) = f i := by
  rw [Finset.sum_eq_single i, ident_diag, D.id_comp]
  · intro j _ h; rw [ident_off _ h, map_zero]; rfl
  · simp

theorem diff_ident (X : Frame D) (i j) :
    (D.hom _ _).d (ident X i j) = 0 := by
  by_cases h : i = j
  · subst i; rw [ident_diag, D.d_id]
  · rw [ident_off _ h, map_zero]

theorem cone_cross :
    mul (coneP A B) (coneI A B) = ident B.toFrame ∧
    mul (coneQ A B) (coneJ A B) = ident A.toFrame ∧
    mul (coneP A B) (coneJ A B) = 0 ∧ mul (coneQ A B) (coneI A B) = 0 := by
  simp only [funext_iff, mul, coneFrame, Fidx.el, Fintype.sum_sum_type, Pi.zero_apply,
    coneP, coneI, coneJ, coneQ]
  delta coneFrame Sum.elim
  dsimp +instances only [Fidx.el]
  simp only [map_zero, LinearMap.zero_apply, Finset.sum_const_zero, add_zero, zero_add,
    apply_ident, implies_true, and_self]

theorem cone_d (f : Arr A B) :
    baseD (coneI A B) + mul (coneδ A B f) (coneI A B) = mul (coneI A B) B.δ ∧
    baseD (coneJ A B) + mul (coneδ A B f) (coneJ A B) + mul (coneJ A B) A.δ =
      mul (coneI A B) f := by
  simp only [funext_iff, Pi.add_apply, baseD_entry, mul, coneFrame, Fidx.el,
    Sum.forall, Fintype.sum_sum_type, coneI, coneJ, coneδ]
  delta coneFrame Sum.elim
  dsimp +instances only [Fidx.el]
  simp only [apply_ident, ident_apply, diff_ident, map_zero, LinearMap.zero_apply, smul_zero,
    Finset.sum_const_zero, add_zero, zero_add, neg_add_cancel, implies_true, and_self]

theorem cone_total :
    mul (coneI A B) (coneP A B) + mul (coneJ A B) (coneQ A B) = ident (coneFrame A B) := by
  funext i j
  by_cases h : i = j
  · subst i; rw [ident_diag]
    cases j <;> simp only [Pi.add_apply, mul, coneI, coneJ, coneP, coneQ] <;>
      delta coneFrame Sum.elim <;> dsimp +instances only [Fidx.el] <;>
      simp [apply_ident]
  · rw [ident_off _ h]
    cases i <;> cases j <;> simp only [Pi.add_apply, mul, coneI, coneJ, coneP, coneQ] <;>
      delta coneFrame Sum.elim <;> dsimp +instances only [Fidx.el] <;>
      simp [apply_ident]
    · exact ident_off _ (fun e => h (congrArg _ e))
    · exact ident_off _ (fun e => h (congrArg _ e))

end OAI.NumberTheory.Langlands.DG.tw
