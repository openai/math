module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.GramBasic

/-!
# Elementary row exchange
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

open Matrix

variable {F m : Type} [Field F] [Fintype m]

omit [Fintype m] in
lemma Wide.row_ne {n : Type} {A : Matrix m n F} (h : Wide A) (i : m) :
    A i ≠ 0 :=
  h.li.ne_zero i

variable [DecidableEq m]

/-- Near-minimization of total row cost yields exchange inequalities. -/
lemma exists_exchange (P : (m → F) → Prop) (hP : ∀ i, P ((1 : Matrix m m F) i))
    (r : (m → F) → ℝ) (hr : ∀ y, P y → y ≠ 0 → 1 ≤ r y) :
    ∃ Z : Matrix m m F, Wide Z ∧ (∀ i, P (Z i)) ∧
      ∀ y, P y → ∀ i, (y ᵥ* Z⁻¹) i ≠ 0 → r (Z i) < 2 * r y := by
  let S : Set ℝ := (fun M : Matrix m m F ↦ ∑ i, r (M i)) ''
    {M | Wide M ∧ ∀ i, P (M i)}
  have hs : S.Nonempty := Set.Nonempty.image _ ⟨1, .one, hP⟩
  have hb : BddBelow S := by
    use 0
    rintro _ ⟨M, ⟨hw, h⟩, rfl⟩
    exact Finset.sum_nonneg (fun i _ ↦ zero_le_one.trans (hr _ (h i) (hw.row_ne i)))
  obtain ⟨_, ⟨Z, ⟨hw, hp⟩, rfl⟩, hz⟩ :=
    exists_lt_of_csInf_lt hs (show sInf S < sInf S + 1 by linarith)
  refine ⟨Z, hw, hp, fun y hy i hi ↦ ?_⟩
  let M := Z.updateRow i y
  have wi := hw.det_ne
  have wm : Wide M := by
    have he : (y ᵥ* Z⁻¹) ᵥ* Z = y := by
      rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr wi), vecMul_one]
    unfold M
    rw [Wide.square', ← he, vecMul_eq_sum _ Z, det_updateRow_sum, smul_eq_mul]
    exact mul_ne_zero hi wi
  have mi : M i = y := updateRow_self
  have mj : ∀ j, j ≠ i → M j = Z j := fun _ h ↦ updateRow_ne h
  have pm j : P (M j) := by
    rcases eq_or_ne j i with rfl|h
    · rwa [mi]
    · rw [mj _ h]; exact hp _
  have hm : sInf S ≤ ∑ j, r (M j) := csInf_le hb ⟨M, ⟨wm, pm⟩, rfl⟩
  have em : ∑ j ∈ Finset.univ.erase i, r (M j) = ∑ j ∈ Finset.univ.erase i, r (Z j) :=
    Finset.sum_congr rfl (fun _ hj ↦ congrArg r (mj _ (Finset.mem_erase.mp hj).1))
  have hy' := hr _ (pm i) (wm.row_ne i)
  dsimp only at hz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hz hm
  rw [em] at hm
  rw [mi] at hm hy'
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
