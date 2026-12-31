module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreTests
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Kit

/-!
# Counting echo lifts of sites

A list includes also tiny sites. Its length is bounded by slot count times a factor
depending only on log-window length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl

def rung (d : Kit) (i : ℕ) (a : ℝ) : ℝ :=
  (a - ell (d.v i).x) / (d.period * Real.log 2)

def onDeck (d : Kit) (a c : ℝ) : Finset Lift :=
  d.slots.biUnion fun i =>
    (Finset.Icc ⌈d.rung i a⌉ ⌊d.rung i c⌋).image (Prod.mk i)

variable {d : Kit} {a c : ℝ}

lemma mem_onDeck (hp : 0 < d.period) (hv : ∀ i ∈ d.slots, (d.v i).x ≠ 0) {j} :
    j ∈ d.onDeck a c ↔ d.has j ∧ ell (d.vertex j).x ∈ Set.Icc a c := by
  rcases j with ⟨i,l⟩
  simp only [onDeck, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq, exists_eq_right_right,
    has]
  apply and_congr_right
  intro hi
  change _ ↔ ell (dy (l * d.period) (d.v i).x) ∈ _
  rw [ell_dy (hv i hi), Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h : 0 < d.period * Real.log 2 := by positivity
  rw [rung, rung, div_le_iff₀ h, le_div_iff₀ h, shift, Set.mem_Icc]
  push_cast
  exact and_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)

private lemma count {s t : ℝ} (h : s ≤ t) :
    ((Finset.Icc ⌈s⌉ ⌊t⌋).card : ℝ) ≤ t - s + 1 := by
  by_cases e : ⌈s⌉ ≤ ⌊t⌋
  · have H : ((Finset.Icc ⌈s⌉ ⌊t⌋).card : ℝ) = ⌊t⌋ + 1 - ⌈s⌉ := by
      exact_mod_cast Int.card_Icc_of_le _ _ (e.trans (by omega))
    linarith [Int.le_ceil s, Int.floor_le t]
  · rw [Finset.Icc_eq_empty e, Finset.card_empty, Nat.cast_zero]
    linarith

lemma card_onDeck (hp : 0 < d.period) (hac : a ≤ c) :
    ((d.onDeck a c).card : ℝ) ≤ (2 * (c-a) + 1) * d.slots.card := by
  unfold onDeck
  apply (Nat.cast_le (α := ℝ) |>.mpr Finset.card_biUnion_le).trans
  rw [Nat.cast_sum, mul_comm _ (d.slots.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  have hp' : (1:ℝ) ≤ d.period := by exact_mod_cast hp
  have h : (1:ℝ) / 2 ≤ d.period * Real.log 2 := by
    apply (le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) hp').trans'
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₀ : 0 < d.period * Real.log 2 := (by norm_num : (0:ℝ) < 1/2).trans_le h
  apply (Nat.cast_le.mpr Finset.card_image_le).trans
  refine (count (div_le_div_of_nonneg_right (sub_le_sub_right hac _) h₀.le)).trans ?_
  rw [← sub_div, sub_sub_sub_cancel_right]
  gcongr
  rw [div_le_iff₀ h₀]
  nlinarith

lemma sparse_of_slots {B₀ b : ℝ} (hp : 0 < d.period) (hv : ∀ i ∈ d.slots, (d.v i).x ≠ 0)
    (h : 3 * (d.slots.card : ℝ) ≤ B₀ / b) : d.Sparse B₀ b := by
  intro a s hs
  have e : s ⊆ d.onDeck a (a+1) := fun _ hi => (mem_onDeck hp hv).mpr (hs _ hi)
  apply (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card e)).trans
  apply (card_onDeck hp (by linarith)).trans
  linarith

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Kit
