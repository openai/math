module

public import OAI.NumberTheory.BSD.C02.Slot
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Row
open Filter Topology

universe u
variable {I : Type u}

private theorem ext_exists (U : Ultrafilter I) :
    ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f U (𝓝 x) → g f = x := by
  let C : Submodule ℝ (I → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f U (𝓝 x)}
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      add_mem' := by rintro f g ⟨_, h⟩ ⟨_, k⟩; exact ⟨_, h.add k⟩
      smul_mem' := by rintro c f ⟨_, h⟩; exact ⟨_, h.const_mul c⟩ }
  let e : C →ₗ[ℝ] ℝ :=
    { toFun := fun f => limUnder U f.val
      map_add' := by
        rintro ⟨f, x, h⟩ ⟨g, y, k⟩
        change limUnder U (fun i => f i + g i) = limUnder U f + limUnder U g
        rw [h.limUnder_eq, k.limUnder_eq, (h.add k).limUnder_eq]
      map_smul' := by
        rintro c ⟨f, x, h⟩
        change limUnder U (fun i => c * f i) = c * limUnder U f
        rw [h.limUnder_eq, (h.const_mul c).limUnder_eq] }
  obtain ⟨g, he⟩ := e.exists_extend
  refine ⟨g, fun f x h => ?_⟩
  let cf : C := ⟨f, x, h⟩
  change (g ∘ₗ C.subtype) cf = x
  rw [he]
  exact h.limUnder_eq

private def extendL (U : Ultrafilter I) := (ext_exists U).choose

public section

variable (U : Ultrafilter I)

@[expose] def card (A : Row I) (i : I) : ℝ := (Fintype.card (A i) : ℝ)

@[expose] def Match (A B : Row I) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Tendsto (fun i => A.card i / B.card i) U (𝓝 r)

/-- Weight of any row. Use ratios for matched rows. -/
def wt (A : Row I) : ℝ := Real.exp (extendL U (fun i => Real.log (A.card i)))

/-- Relative proportion, as first block. -/
@[expose] def prop (A B : Row I) : ℝ := wt U A / wt U (A+B)

theorem card_pos (A : Row I) (i : I) : 0 < A.card i := Nat.cast_pos.mpr Fintype.card_pos
@[simp] theorem card_ne (A : Row I) (i : I) : A.card i ≠ 0 := (A.card_pos i).ne'

@[simp] theorem card_one (i : I) : card 1 i = 1 := by simp [card]

@[simp] theorem card_add (A B : Row I) (i : I) :
    card (A+B) i = A.card i + B.card i := by simp [card]

@[simp] theorem card_mul (A B : Row I) (i : I) :
    card (A*B) i = A.card i * B.card i := by simp [card]

theorem Iso.card_eq {A B : Row I} (e : Iso A B) (i : I) : A.card i = B.card i :=
  congrArg _ (Fintype.card_congr (e i))

theorem wt_pos (A : Row I) : 0 < wt U A := Real.exp_pos _
@[simp] theorem wt_ne (A : Row I) : wt U A ≠ 0 := (wt_pos U A).ne'

theorem prop_pos (A B : Row I) : 0 < prop U A B := div_pos (wt_pos ..) (wt_pos ..)
@[simp] theorem prop_ne (A B : Row I) : prop U A B ≠ 0 := (prop_pos U A B).ne'

@[simp] theorem wt_one : wt U 1 = 1 := by
  have e : (fun i : I => Real.log (card 1 i)) = 0 := by ext i; simp
  rw [wt, e, map_zero, Real.exp_zero]

@[simp] theorem wt_mul (A B : Row I) : wt U (A * B) = wt U A * wt U B := by
  have e : (fun i => Real.log (card (A * B) i)) =
      (fun i => Real.log (A.card i)) + (fun i => Real.log (B.card i)) := by
    ext i
    rw [card_mul, Real.log_mul (card_ne _ _) (card_ne _ _)]
    rfl
  rw [wt, e, map_add, Real.exp_add]
  rfl

variable {U} {A B C D : Row I}

theorem wt_ratio_eq {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun i => A.card i / B.card i) U (𝓝 r)) : wt U A / wt U B = r := by
  unfold wt
  rw [← Real.exp_sub, ← map_sub]
  have ht := h.log hr.ne'
  simp only [Real.log_div (card_ne _ _) (card_ne _ _)] at ht
  change Real.exp (extendL U (fun i => _ - _)) = r
  rw [show extendL U _ = Real.log r from (ext_exists U).choose_spec _ _ ht, Real.exp_log hr]

namespace Match

theorem tendsto (h : Match U A B) :
    Tendsto (fun i => A.card i / B.card i) U (𝓝 (wt U A / wt U B)) := by
  obtain ⟨r, hr, h⟩ := h
  rwa [wt_ratio_eq hr h]

@[refl, simp] theorem refl (A : Row I) : Match U A A := by
  refine ⟨1, one_pos, ?_⟩
  simp only [div_self (card_ne _ _)]
  exact tendsto_const_nhds

@[symm] theorem symm (h : Match U A B) : Match U B A := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨_, inv_pos.mpr hr, ?_⟩
  simpa only [inv_div] using h.inv₀ hr.ne'

theorem trans (h : Match U A B) (k : Match U B C) : Match U A C := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  refine ⟨_, mul_pos hr hs, ?_⟩
  simpa only [div_mul_div_cancel₀ (card_ne _ _)] using h.mul k

theorem mul (h : Match U A B) (k : Match U C D) : Match U (A*C) (B*D) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  refine ⟨_, mul_pos hr hs, ?_⟩
  simpa only [card_mul, div_mul_div_comm] using h.mul k

theorem mul_left (h : Match U A B) (C : Row I) : Match U (C*A) (C*B) := (refl _).mul h

theorem mul_right (h : Match U A B) (C : Row I) : Match U (A*C) (B*C) := h.mul (refl _)

theorem add (h : Match U A C) (k : Match U B C) : Match U (A+B) C := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨_, add_pos hr hs, by simpa [add_div] using h.add k⟩

theorem left (h : Match U A B) : Match U A (A+B) := ((refl _).add h.symm).symm

theorem right (h : Match U A B) : Match U B (A+B) := (h.add (refl _)).symm

theorem tendsto_prop (h : Match U A B) :
    Tendsto (fun i => A.card i / card (A+B) i) U (𝓝 (prop U A B)) := h.left.tendsto

theorem wt_add (h : Match U A B) : wt U (A+B) = wt U A + wt U B := by
  have k : Match U B B := refl _
  apply (div_left_inj' (wt_ne U B)).mp
  rw [add_div]
  exact tendsto_nhds_unique h.right.symm.tendsto
    (by simpa only [card_add, add_div] using h.tendsto.add k.tendsto)

end Match

theorem wt_eq_of_card (h : ∀ᶠ i in U, A.card i = B.card i) : wt U A = wt U B :=
  (div_eq_one_iff_eq (wt_ne _ _)).mp (wt_ratio_eq one_pos
    (tendsto_const_nhds.congr' (h.mono fun i e => by simp [e])))

theorem match_of_card (h : ∀ᶠ i in U, A.card i = B.card i) : Match U A B :=
  ⟨_, one_pos, tendsto_const_nhds.congr' (h.mono fun i e => by simp [e])⟩

theorem Iso.matches (e : Iso A B) : Match U A B :=
  match_of_card (Eventually.of_forall e.card_eq)

theorem Iso.wt_eq (e : Iso A B) (U : Ultrafilter I) : wt U A = wt U B :=
  wt_eq_of_card (Eventually.of_forall e.card_eq)

variable (U)

theorem wt_add_comm (A B : Row I) : wt U (A+B) = wt U (B+A) :=
  (sumComm A B).wt_eq U

theorem prop_swap (A B : Row I) : prop U B A = wt U B / wt U (A+B) := by
  rw [prop, wt_add_comm]

@[simp] theorem prop_self (A : Row I) : prop U A A = 1/2 := by
  rw [prop, (Match.refl _).wt_add, ← two_mul]
  exact div_mul_eq_div_div_swap _ _ _ |>.trans (by simp)

@[simp] theorem prop_mul_left (A B C : Row I) : prop U (C*A) (C*B) = prop U A B := by
  rw [prop, prop, ← (prodSum C A B).wt_eq, wt_mul, wt_mul]
  exact mul_div_mul_left _ _ (wt_ne _ _)

@[simp] theorem prop_mul_right (A B C : Row I) : prop U (A*C) (B*C) = prop U A B := by
  rw [prop, prop, ← (sumProd A B C).wt_eq, wt_mul, wt_mul]
  exact mul_div_mul_right _ _ (wt_ne _ _)

variable {U}

theorem Match.prop_add (h : Match U A B) : prop U A B + prop U B A = 1 := by
  rw [prop_swap U A B, prop, ← add_div, ← h.wt_add, div_self (wt_ne _ _)]

theorem Match.one_sub_prop (h : Match U A B) : 1 - prop U A B = prop U B A := by
  rw [← h.prop_add, add_sub_cancel_left]

theorem Match.prop_lt_one (h : Match U A B) : prop U A B < 1 := by
  rw [← h.prop_add]; exact lt_add_of_pos_right _ (prop_pos ..)

/-- Switching weight conventions. -/
theorem prop_eq_iff {x y z : ℝ} :
    z = prop U A B * x + prop U B A * y ↔
      wt U (A+B) * z = wt U A * x + wt U B * y := by
  rw [prop_swap U A B, prop, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    eq_div_iff (wt_ne _ _), mul_comm z]

theorem prop_le_iff {x y z : ℝ} :
    prop U A B * x + prop U B A * y ≤ z ↔
      wt U A * x + wt U B * y ≤ wt U (A+B) * z := by
  rw [prop_swap U A B, prop, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_le_iff₀ (wt_pos _ _), mul_comm z]

theorem le_prop_iff {x y z : ℝ} :
    z ≤ prop U A B * x + prop U B A * y ↔
      wt U (A+B) * z ≤ wt U A * x + wt U B * y := by
  rw [prop_swap U A B, prop, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    le_div_iff₀ (wt_pos _ _), mul_comm z]

/-- Constant row. -/
@[simp] theorem wt_const (U : Ultrafilter I) (X : Slot) :
    wt U (fun _ => X) = Fintype.card X := by
  rw [← div_one (wt U _), ← wt_one U]
  exact wt_ratio_eq (Nat.cast_pos.mpr Fintype.card_pos)
    (by simp [card])

theorem Match.const (X Y : Slot) : Match U (fun _ => X) (fun _ => Y) :=
  ⟨_, div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos),
    tendsto_const_nhds⟩

end
end OAI.NumberTheory.BSD.C02.Row
