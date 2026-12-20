module
public import OAI.NumberTheory.HeckeWeil.G.SplitCharge
public import OAI.NumberTheory.HeckeWeil.G.Pivot
public import OAI.NumberTheory.HeckeWeil.G.ClockProof
public import OAI.NumberTheory.HeckeWeil.G.Equip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Filter Finset
open scoped BigOperators

variable {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S} {A : S.F}
variable {h : HeightFn S}

lemma aug_fee (h : HeightFn S) (s : Finset P) (z : ∀ v, S.Y v A) (x : S.X A) :
    aug ν S.R h s z 0 x = h x + ↑(- S.fee s x 0 z : ℝ) := by
  simp [aug, reward, Bare.fee]

namespace Proto
variable (H : Proto T h)
include H

lemma aug_reduction (I : Slots) (x : S.X (S.F.copy I ▣ A)) (y : I → S.X A)
    (r : I → ℝ)
    (hg : Touch (stack I (fun i => AR.anchor (r i))) x (stack I y))
    (s : Finset P) (z : I → ∀ v, S.Y v A) :
    let Z := fun v => stack I (fun i => z i v)
    aug ν S.R h s Z 0 (stack I y) ≤ aug ν S.R h s Z 0 x := by
  intro Z
  let fx := S.fee s x 0 Z
  let fy := S.fee s (stack I y) 0 Z
  rw [aug_fee, aug_fee]
  refine WT.lower fun b hb => WT.upper fun a ha => WithTop.coe_le_coe.mpr ?_
  rw [WT.lt_slide, neg_neg, ← WithTop.coe_add] at hb
  rw [WT.slide_lt, neg_neg, ← WithTop.coe_add] at ha
  refine sub_nonpos.mp (hg.large
    (K := a + fx - (b + fy) + ∑ v ∈ s, ν v * (2 * size (Z v) ^ 2))
    (c := ∑ v ∈ s, 2 * ν v) ?_)
  intro L hL
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have e := (add_le_add hb.le le_rfl).trans
    ((H.degenerate (clocked_stack I r y) hg ht s).trans ha.le)
  rw [← WithTop.coe_add, WithTop.coe_le_coe] at e
  simp only [← stack_dil, dil_anchor ht] at e ⊢
  -- restore dilation of second endpoint
  rw [stack_dil I y]
  linarith [mul_le_mul_of_nonneg_left e (zero_le_one.trans hL),
    S.slot_variation I s (fun i => t * r i) z x y hL]

variable (s : Finset P) (z : ∀ v, S.Y v A)

lemma aug_stack (I : Slots) (x : I → S.X A) (z : I → ∀ v, S.Y v A) :
    aug ν S.R h s (fun v => stack I (fun i => z i v)) 0 (stack I x) =
      ↑((Fintype.card I : ℝ)⁻¹) * ∑ i, aug ν S.R h s (z i) 0 (x i) := by
  simp only [aug_fee, H.average, sum_add_distrib, WT.mul_add]
  congr 1
  rw [← stack_zero I, S.fee_stack s I _ _ z, Fintype.expect_eq_sum_div_card,
    ← WithTop.coe_sum, sum_neg_distrib, ← WithTop.coe_mul]
  congr 1
  ring

lemma aug_mix (I : Slots) (g : I.GLQ) (x : S.X (S.F.copy I ▣ A)) :
    let Z := fun v => stack I (fun _ => z v)
    aug ν S.R h s Z 0 (G.mix I g x) = aug ν S.R h s Z 0 x := by
  dsimp only
  have e := S.fee_mix s I g x 0 (fun v => stack I (fun _ => z v))
  simp only [mix_zero, Blocks.mix_const] at e
  rw [aug_fee, aug_fee, H.mix, e]

open Slots in
theorem submod : Submod (aug ν S.R h s z 0) := by
  intro x y
  have ht := touch_shear (bt_tight x) (bt_tight y)
  have f : (AR.anchor 1 ⊕ᵍ AR.anchor (-1)) =
      stack two (fun i => (AR.anchor (lr 1 (-1) i) : S.X A)) := by
    rw [stack_two]; rfl
  rw [f, pairStack_eq] at ht
  have e := H.aug_reduction two _ _ _ ht s (fun _ => z)
  dsimp only [shear] at e
  rw [H.aug_mix s z, pairStack_eq, H.aug_stack s two _ (fun _ => z),
    H.aug_stack s two _ (fun _ => z),
    WT.mul_le_iff (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))] at e
  simpa [two, Slots.of, add_comm] using e

end OAI.NumberTheory.HeckeWeil.G.Proto
