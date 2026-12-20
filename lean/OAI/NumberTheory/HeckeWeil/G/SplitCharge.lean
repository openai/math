module
public import OAI.NumberTheory.HeckeWeil.G.Increment

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Fee monotonicity under slot shifts -/

open OAI.NumberTheory.HeckeWeil.AR Filter Finset
open scoped Topology BigOperators

namespace Bare
variable {P : Type} {ν : P → ℝ} (S : Bare ν) {A : S.F} (I : Slots)

lemma flow_slot (v : P) (r : I → ℝ) (z : I → S.Y v A) :
    flow ((S.solar v).dir (stack I (fun i => anchor (r i)))) (stack I z) 1 =
      stack I (fun i => shift (z i) (r i)) := by
  apply tendsto_nhds_unique (tendsto_flow ..)
  simp only [(S.solar v).dir_apply, ← stack_dil, S.R_stack, ← stack_chord]
  refine tendsto_stack I fun i => tendsto_iff_dist_tendsto_zero.mpr ?_
  have l := (tendsto_fraction 1).mul_const (dist (z i) 0)
  rw [zero_mul] at l
  apply l.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [dil_anchor (zero_le_one.trans ht), S.R_anchor]
  have e := chord_shift (z i) 0 0 (t * r i) (fraction 1 t)
  rw [shift_zero, mul_zero, zero_add, ← mul_assoc, fraction_mul zero_le_one ht, one_mul] at e
  rw [anchor, e, dist_shift, dist_chord_left]

variable (s : Finset P)

lemma fee_slot (r : I → ℝ) (z : I → ∀ v, S.Y v A) (x : S.X (S.F.copy I ▣ A)) :
    S.fee s x 0 (fun v => stack I (fun i => z i v)) ≤
      S.fee s x (stack I (fun i => anchor (r i)))
        (fun v => stack I (fun i => shift (z i v) (r i))) := by
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (S.pos v).le
  dsimp only
  rw [pair_zero_right, sub_zero, le_sub_iff_add_le, ← S.flow_slot I v r (fun i => z i v)]
  simpa only [one_mul] using (S.solar v).charge_flow_ge x
    (stack I (fun i => anchor (r i))) (stack I (fun i => z i v)) zero_le_one

lemma slot_variation (r : I → ℝ) (z : I → ∀ v, S.Y v A)
    (x : S.X (S.F.copy I ▣ A)) (y : I → S.X A) {L : ℝ} (hL : 1 ≤ L) :
    let Z := fun v => stack I (fun i => z i v)
    let p := stack I (fun i => (anchor (r i) : S.X A))
    L * ((S.fee s x 0 Z - S.gain s x p) - S.fee s (stack I y) 0 Z) ≤
      S.gain s x p + (∑ v ∈ s, ν v * (2 * size (Z v) ^ 2)) +
      (∑ v ∈ s, 2 * ν v) *
        dist (cadd p (dil (L ^ 2) x)) (cadd p (dil (L ^ 2) (stack I y))) ^ 2 := by
  let q := fun i v => shift (z i v) (r i)
  let p := stack I (fun i => (anchor (r i) : S.X A))
  have e :
      S.fee s (stack I y) p (fun v => stack I (fun i => q i v)) =
      S.fee s (stack I y) 0 (fun v => stack I (fun i => z i v)) := by
    conv_rhs => rw [← stack_zero I]
    unfold p
    rw [S.fee_stack s I _ _ q, S.fee_stack s I _ _ z]
    exact expect_congr rfl fun i _ => S.fee_ref_shift s (y i) 0 (z i) (r i)
  have d (v) : dist (S.R v p) (stack I (fun i => q i v)) ^ 2 =
      size (stack I (fun i => z i v)) ^ 2 := by
    simp only [p, q, S.R_stack, S.R_anchor]
    simp [dist_sq_stack, size_sq_stack, anchor, dist_origin_left]
  have g : S.gain s (stack I y) p = 0 := by simp [p, S.gain_stack, S.gain_anchor]
  have h := S.variation s p x (stack I y) p (fun v => stack I (fun i => q i v)) hL
  simp only [e, g, d, sub_zero, dist_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (sub_le_sub (S.fee_slot I s r z x) le_rfl) le_rfl)
    (zero_le_one.trans hL)) h

end OAI.NumberTheory.HeckeWeil.G.Bare
