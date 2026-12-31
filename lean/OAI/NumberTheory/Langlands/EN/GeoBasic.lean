module

public import OAI.NumberTheory.Langlands.EntropyGate
public import OAI.NumberTheory.Langlands.EN.EntropyGeo
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Elementary identities of states

Pushforward, tensor and temperature laws. Relabeling and tensor rules
(`push_trans`, `push_prod`, `push_assoc`, `anchor_prod`, etc.) are left
out of simp; the useful direction depends on context.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A B C D : Lab K}

section Push

@[simp]
theorem push_zero (G : Geo K) (e : Gate A B) :
    push e (0 : State G A) = 0 :=
  G.act_zero e

@[simp]
theorem push_refl (x : State G A) : push (.refl A) x = x :=
  G.act_refl x

theorem push_trans (e : Gate A B) (f : Gate B C) (x : State G A) :
    push (e.trans f) x = push f (push e x) :=
  G.act_trans e f x

@[simp]
theorem dist_push (e : Gate A B) (x y : State G A) :
    dist (push e x) (push e y) = dist x y :=
  G.dist_act e x y

@[simp]
theorem dist_push_zero (e : Gate A B) (x : State G A) : dist (push e x) 0 = dist x 0 := by
  simpa only [push_zero] using dist_push e x 0

@[simp]
theorem push_symm_push (e : Gate A B) (x : State G A) : push e.symm (push e x) = x := by
  have h : e.trans e.symm = .refl A := Gate.ext e.symm_apply_apply
  rw [← push_trans, h, push_refl]

@[simp]
theorem push_push_symm (e : Gate A B) (y : State G B) : push e (push e.symm y) = y :=
  push_symm_push e.symm y

theorem push_injective (e : Gate A B) : Function.Injective (push (G := G) e) :=
  (Function.LeftInverse.injective (push_symm_push e))

theorem push_surjective (e : Gate A B) : Function.Surjective (push (G := G) e) :=
  fun y => ⟨_, push_push_symm e y⟩

@[simp]
theorem push_inj (e : Gate A B) {x y : State G A} : push e x = push e y ↔ x = y :=
  (push_injective e).eq_iff

theorem push_eq_iff (e : Gate A B) {x : State G A} {y : State G B} :
    push e x = y ↔ x = push e.symm y := by rw [← push_inj e, push_push_symm]

theorem eq_push_iff (e : Gate A B) {x : State G A} {y : State G B} :
    y = push e x ↔ push e.symm y = x :=
  (push_eq_iff e.symm).symm

end Push

section Tensor

@[simp]
theorem zero_tens_zero (G : Geo K) (A B : Lab K) :
    (0 : State G A) ⊗ₑ (0 : State G B) = 0 :=
  G.prod_zero A B

theorem push_prod (e : Gate A C) (f : Gate B D) (x : State G A) (y : State G B) :
    push (e.prod f) (x ⊗ₑ y) = push e x ⊗ₑ push f y :=
  G.act_prod e f x y

theorem push_assoc (x : State G A) (y : State G B) (z : State G C) :
    push (.assoc A B C) ((x ⊗ₑ y) ⊗ₑ z) = x ⊗ₑ y ⊗ₑ z :=
  G.act_assoc x y z

theorem push_assoc_symm (x : State G A) (y : State G B) (z : State G C) :
    push (Gate.assoc A B C).symm (x ⊗ₑ y ⊗ₑ z) = (x ⊗ₑ y) ⊗ₑ z := by
  rw [← push_assoc, push_symm_push]

theorem push_swap (x : State G A) (y : State G B) :
    push (.swap A B) (x ⊗ₑ y) = y ⊗ₑ x :=
  G.act_swap x y

theorem push_prodUnit (x : State G A) :
    push (.prodUnit A) (x ⊗ₑ 0) = x :=
  G.act_unit x

theorem push_prodUnit_symm (x : State G A) :
    push (Gate.prodUnit A).symm x = x ⊗ₑ 0 :=
  ((push_eq_iff _).1 (push_prodUnit x)).symm

theorem push_unitProd (x : State G A) :
    push (.unitProd A) (0 ⊗ₑ x) = x := by
  rw [Gate.unitProd, push_trans, push_swap, push_prodUnit]

theorem push_unitProd_symm (x : State G A) :
    push (Gate.unitProd A).symm x = 0 ⊗ₑ x :=
  ((push_eq_iff _).1 (push_unitProd x)).symm

theorem push_swap12 (x : State G A) (y : State G B) (z : State G C) :
    push (.swap12 A B C) (x ⊗ₑ y ⊗ₑ z) = y ⊗ₑ x ⊗ₑ z := by
  rw [Gate.swap12, push_trans, push_trans, push_assoc_symm, push_prod, push_swap,
    push_refl, push_assoc]

theorem push_shuffle (x : State G A) (y : State G B) (z : State G C) (w : State G D) :
    push (.shuffle A B C D) ((x ⊗ₑ y) ⊗ₑ z ⊗ₑ w) = (x ⊗ₑ z) ⊗ₑ y ⊗ₑ w := by
  rw [Gate.shuffle, push_trans, push_trans, push_assoc, push_prod, push_refl, push_swap12,
    push_assoc_symm]

theorem dist_tens_sq (x : State G A) (y : State G B) (u : State G A) (v : State G B) :
    dist (x ⊗ₑ y) (u ⊗ₑ v) ^ 2 = dist x u ^ 2 + dist y v ^ 2 :=
  G.dist_prod x u y v

theorem dist_tens_zero_sq (x : State G A) (y : State G B) :
    dist (x ⊗ₑ y) 0 ^ 2 = dist x 0 ^ 2 + dist y 0 ^ 2 := by
  rw [← dist_tens_sq, zero_tens_zero]

@[simp]
theorem dist_tens_tens_left (x : State G A) (y v : State G B) :
    dist (x ⊗ₑ y) (x ⊗ₑ v) = dist y v := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_tens_sq, dist_self]; ring

@[simp]
theorem dist_tens_tens_right (x u : State G A) (y : State G B) :
    dist (x ⊗ₑ y) (u ⊗ₑ y) = dist x u := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_tens_sq, dist_self]; ring

theorem dist_left_le_dist_tens (x : State G A) (y : State G B) (u : State G A)
    (v : State G B) : dist x u ≤ dist (x ⊗ₑ y) (u ⊗ₑ v) := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_tens_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem dist_right_le_dist_tens (x : State G A) (y : State G B) (u : State G A)
    (v : State G B) : dist y v ≤ dist (x ⊗ₑ y) (u ⊗ₑ v) := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_tens_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

@[simp]
theorem tens_inj {x u : State G A} {y v : State G B} :
    x ⊗ₑ y = u ⊗ₑ v ↔ x = u ∧ y = v := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hd : dist (x ⊗ₑ y) (u ⊗ₑ v) ≤ 0 := by rw [h, dist_self]
  exact ⟨dist_le_zero.mp ((dist_left_le_dist_tens ..).trans hd),
    dist_le_zero.mp ((dist_right_le_dist_tens ..).trans hd)⟩

end Tensor

section Temperature

@[simp] theorem lon_zero (G : Geo K) (A : Lab K) : lon (0 : State G A) = 0 :=
  G.longitude_zero A

theorem dist_warm_sq (x y : State G A) (t : ℝ) :
    dist (warm x t) y ^ 2 = dist x y ^ 2 + 2*t*(lon x - lon y) + t^2*rate G A :=
  G.dist_translate x y t

theorem dist_warm_self_sq (x : State G A) (t : ℝ) :
    dist (warm x t) x ^ 2 = t^2 * rate G A := by
  rw [dist_warm_sq, dist_self]; ring

@[simp] theorem warm_zero (x : State G A) : warm x 0 = x := by
  simpa using dist_warm_self_sq x 0

theorem warm_warm (x : State G A) (s t : ℝ) : warm (warm x s) t = warm x (s+t) :=
  G.translate_add x s t

@[simp] theorem warm_neg (x : State G A) (t : ℝ) : warm (warm x t) (-t) = x := by
  rw [warm_warm, add_neg_cancel, warm_zero]

@[simp] theorem warm_warm_neg (x : State G A) (t : ℝ) : warm (warm x (-t)) t = x := by
  rw [warm_warm, neg_add_cancel, warm_zero]

theorem warm_surjective (t : ℝ) : Function.Surjective (fun x : State G A => warm x t) :=
  fun x => ⟨_, warm_warm_neg x t⟩

@[simp] theorem warm_inj (x y : State G A) (t : ℝ) : warm x t = warm y t ↔ x = y := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  rw [← warm_neg x t, h, warm_neg]

@[simp]
theorem lon_warm (x : State G A) (t : ℝ) : lon (warm x t) = lon x + t * rate G A := by
  have h := dist_warm_sq (warm x t) x 1
  rw [warm_warm, dist_warm_self_sq, dist_warm_self_sq] at h
  linear_combination - h / 2

@[simp]
theorem dist_warm (x y : State G A) (t : ℝ) :
    dist (warm x t) (warm y t) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_warm_sq, lon_warm, dist_comm x (warm y t), dist_warm_sq, dist_comm y x]
  ring

theorem dist_warm_warm (x y : State G A) (s t : ℝ) :
    dist (warm x s) (warm y t) = dist (warm x (s-t)) y := by
  rw [← dist_warm _ _ (-t), warm_neg, warm_warm, ← sub_eq_add_neg]

theorem dist_warm_zero_sq (x : State G A) (t : ℝ) :
    dist (warm x t) 0 ^ 2 = dist x 0 ^ 2 + 2*t*lon x + t^2*rate G A := by
  rw [dist_warm_sq, lon_zero, sub_zero]

theorem zero_warm (G : Geo K) (A : Lab K) (t : ℝ) :
    warm (0 : State G A) t = anchor G A t := rfl

@[simp] theorem anchor_zero (G : Geo K) (A : Lab K) : anchor G A 0 = 0 := warm_zero _

theorem warm_anchor (G : Geo K) (A : Lab K) (s t : ℝ) :
    warm (anchor G A s) t = anchor G A (s+t) :=
  warm_warm 0 s t

@[simp]
theorem lon_anchor (G : Geo K) (A : Lab K) (t : ℝ) : lon (anchor G A t) = t * rate G A := by
  rw [anchor, lon_warm, lon_zero, zero_add]

theorem dist_anchor_sq (x : State G A) (t : ℝ) :
    dist x (anchor G A t) ^ 2 = dist x 0 ^ 2 - 2*t*lon x + t^2*rate G A := by
  rw [dist_comm, anchor, dist_warm_sq, lon_zero, dist_comm 0 x]
  ring

theorem dist_anchor_zero_sq (G : Geo K) (A : Lab K) (t : ℝ) :
    dist (anchor G A t) 0 ^ 2 = t^2 * rate G A :=
  dist_warm_self_sq 0 t

theorem rate_eq (G : Geo K) (A : Lab K) : rate G A = dist (anchor G A 1) 0 ^ 2 := by
  rw [dist_anchor_zero_sq, one_pow, one_mul]

theorem rate_nonneg (G : Geo K) (A : Lab K) : 0 ≤ rate G A := by
  rw [rate_eq]; exact sq_nonneg _

@[simp] theorem rate_unit (G : Geo K) : rate G K.unit = 0 := by
  rw [rate_eq, Subsingleton.elim (anchor _ _ _) 0, dist_self]; ring

theorem warm_of_rate_zero (h : rate G A = 0) (x : State G A) (t : ℝ) :
    warm x t = x := by
  simpa [h] using dist_warm_self_sq x t

theorem anchor_of_rate_zero (h : rate G A = 0) (t : ℝ) :
    anchor G A t = 0 :=
  warm_of_rate_zero h 0 t

theorem push_warm (e : Gate A B) (x : State G A) (t : ℝ) :
    push e (warm x t) = warm (push e x) t :=
  G.act_translate e x t

@[simp]
theorem push_anchor (G : Geo K) (e : Gate A B) (t : ℝ) :
    push e (anchor G A t) = anchor G B t := by
  rw [anchor, push_warm, push_zero, zero_warm]

theorem rate_gate (G : Geo K) (e : Gate A B) : rate G A = rate G B := by
  rw [rate_eq, rate_eq G B, ← push_anchor G e, dist_push_zero]

theorem warm_tens (x : State G A) (y : State G B) (t : ℝ) :
    warm (x ⊗ₑ y) t = warm x t ⊗ₑ warm y t :=
  G.translate_prod x y t

theorem anchor_prod (G : Geo K) (A B : Lab K) (t : ℝ) :
    anchor G (A.prod B) t = anchor G A t ⊗ₑ anchor G B t := by
  unfold anchor
  rw [← warm_tens, zero_tens_zero]

theorem rate_prod (G : Geo K) (A B : Lab K) :
    rate G (A.prod B) = rate G A + rate G B := by
  rw [rate_eq, anchor_prod, dist_tens_zero_sq, ← rate_eq, ← rate_eq]

theorem push_anchor_control (G : Geo K) (g : Gate (A.prod B) (A.prod B))
    (hg : ∀ x, (g x).1 = x.1) {s t : ℝ} (h : t ≤ s) :
    push g (anchor G A s ⊗ₑ anchor G B t) = anchor G A s ⊗ₑ anchor G B t :=
  G.anchor_control g (fun _ _ => hg _) s t h

end Temperature

section Pairing

/- These identities for the polarized pairing don't even need a cone. -/

@[simp]
theorem pairing_push (e : Gate A B) (x y : State G A) :
    pairing (push e x) (push e y) = pairing x y := by
  simp only [pairing, dist_push_zero, dist_push]

theorem pairing_tens (x : State G A) (y : State G B) (u : State G A) (v : State G B) :
    pairing (x ⊗ₑ y) (u ⊗ₑ v) = pairing x u + pairing y v := by
  simp only [pairing, dist_tens_zero_sq, dist_tens_sq]
  ring

theorem pairing_warm (x y : State G A) (t : ℝ) :
    pairing (warm x t) y = pairing x y + t * lon y := by
  rw [pairing, dist_warm_zero_sq, dist_warm_sq, pairing]
  ring

@[simp]
theorem pairing_anchor (x : State G A) (t : ℝ) :
    pairing x (anchor G A t) = t * lon x := by
  rw [pairing, dist_anchor_zero_sq, dist_anchor_sq]
  ring

theorem lon_eq (x : State G A) : lon x = pairing x (anchor G A 1) := by
  rw [pairing_anchor, one_mul]

@[simp] theorem lon_push (e : Gate A B) (x : State G A) : lon (push e x) = lon x := by
  rw [lon_eq, ← push_anchor G e, pairing_push, ← lon_eq]

theorem lon_tens (x : State G A) (y : State G B) : lon (x ⊗ₑ y) = lon x + lon y := by
  rw [lon_eq, anchor_prod, pairing_tens, ← lon_eq, ← lon_eq]

theorem lon_of_rate_zero (h : rate G A = 0) (x : State G A) : lon x = 0 := by
  rw [lon_eq, anchor_of_rate_zero h, pairing, dist_self]
  ring

end Pairing
end OAI.NumberTheory.Langlands.EN
