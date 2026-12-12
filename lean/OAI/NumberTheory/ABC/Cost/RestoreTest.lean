module

public import OAI.NumberTheory.ABC.Cost.RestoreDecoder
public import OAI.NumberTheory.ABC.Cost.RestoreRoute
public import OAI.NumberTheory.ABC.Cost.FocusAct

/-!
# Error of one test as a routed tensor

In §12.1 the test at A feeds the packet input into a wire; at T it applies the
decoder using that wire and the probe row. No label or other information from
M is used.

This file identifies exactly the test error for any stack on which the decoder
is robust: it is the routing (`route`) of the same stacked tail tensor for all
such stacks (`test_error`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Restore

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker Classical

variable {F : Type} [Field F] {n : ℕ}
variable {I J X α δ B V H d : Type}

local notation "N " t:max => (Fin n → t)
local notation "Tag" => I × J × N X × d
local notation "Base" => (N α × N X × (Tag) × N δ)
local notation "Dec" => (N δ → Matrix (N B × H) (N V × H) F)

/-- Stack entries: product of transport entries, with their associated masks
copied and a probe selected by the tag. -/
def IsStack (m : X → α) (l : X → δ) (R : I → Fin n → Matrix X X F)
    (P : I → J → Matrix H d F) (U : Base × H → F) : Prop :=
  ∀ a x i j y k e r, U ((a, x, (i, j, y, k), e), r) =
    if a = m ∘ x ∧ e = l ∘ y then
      (∏ t, R i t (y t) (x t)) * P i j r k
    else 0

lemma IsStack.zero (m : X → α) (l : X → δ) (R : I → Fin n → Matrix X X F) :
    IsStack m l R (fun _ (_ : J) => (0 : Matrix H d F)) 0 := by
  simp [IsStack]

/-- Test kernel at A. -/
def feed (f : α → Matrix V B F) (z : Base × H) (p : N B) (v : N V) : F :=
  piKronecker (f ∘ z.1.1) v p

/-- Test kernel at T. -/
def readKernel (D : Dec) (z : Base × H) (q : N B) (v : N V) (r : H) : F :=
  D z.1.2.2.2 (q, z.2) (v, r)

variable [Fintype V] [Fintype H] [DecidableEq B]
variable {m : X → α} {l : X → δ} {R : I → Fin n → Matrix X X F}
  {P Q : I → J → Matrix H d F}
  {f : α → Matrix V B F} {g : I → Fin n → δ → Matrix V B F}
  {β : ℝ} {π : Matrix B V F}
  {D : (Fin n → δ) → Matrix ((Fin n → B) × H) ((Fin n → V) × H) F}

/-- The error in testing a stack is exactly a routed tail. -/
lemma test_error {U U' : Base × H → F} (hU : IsStack m l R P U) (hU' : IsStack m l R Q U')
    (hβ : 0 ≤ β) (hf : ∀ a, π * f a = 1) (hg : ∀ i t c, π * g i t c = 1)
    (hd : ∀ e i j, Robust β (D e) π (fun t => g i t (e t)) (P i j) (Q i j)) :
    act (feed f) (readKernel D) U - tmul U' (wire (N B) F) =
      route (fun x => m ∘ x) (fun y => l ∘ y) (tailTensor β m l R f g) P D := by
  funext ⟨⟨⟨a, x, ⟨i, j, y, k⟩, e⟩, r⟩, p, q⟩
  simp only [Pi.sub_apply, act, feed, readKernel, tmul_apply, route, wire, hU _ _ _ _ _ _ _ _,
    hU' _ _ _ _ _ _ _ _]
  by_cases h : a = m ∘ x ∧ e = l ∘ y
  · simp only [ite_eq_left h]
    let c := ∏ t, R i t (y t) (x t)
    have slice : (of fun v p => tailTensor β m l R f g (p, x, (i, y), v)) =
        c • tail β (f ∘ a) (fun t => g i t (e t)) := by
      rw [h.1, h.2]
      rfl
    rw [slice, smul_kronecker, Matrix.mul_smul, Matrix.smul_apply,
      eq_sub_of_add_eq' (decode_minus (minus := f ∘ a) hβ
        (fun _ => hf _) (fun _ => hg ..) (hd e i j)).symm]
    rw [smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      mul_sub, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => ?_) ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [mul_left_comm c, kroneckerMap_apply, mul_left_comm c]
    · rw [kroneckerMap_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · rw [ite_eq_left hpq, ite_eq_left hpq.symm, mul_one, one_mul]
      · rw [ite_eq_right hpq, ite_eq_right (Ne.symm hpq), mul_zero, zero_mul, mul_zero]
  · simp [ite_eq_right h]

end OAI.NumberTheory.ABC.Cost.Restore
