module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Compression.Charged
public import Mathlib.Tactic.Positivity

/-!
# Dimension estimates
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Compress
open Detection PiTensorProduct
open scoped TensorProduct

variable {C R I : Type} [CommRing C] [Algebra k C] [CommRing R] [Algebra k R] {q : ℕ}
variable (D : Test C q) (v : Vault k C R I)

local notation "A" => (⨂[k] _ : Pos q, R)
local notation "Z" => D.Col → A
local notation "Out" => D.Row → A


lemma product_gap {ι : Type} (f g : ι → ℝ) {r e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ r) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ r)
    (h : ∀ i, g i - f i ≤ e * r) (s : Finset ι) :
    ∏ i ∈ s, g i - ∏ i ∈ s, f i ≤ e * (2 * r)^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    have b : ∏ j ∈ s, f j ≤ (2*r)^s.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun j _ => (hf j).1)
        (fun j _ => (hf j).2.trans (by linarith))
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ]
    have h₁ := mul_le_mul_of_nonneg_left ih (hg i).1 |>.trans
      (mul_le_mul_of_nonneg_right (hg i).2 (by positivity))
    have h₂ := mul_le_mul (h i) b (Finset.prod_nonneg (fun j _ => (hf j).1)) (by positivity)
    linarith

variable (k)

def bound : ℕ := 1 + Fintype.card D.Col * (2 * (finrank k C + 1))^(q+1)

variable {k}


omit [CommRing C] [Algebra k C] in
lemma rooms_finrank [FiniteDimensional k R] (s : Tag → Submodule k R) :
    finrank k (rooms D s) = ∑ j, ∏ i, finrank k (s (D.tag j i)) := by
  let e : (rooms D s) ≃ₗ[k] (∀ j, box (fun i => s (D.tag j i))) :=
    { toFun := fun x j => ⟨_,x.property j (Set.mem_univ _)⟩
      invFun := fun y => ⟨fun j => y j,fun j _ => (y j).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq,Module.finrank_pi_fintype]
  simp only [box_finrank]

variable [Fintype I] {n : ℕ}

lemma pale_gap (g : v.Good n) (t) :
    (finrank k (pale v t) : ℝ) ≤ finrank k (dark v t) + Fintype.card I / (n:ℝ)^20 := by
  have eq t : finrank k (pale v t) = finrank k (v.vac.space t) := by
    rw [← v.chart.finrank_map_eq,pale,Submodule.map_comap_eq_of_surjective]
    exact v.chart.surjective
  cases t with
  | H => rw [eq]; exact g.dim
  | Hplus => rw [eq]; exact g.dimPlus
  | _ => exact le_add_of_nonneg_right (by positivity)

variable [FiniteDimensional k C]

include v in
lemma dim_corner : finrank k R = finrank k C * Fintype.card I := by
  rw [v.chart.finrank_eq,Module.finrank_pi_fintype]; simp [mul_comm]


variable [FiniteDimensional k R]

lemma dim_le : dim D v ≤ bound k D * Fintype.card I^(q+1) := by
  refine (Submodule.finrank_map_le _ _).trans ((Y D v).finrank_le.trans ?_)
  rw [Module.finrank_pi_fintype,Finset.sum_const,dim_tensor]
  simp only [dim_corner v,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_pow,← mul_assoc]
  apply Nat.mul_le_mul_right
  unfold bound
  apply le_add_left
  gcongr
  omega

lemma defect (g : v.Good n) :
    ((finrank k (Y D v) - finrank k (X D v) : ℕ) : ℝ) ≤
      (1/(n:ℝ)^20) * bound k D * volume q I := by
  unfold volume
  rcases le_total (finrank k (Y D v)) (finrank k (X D v)) with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]; positivity
  rw [Nat.cast_sub h]
  rw [Y,X,rooms_finrank,rooms_finrank]
  push_cast
  let r : ℝ := ((finrank k C : ℝ)+1) * Fintype.card I
  have le (S : Submodule k R) : 0 ≤ (finrank k S : ℝ) ∧ (finrank k S : ℝ) ≤ r := by
    refine ⟨by positivity, (Nat.cast_le.mpr S.finrank_le).trans ?_⟩
    rw [dim_corner v,Nat.cast_mul]
    unfold r; gcongr; simp
  have gap t :
      (finrank k (pale v t) : ℝ) - finrank k (dark v t) ≤ 1/(n:ℝ)^20 * r := by
    refine (sub_le_iff_le_add'.mpr (pale_gap v g t)).trans ?_
    rw [div_mul_eq_mul_div,one_mul]
    gcongr
    unfold r; rw [add_mul,one_mul]; exact le_add_of_nonneg_left (by positivity)

  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _j : D.Col, 1/(n:ℝ)^20 * (2*r)^(Finset.univ : Finset (Pos q)).card :=
      Finset.sum_le_sum fun _ _ =>
        product_gap _ _ (by unfold r; positivity) (by positivity)
          (fun _ => le _) (fun _ => le _) (fun _ => gap _) _
    _ ≤ _ := by
      unfold bound
      rw [Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      rw [mul_add,add_mul]
      apply le_add_of_nonneg_of_le (by positivity)
      unfold r
      rw [← mul_assoc (2:ℝ),mul_pow]
      exact le_of_eq (by ring)

end Compress
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
