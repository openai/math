module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Curtain.Gain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Curtain.Spec

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter BSD.SharedCat
open scoped Topology


namespace BSD.P2.Ops.Curtain

universe u

variable {C : Type u} [SmallCategory C] [Abelian C] [Length C]
variable [MonoidalCategory C] {Y V : C} (s : Sample V)

set_option backward.isDefEq.respectTransparency false

def gate (A : s.I → End Y) : Y ⊗ V ⟶ Y ⊗ V :=
  ∑ i, A i ⊗ₘ s.proj i

variable [TensorExact C]

lemma gate_add (A B : s.I → End Y) :
    gate s (fun i => A i + B i) = gate s A + gate s B := by
  unfold gate
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => MonoidalPreadditive.add_tensor ..

lemma gate_comp (A B : s.I → End Y) :
    gate s A ≫ gate s B = gate s (fun i => A i ≫ B i) := by
  unfold gate
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [tensorHom_comp_tensorHom, s.idem]
  · intro j _ h
    rw [tensorHom_comp_tensorHom, s.orth h.symm, MonoidalPreadditive.tensor_zero]
  · simp

variable [Length.Multiplicative C]

lemma gate_bound (A : s.I → End Y) (δ : ℝ) (h : ∀ i, len Y - rk (A i) ≤ δ) :
    len (kernel (gate s A)) ≤ δ * len V := by
  have rkV := orth_rank s.proj s.proj s.idem s.idem (fun _ _ => s.orth) Finset.univ
  rw [s.proj_sum, rk_id] at rkV
  rw [eq_sub_iff_add_eq.mpr (len_kernel_add_rk (gate s A)), len_tensor_obj]
  unfold gate
  rw [orth_rank _ (fun i => 𝟙 Y ⊗ₘ s.proj i), rkV,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [rk_tensorHom, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (h i) (rk_nonneg _)
  · intro i; rw [tensorHom_comp_tensorHom, s.idem, Category.comp_id]
  · intro i; rw [tensorHom_comp_tensorHom, s.idem, Category.id_comp]
  · intro i j e; rw [tensorHom_comp_tensorHom, s.orth e, MonoidalPreadditive.tensor_zero]

def cost {I : Type} {B D : C} [Fintype I] (w : I → (B ⟶ D)) (A : I → End Y) : ℝ :=
  rk (∑ i, A i ⊗ₘ w i)

section
variable {I : Type} {B D : C} [Fintype I] (w : I → (B ⟶ D))

omit [Length.Multiplicative C] in
lemma cost_add (A F : I → End Y) :
    cost w (fun i => A i + F i) ≤ cost w A + cost w F := by
  unfold cost
  refine le_trans ?_ (rk_add_le _ _)
  apply le_of_eq
  apply congrArg (fun f => rk f)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => MonoidalPreadditive.add_tensor ..

lemma cost_left (Z : C) (A : I → End Y) :
    cost w (fun i => Z ◁ A i) = len Z * cost w A := by
  unfold cost
  rw [← rk_whiskerLeft, ← rk_epi_comp (α_ Z Y B).hom, ← rk_comp_mono _ (α_ Z Y D).hom]
  congr 1
  rw [whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_

  simpa only [id_tensorHom] using associator_naturality (𝟙 Z) (A i) (w i)

lemma cost_right [BraidedCategory C] (Z : C) (A : I → End Y) :
    cost w (fun i => A i ▷ Z) = len Z * cost w A := by
  rw [← cost_left]
  unfold cost
  rw [← rk_epi_comp ((β_ Y Z).hom ⊗ₘ 𝟙 B), ← rk_comp_mono _ ((β_ Y Z).hom ⊗ₘ 𝟙 D)]
  congr 1
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [← tensorHom_id, BraidedCategory.braiding_naturality, id_tensorHom]

end

variable {S : C} (B T : Subobject V)

def wire (i : s.I) := B.arrow ≫ s.proj i ≫ cokernel.π T.arrow

omit [TensorExact C] [Length.Multiplicative C] in
lemma cost_gate (F : s.I → End Y) :
    rk ((Y ◁ B.arrow) ≫ gate s F ≫ (Y ◁ cokernel.π T.arrow)) =
      cost (wire s B T) F := by
  simp only [cost, gate, wire, ← id_tensorHom, Preadditive.sum_comp, Preadditive.comp_sum,
    tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

omit [TensorExact C] [Length.Multiplicative C] in
lemma cost_tri (g : S ⟶ V) :
    cost (wire s B T) (fun i => tri (g ≫ s.e i)) ≤ rk (error s g B T) := by
  calc
    _ = rk (((biprod.fst : S ⊞ s.D ⟶ S) ⊗ₘ 𝟙 _) ≫
          error s g B T ≫ ((biprod.inr : s.D ⟶ S ⊞ s.D) ⊗ₘ 𝟙 _)) := by
          simp only [cost, wire, tri, error, Sample.mu, ← id_tensorHom,
            Preadditive.comp_sum, Preadditive.sum_comp, tensorHom_comp_tensorHom,
            Category.assoc, Category.comp_id, Category.id_comp]
    _ ≤ _ := (rk_comp_le_right _ _).trans (rk_comp_le_left _ _)

variable [BraidedCategory C]

private lemma costs (g : S ⟶ V) (n : ℕ) (d r : ℝ) (A : s.I → End Y)
    (h : cost (wire s B T) A ≤ len Y * d)
    (hr : rk (error s g B T) ≤ (len S + len s.D) * r) :
    cost (wire s B T) (fun i => act (g ≫ s.e i) n (A i)) ≤
      len (stage S s.D n Y) * (d + n * r) := by
  induction n generalizing Y d with
  | zero => rw [Nat.cast_zero, zero_mul, add_zero]; exact h
  | succ n ih =>
    push_cast
    rw [show d + (n+1:ℝ)*r = d+r+n*r by ring]
    refine ih (d+r) (fun i => join (A i) (tri (g ≫ s.e i))) ?_
    refine (cost_add (wire s B T) (fun i => A i ▷ (S ⊞ s.D))
      (fun i => Y ◁ tri (g ≫ s.e i))).trans ?_
    rw [cost_right, cost_left]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h (len_nonneg _))
      (mul_le_mul_of_nonneg_left ((cost_tri ..).trans hr) (len_nonneg _))) ?_
    rw [len_tensor_obj, len_biprod]
    apply le_of_eq
    ring

def price (n : ℕ) (g : S ⟶ V) :=
  n * (rk (error s g B T) / (len S + len s.D))

lemma cost_amp (g : S ⟶ V) (n : ℕ) :
    cost (wire s B T) (fun i => amp (g ≫ s.e i) n) ≤
      len (power S s.D n) * price s B T n g := by
  rw [price, ← zero_add ((n : ℝ) * _)]
  refine costs s B T g n _ _ (fun _ => (0 : End (𝟙_ C))) ?_ ?_
  · simp [cost]
  · rw [mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos (len_nonneg _) s.pos).ne']

end BSD.P2.Ops.Curtain

/-!
# Assembling the amplification for all requests

For one sample and number of steps, tensor together the
amplifiers for a finite set of domains. Thus on this one
stage, use the same code for a domain across all its requests.
-/

namespace BSD.P2.Ops.Curtain

universe u

variable {C : Type u} [SmallCategory C] [Abelian C] [Length C]
variable [MonoidalCategory C] {V : C} (s : Sample V) (n : ℕ)

set_option backward.isDefEq.respectTransparency false

/-- Stage data before grading. Operators have yet to be
assembled with respect to the sample partition. -/
structure Ensemble (J : Finset C) where
  Y : C
  pos : 0 < len Y
  op (S : C) : (S ⟶ V) → s.I → (Y ⟶ Y)
  plus S f g i : op S (f + g) i = op S f i + op S g i
  commute S T f g i : op S f i ≫ op T g i = op T g i ≫ op S f i
  full S (f : S ⟶ V) i (hS : S ∈ J)
      {ε} (hε : 0 < ε) (big : threshold ε ≤ n * chance (f ≫ s.e i)) :
    len Y - rk (op S f i) ≤ len Y * ε
  cost_op S f B T (hS : S ∈ J) : cost (wire s B T) (op S f) ≤ len Y * price s B T n f

variable [Linear ℚ C] [BraidedCategory C] [TensorExact C] [Length.Multiplicative C]

theorem assemble (J : Finset C) : Nonempty (Ensemble s n J) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨⟨𝟙_ C, by rw [len_unit]; exact zero_lt_one, fun _ _ _ => 0, by simp, by simp,
      by simp, by simp⟩⟩
  | @insert T J _ ih =>
    obtain ⟨a⟩ := ih
    let Y := a.Y
    let P := power T s.D n
    have pos := add_pos_of_nonneg_of_pos (len_nonneg T) s.pos
    let b (f : T ⟶ V) (i : s.I) := amp (f ≫ s.e i) n
    let g (S : C) (f : S ⟶ V) (i : s.I) : Y ⊗ P ⟶ Y ⊗ P :=
      if h : S = T then Y ◁ b (h ▸ f) i else a.op S f i ▷ P
    have left S f i (h : S ≠ T) : g S f i = a.op S f i ▷ P := _root_.dite_eq_right h
    have right f i : g T f i = Y ◁ b f i := by simp [g]
    refine ⟨⟨_, ?_, g, ?_, ?_, ?_, ?_⟩⟩
    · rw [len_tensor_obj, len_power]
      exact mul_pos a.pos (pow_pos pos n)
    · intro S f z i
      rcases eq_or_ne S T with rfl|h
      · rw [right,right,right, ← MonoidalPreadditive.whiskerLeft_add]
        unfold b amp
        rw [Preadditive.add_comp, ← act_add, add_zero]
      · simp only [left _ _ _ h, a.plus]
        simp
    · intro S Z f z i
      by_cases h : S = T <;> by_cases h' : Z = T
      · subst S Z
        rw [right,right, ← whiskerLeft_comp, ← whiskerLeft_comp]
        exact congrArg _ (act_comm _ _ n rfl)
      · subst S
        rw [right, left _ _ _ h', whisker_exchange]
      · subst Z
        rw [right, left _ _ _ h, whisker_exchange]
      · rw [left _ _ _ h, left _ _ _ h', ← comp_whiskerRight,
          ← comp_whiskerRight, a.commute S Z]
    · intro S f i hS ε hε big
      rw [len_tensor_obj]
      rcases eq_or_ne S T with rfl|h
      · rw [right, rk_whiskerLeft, ← mul_sub, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (len_nonneg _)
        rw [← eq_sub_iff_add_eq.mpr (len_kernel_add_rk _)]
        exact gain _ hε pos n big
      · rw [left _ _ _ h, rk_whiskerRight, ← sub_mul, mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          (a.full _ _ _ ((Finset.mem_insert.mp hS).resolve_left h) hε big) (len_nonneg _)
    · intro S f B X hS
      rw [len_tensor_obj]
      rcases eq_or_ne S T with rfl|h
      · rw [funext (right f), cost_left, mul_assoc]
        exact mul_le_mul_of_nonneg_left (cost_amp ..) (len_nonneg _)
      · rw [funext (fun i => left _ f i h), cost_right, mul_comm (len Y), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (a.cost_op _ _ _ _ ((Finset.mem_insert.mp hS).resolve_left h)) (len_nonneg _)

end BSD.P2.Ops.Curtain

end OAI.NumberTheory.BirchSwinnertonDyer
