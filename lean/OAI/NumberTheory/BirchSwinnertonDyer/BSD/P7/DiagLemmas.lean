module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Diag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Lattice


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
open SharedCat Finset

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]

theorem codim_top : codim (⊤ : X) = 0 := sub_self _

theorem codim_bot : codim (⊥ : X) = size (⊤ : X) := by simp [codim]

theorem dirDist_top_eq_codim (x : X) : dirDist ⊤ x = codim x := by simp [dirDist, codim]

theorem dirDist_eq_codim_sub {x y : X} (h : x ≤ y) :
    dirDist y x = codim x - codim y := by
  unfold codim
  rw [dirDist, inf_eq_right.mpr h]
  ring

theorem codim_nonneg (x : X) : 0 ≤ codim x := sub_nonneg.mpr (size_mono le_top)

theorem codim_anti : Antitone (codim : X → ℝ) :=
  fun _ _ h => sub_le_sub_left (size_mono h) _

theorem codim_eq_zero {x : X} : codim x = 0 ↔ x = ⊤ := by
  rw [codim, sub_eq_zero, eq_comm, size_eq_size_top]

theorem codim_modular (x y : X) :
    codim (x ⊓ y) + codim (x ⊔ y) = codim x + codim y := by
  unfold codim
  linarith [size_inf_add_size_sup x y]

theorem codim_inf_le (x y : X) : codim (x ⊓ y) ≤ codim x + codim y := by
  rw [← codim_modular]
  exact le_add_of_nonneg_right (codim_nonneg _)

theorem codim_finset_inf_le {α : Type*} (s : Finset α) (f : α → X) :
    codim (s.inf f) ≤ ∑ a ∈ s, codim (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [codim_top]
  | insert a s ha ih =>
    rw [inf_insert, sum_insert ha]
    exact (codim_inf_le ..).trans (add_le_add le_rfl ih)

/-- Codimension change for pointwise nested kernels. -/
theorem codim_finset_inf_sub_le {α : Type*} (s : Finset α) (f g : α → X) (h : f ≤ g) :
    codim (s.inf f) - codim (s.inf g) ≤ ∑ a ∈ s, (codim (f a) - codim (g a)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [inf_insert, inf_insert, sum_insert ha]
    have hsup : codim (g a ⊔ s.inf g) ≤ codim (f a ⊔ s.inf f) :=
      codim_anti (sup_le_sup (h _) (inf_mono_fun (fun x _ => h x)))
    linarith only [ih, hsup, codim_modular (f a) (s.inf f), codim_modular (g a) (s.inf g)]

namespace Diagram

variable {I J Y Z : Type} [Fintype Y] [Fintype Z] {δ : ℝ}
    {g : Bip I J Y Z δ} (D : Diagram g X)

theorem sum_S_le (i : I) : ∑ y, codim (D.S (i,y)) ≤ 1 + δ := by
  apply (sum_le_sum (fun y _ => D.S_le (i,y))).trans
  rw [← sum_mul, g.μ_sum, one_mul]

theorem ge_one_sum_S (i : I) : 1 ≤ ∑ y, codim (D.S (i,y)) := by
  simpa only [D.inf_S, codim_bot, D.size_top] using codim_finset_inf_le univ (fun y => D.S (i,y))

/-- Reading cost summed over a source side can be compared across
compatible diagrams via this total codimension gap. -/
theorem sum_S_diff {J' Z' : Type} [Fintype Z'] {δ' : ℝ}
    {g' : Bip I J' Y Z' δ'} (D' : Diagram g' X) (i : I) :
    ∑ y, (codim (D.S (i,y)) - codim (D'.S (i,y))) ≤ δ := by
  rw [sum_sub_distrib]
  linarith only [D.sum_S_le i, D'.ge_one_sum_S i]

theorem E_eq_top (y : I × Y) (z : J × Z) (h : ¬ 0 < g.f y z) : D.E y z = ⊤ := by
  rw [← codim_eq_zero, D.codim_E, le_antisymm (not_lt.mp h) (g.f_nonneg y z), mul_zero]

theorem sum_E_le (i : I) (j : J) : ∑ y, ∑ z, codim (D.E (i,y) (j,z)) ≤ 1 + δ := by
  calc
    _ ≤ ∑ y, (g.μ (i,y) + g.μ (i,y) * |(∑ z, g.f (i,y) (j,z)) - 1|) := by
      refine sum_le_sum (fun y _ => ?_)
      simp only [D.codim_E, ← mul_sum]
      have h := mul_le_mul_of_nonneg_left
        (le_abs_self ((∑ z, g.f (i,y) (j,z)) - 1)) (g.μ_pos (i,y)).le
      rw [mul_sub, mul_one] at h
      linarith only [h]
    _ ≤ _ := by
      rw [sum_add_distrib, g.μ_sum]
      exact add_le_add le_rfl (g.outgoing i j)

theorem sum_erasure (i : I) (j : J) :
    ∑ y, (codim (D.S (i,y)) - codim (univ.inf fun z => D.E (i,y) (j,z))) ≤ 2 * δ := by
  let e : Z ↪ J × Z := ⟨fun z => (j,z), fun _ _ h => congrArg Prod.snd h⟩
  calc
    _ ≤ ∑ y, (g.μ (i,y) * |(∑ z, g.f (i,y) (j,z)) - 1| + g.μ (i,y) * δ) := by
      refine sum_le_sum (fun y _ => ?_)
      have h := D.erasure (i,y) (univ.map e)
      rw [inf_map, sum_map] at h
      refine h.trans ?_
      rw [← mul_add, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (max_le (le_abs_self _) (abs_nonneg _)) le_rfl) (g.μ_pos _).le
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, g.μ_sum, one_mul, two_mul]
      exact add_le_add (g.outgoing i j) le_rfl

/-- The common kernel of the edge detections for two sides is small. -/
theorem inf_E_codim (i : I) (j : J) :
    1 - codim (univ.inf fun y => univ.inf fun z => D.E (i,y) (j,z)) ≤ 2 * δ := by
  have h := codim_finset_inf_sub_le univ (fun y => D.S (i,y))
      (fun y => univ.inf fun z => D.E (i,y) (j,z))
      (fun y => Finset.le_inf (fun _ _ => D.S_le_E _ _))
  rw [D.inf_S, codim_bot, D.size_top] at h
  exact h.trans (D.sum_erasure i j)

/-- The edge detections have small independence defect. -/
theorem defect_E (i : I) (j : J) :
    (∑ y, ∑ z, codim (D.E (i,y) (j,z))) -
      codim (univ.inf fun y => univ.inf fun z => D.E (i,y) (j,z)) ≤ 3 * δ := by
  linarith only [D.sum_E_le i j, D.inf_E_codim i j]

end Diagram
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
