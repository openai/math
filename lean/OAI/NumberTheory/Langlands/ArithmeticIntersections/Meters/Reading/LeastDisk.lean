module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading
import OAI.NumberTheory.Langlands.Rat

/-! # The minimum D∞ in physical-installation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading
open _root_.NumberField Real
variable (r : Reading)

def allowances (σ : r.F →+* ℂ) : Set ℝ := { d |
  favg (fun x => r.Y (fun _ => d) σ x ^ 2) ≤ 1 }

variable (σ : r.F →+* ℂ)

lemma nonzero_y : ∃ x, r.y x ≠ 0 := by
  obtain ⟨v⟩ := inhabitedFinPlace r.F
  obtain ⟨f,-,hf⟩ := r.active v
  obtain ⟨x⟩ := (inferInstance : Nonempty r.lab)
  by_contra! h
  exact hf x (by simp [h])

lemma allowances_closed : IsClosed (r.allowances σ) := by
  let := Fintype.ofFinite r.lab
  unfold allowances
  simp only [favg_eq, Y]
  exact isClosed_le (by fun_prop) continuous_const

lemma allowances_mono {a b : ℝ} (h : a ≤ b) (ha : a ∈ r.allowances σ) :
    b ∈ r.allowances σ := by
  change favg _ ≤ 1
  refine le_trans (favg_mono fun x => ?_) ha
  exact pow_le_pow_left₀ posLog_nonneg
    (posLog_le_posLog (le_trans (neg_nonpos.mpr zero_le_one) (by positivity)) (by gcongr)) 2

lemma allowances_nonempty : (r.allowances σ).Nonempty := by
  obtain ⟨c,hc⟩ := (Set.finite_range fun x => ‖σ (r.y x)‖).bddAbove
  have hz x : r.Y (fun _ => c) σ x = 0 := by
    unfold Y
    rw [posLog_eq_zero_iff, abs_of_nonneg (by positivity), exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (exp_pos c)).mpr
      ((hc (Set.mem_range_self x)).trans (by linarith [add_one_le_exp c]))
  exact ⟨c, by simp [allowances,hz,favg_const]⟩

lemma allowances_bddBelow : BddBelow (r.allowances σ) := by
  let := Fintype.ofFinite r.lab
  obtain ⟨x,hx⟩ := r.nonzero_y
  have hz : ‖σ (r.y x)‖ ≠ 0 := by simpa using hx
  refine ⟨log ‖σ (r.y x)‖ - √(Fintype.card r.lab), ?_⟩
  intro d hd
  change favg _ ≤ 1 at hd
  rw [favg_eq, div_le_one (by positivity)] at hd
  have h : r.Y (fun _ => d) σ x ≤ √(Fintype.card r.lab) :=
    le_sqrt_of_sq_le
      ((Finset.single_le_sum (f := fun x => r.Y (fun _ => d) σ x ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans hd)
  rw [Y, posLog_apply, log_mul hz (exp_pos _).ne', log_exp] at h
  linarith [le_trans (le_max_right ..) h]

/-- Minimum subject also to mean nonnegative. Embeddings formulation;
can even attain with D dependent only on place (equal values whenever
the norms agree). -/
theorem exists_least_cost :
    ∃ D, r.Moment D ∧ 0 ≤ favg D ∧
      (∀ D', r.Moment D' → 0 ≤ favg D' → favg D ≤ favg D') ∧
      ∀ σ σ' : r.F →+* ℂ, (∀ x, ‖σ x‖ = ‖σ' x‖) → D σ = D σ' := by
  let f σ := sInf (r.allowances σ)
  have hf σ : IsLeast (r.allowances σ) (f σ) :=
    (r.allowances_closed σ).isLeast_csInf (r.allowances_nonempty σ) (r.allowances_bddBelow σ)
  let c := max 0 (-favg f)
  let D σ := f σ + c
  have mean : favg D = max (favg f) 0 := by
    rw [favg_add f (fun _ => c), favg_const]
    simp [c, add_max]
  refine ⟨D, fun σ => ?_, (le_max_right ..).trans mean.ge, fun D' h' m' => ?_, ?_⟩
  · exact r.allowances_mono σ (le_add_of_nonneg_right (le_max_left ..)) (hf σ).1
  · exact mean.le.trans (max_le (favg_mono fun σ => (hf σ).2 (h' σ)) m')
  · intro σ σ' h
    simp [D,f,allowances,Y,h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading
