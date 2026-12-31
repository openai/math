module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Paying polynomial losses with subpower-budget strict bounds

If each of arbitrarily many steps gives a power gain, a fixed
polynomial loss is negligible in comparison. Also interpolation
between two sizes in an inequality with power slack.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget

set_option autoImplicit false

public section

variable {H x y δ A : Hy ℝ}

theorem exists_decay (hd : δ ≺[subpow 0 H] 1) (ha : A ≲[poly 0 H] 1) :
    ∃ n : ℕ, δ ^ n * A ≺[subpow 0 H] 1 := by
  by_cases h : Huge 0 H
  · obtain ⟨ε, he, he₀, heδ⟩ := h.strict_subpow_iff.mp hd
    obtain ⟨a, ha, hA⟩ := h.bound_poly_iff.mp ha
    obtain ⟨r, hr⟩ := std_zero_iff.mp he
    obtain ⟨b, hb⟩ := std_zero_iff.mp ha
    have hr₀ : 0 < r := by
      obtain ⟨_, he₀, hr⟩ := (he₀.and hr).exists
      exact hr ▸ he₀
    obtain ⟨n, hn⟩ := exists_nat_gt (b / r)
    have hn' : -r * n + b < 0 := by
      rw [neg_mul, neg_add_lt_iff_lt_add, add_zero, mul_comm]
      exact (div_lt_iff₀ hr₀).mp hn
    have h₁ : δ ≲[subpow 0 H] H ^ (-r) := by
      refine .of_abs_le ?_
      filter_upwards [h.pos, hr, heδ] with i h hr hd
      rw [hr, abs_one] at hd
      rw [abs_of_pos (Real.rpow_pos_of_pos h _), Real.rpow_neg h.le]
      rw [← one_div]
      exact (le_div_iff₀' (Real.rpow_pos_of_pos h _)).mpr hd.le
    have h₂ : A ≲[subpow 0 H] H ^ b := by
      refine .of_abs_le ?_
      filter_upwards [hb, hA] with i hb ha
      rw [hb, abs_one, mul_one] at ha
      exact ha.trans (le_abs_self _)
    have g : H ^ (-r * n + b) ≺[subpow 0 H] 1 := by
      simpa only [Real.rpow_zero] using
        (h.rpow_lt_rpow (.const (-r * n + b)) (.const 0)).mpr (.of_forall hn')
    refine ⟨n, fun c => g ((c.trans ((h₁.pow n).mul h₂)).trans (.of_ev_eq ?_))⟩
    filter_upwards [h.pos] with i h
    rw [Real.rpow_add h, Real.rpow_mul_natCast h.le]
  · have hh := ha.mono (poly_le_of_not_huge h (subpow_powers 0 H))
    refine ⟨1, fun c => hd (c.trans ?_)⟩
    simp only [pow_one]
    exact Bound.mul_right .rfl hh

theorem decay (hd : δ ≺[subpow 0 H] 1) (ha : A ≲[poly 0 H] 1)
    (h : ∀ n : ℕ, x ≲[subpow 0 H] δ ^ n * A) :
    x ≺[poly 0 H] 1 := by
  rintro ⟨C, hc, _, hcx⟩
  obtain ⟨n, hn⟩ := exists_decay hd (Bound.mul_left ha ((bound_one _).mpr hc))
  refine hn ?_
  simp only [← mul_assoc]
  refine Bound.trans ?_ ((h n).mul .rfl)
  refine .of_abs_le ?_
  filter_upwards [hcx] with i h
  rw [mul_comm, abs_mul]
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))

variable {b : Budget}

private theorem cancel {z : Hy ℝ} (hz : Ev (z ≠ 0)) (h : z * x ≲[b] z * y) :
    x ≲[b] y := by
  obtain ⟨C, hc, _, h⟩ := h
  refine Budget.of_at _ hc ?_
  filter_upwards [hz, h] with i hz h
  rw [abs_mul, abs_mul, mul_left_comm] at h
  exact le_of_mul_le_mul_left h (abs_pos.mpr hz)

private theorem via_abs (h : Ev (|x| = |y|)) : x ≲[b] y :=
  .of_abs_le (h.mono Eq.le)

/-- We can strictly interpolate (even for zero lower end). -/
theorem StrictBound.between (h : x ≺[b] y) :
    ∃ z : Hy ℝ, x ≺[b] z ∧ z ≺[b] y := by
  by_cases hx : Ev (x ≠ 0)
  · let z : Hy ℝ := Real.sqrt |x * y|
    have he : Ev (|z * z| = |x * y|) :=
      .of_forall (by intro; unfold z; rw [Real.mul_self_sqrt (abs_nonneg _), abs_abs])
    refine ⟨z, fun h₁ => h (cancel hx ((via_abs (he.mono Eq.symm)).trans (h₁.mul h₁))),
      fun h₂ => h (cancel h.nz ((h₂.mul h₂).trans ((via_abs he).trans ?_)))⟩
    exact .of_ev_eq (.of_forall (mul_comm ..))
  · obtain ⟨C, hC, hC₀⟩ := b.exists_eps
    refine ⟨y * C, fun hc => hx (hc.nz ?_), fun hc => hC (cancel h.nz ?_)⟩
    · filter_upwards [h.nz, hC₀] with i hy hc using mul_ne_zero hy hc.ne'
    · simpa only [mul_one] using hc

/-- Restore a precise amplitude in the subpower budget, by testing against
a successor in the family. The family should already have a polynomial
amplitude bound (with a common exponent). -/
theorem restore_amp {I : Type*} (f : I → Hy ℝ)
    (ha : 1 ≲[poly 0 H] A)
    {B : Hy ℝ} (hb : B ≲[poly 0 H] 1)
    (hc : ∀ i, f i ≲[subpow 0 H] B)
    (hstep : ∀ i, ∃ j, f i ^ 2 ≲[subpow 0 H] A * f j)
    (i : I) : f i ≲[subpow 0 H] A := by
  by_contra h
  change A ≺[subpow 0 H] f i at h
  let d : Hy ℝ := A / f i
  have hd : Ev (f i * d = A) := h.nz.mono fun hi => by rw [mul_comm, div_mul_cancel₀ _ hi]
  have hd' : d ≺[subpow 0 H] 1 := fun c => h <| Bound.trans
    (.of_ev_eq (.of_forall (mul_one _).symm)) ((Bound.mul .rfl c).trans (.of_ev_eq hd))
  have go (n : ℕ) : ∃ j, f i ≲[subpow 0 H] d ^ n * f j := by
    induction n with
    | zero => exact ⟨i, .of_ev_eq (.of_forall (by simp))⟩
    | succ n ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨k, hk⟩ := hstep j
      have hdn := hd'.bound.pow n
      simp only [one_pow] at hdn
      have hj' := hj.trans (hdn.mul_left .rfl)
      have hjk : f j ≲[subpow 0 H] d * f k := by
        apply cancel h.nz
        simp only [sq] at hk
        simp only [← mul_assoc]
        exact ((hj'.mul .rfl).trans hk).trans (.mul (.of_ev_eq (hd.mono Eq.symm)) .rfl)
      refine ⟨k, hj.trans ?_⟩
      simpa only [pow_succ, mul_assoc] using (Bound.refl (b := subpow 0 H) (d ^ n)).mul hjk
  refine decay hd' hb (x := f i) ?_ (ha.trans (h.bound.mono (subpow_le_poly ..)))
  intro n
  obtain ⟨j, hj⟩ := go n
  exact hj.trans (.mul .rfl (hc j))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget
