module

public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Packet

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real MeasureTheory Profile
open scoped Classical

theorem Angle.mem_leaf_of_double (a : Angle) {D : Band} {r : ℝ} (h : 2*r ∈ D) :
    r ∈ a.leaf D := by
  rw [Band.mem_iff, leaf_lo, leaf_hi]
  constructor
  · linarith [h.1, mul_pos a.pos D.pos]
  · linarith [h.2, mul_pos a.pos D.hi_pos]

namespace Echo

/-- Common marker depth required for resonance. -/
def depth (D : Band) (p : Nat.Primes) : ℝ :=
  2 / D.lo * (log p.val / p.val)

/-- Profile saved for a matched old marker on band E, from a
current marker on band κ D. -/
def profile (D : Band) (κ : ℝ) (E : Band) (p : Nat.Primes) (r : ℝ) : ℝ :=
  if 2*r ∈ E ∧ 2*r/(κ*p.val) ∈ D then κ * log p.val / r else 0

/-- Amount saved. -/
def amount (D : Band) (κ : ℝ) (E : Band) (p : Nat.Primes) : ℝ :=
  ∫ r, profile D κ E p r ∂logHaar

theorem p_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
theorem logp_pos (p : Nat.Primes) : 0 < log p.val :=
  log_pos (by exact_mod_cast p.property.one_lt)

variable (D : Band) {κ : ℝ} (hk : 0 < κ) (E : Band) (p : Nat.Primes)

theorem depth_pos : 0 < depth D p :=
  mul_pos (div_pos zero_lt_two D.pos) (div_pos (logp_pos p) (p_pos p))

theorem depth_le : depth D p ≤ 2 / D.lo :=
  mul_le_of_le_one_right (div_pos zero_lt_two D.pos).le ((div_le_one (p_pos p)).mpr
    ((log_le_sub_one_of_pos (p_pos p)).trans (sub_le_self _ zero_le_one)))

include hk

theorem profile_nonneg (r : ℝ) : 0 ≤ profile D κ E p r := by
  unfold profile
  split
  · rename_i h
    have : 0 < r := pos_of_mul_pos_right (E.mem_pos h.1) (by norm_num)
    exact (div_pos (mul_pos hk (logp_pos p)) this).le
  · exact le_refl 0

theorem le_depth (r : ℝ) : profile D κ E p r ≤ depth D p := by
  unfold profile
  split
  · rename_i h
    have hp := p_pos p
    have hr : 0 < r := pos_of_mul_pos_right (E.mem_pos h.1) (by norm_num)
    have x := (le_div_iff₀ (mul_pos hk hp)).mp h.2.1
    rw [depth, div_mul_div_comm, div_le_div_iff₀ hr (mul_pos D.pos hp)]
    have := logp_pos p
    linear_combination log p.val * x
  · exact (depth_pos D p).le

theorem le_old (a : Angle) (r : ℝ) :
    profile D κ E p r ≤ (a.leaf E).up 0 (depth D p) r := by
  by_cases h : r ∈ a.leaf E
  · rw [Band.up_of_mem _ _ _ h]
    exact le_max_of_le_right (le_depth D hk E p r)
  · rw [Band.up_of_notMem _ _ _ h, profile, ite_eq_right (fun he => h (a.mem_leaf_of_double he.1))]

theorem le_new (a : Angle) (r : ℝ) :
    profile D κ E p (p.val * r) ≤ (a.leaf (D.scale κ hk)).up 0 (depth D p) r := by
  by_cases h : r ∈ a.leaf (D.scale κ hk)
  · rw [Band.up_of_mem _ _ _ h]
    exact le_max_of_le_right (le_depth D hk E p _)
  · rw [Band.up_of_notMem _ _ _ h, profile, ite_eq_right]
    intro he
    apply h
    apply a.mem_leaf_of_double
    have := p_pos p
    rw [Band.mem_scale,
      show 2*r/κ = 2*(p.val*r)/(κ*p.val) by field_simp]
    exact he.2

theorem low {r : ℝ} (hr : 0 < r) :
    r * profile D κ E p r ≤ κ * log p.val := by
  unfold profile
  split
  · rw [mul_div_cancel₀ _ hr.ne']
  · rw [mul_zero]
    exact (mul_pos hk (logp_pos p)).le

theorem window : Window 0 (profile D κ E p) := by
  have he : IsBand {r : ℝ | 2*r ∈ E} := E.isBand.dilate zero_lt_two
  refine he.window ?_ ?_ (fun r _ => profile_nonneg D hk E p r)
    _ (fun r _ => le_depth D hk E p r)
  · have hd : MeasurableSet {r : ℝ | 2*r/(κ*p.val) ∈ D} :=
      D.measurableSet.preimage (show Measurable (fun r => 2*r/(κ*p.val)) by fun_prop)
    exact Measurable.ite (he.measurable.inter hd)
      (measurable_const.div measurable_id') measurable_const
  · exact fun _ _ h => ite_eq_right fun h' => h h'.1

private theorem rescale (u : ℝ) :
    profile D κ E p (κ*p.val/2*u) =
      if p.val*(κ*u) ∈ E ∧ u ∈ D then log p.val / p.val * (2 * u⁻¹) else 0 := by
  have := p_pos p
  rw [profile, show 2*(κ*p.val/2*u)/(κ*p.val) = u by field_simp,
    show 2*(κ*p.val/2*u) = p.val*(κ*u) by ring]
  split
  · rename_i h
    have := D.mem_pos h.2
    field_simp
  · rfl

/-- Collect echoes over rational primes by testing each frequency. -/
theorem sum_amount (s : Finset Nat.Primes) (B : ℝ)
    (hs : ∀ u ∈ D, B ≤ ∑ p ∈ s.filter (fun p => p.val*(κ*u) ∈ E), log p.val / p.val) :
    B * (2 * D.width) ≤ ∑ p ∈ s, amount D κ E p := by
  let f (p : Nat.Primes) (u : ℝ) := profile D κ E p (κ*p.val/2*u)
  have hc (p : Nat.Primes) : 0 < κ*p.val/2 := div_pos (mul_pos hk (p_pos p)) zero_lt_two
  have hi (p : Nat.Primes) (_ : p ∈ s) : Integrable (f p) logHaar :=
    (logHaar_integrable_mul (hc p) _).mpr
      (by simpa only [sub_zero] using (window D hk E p).logIntegrable)
  calc
    _ = ∫ u, (D : Set ℝ).indicator (fun u => B * (2*u⁻¹)) u ∂logHaar := by
      rw [integral_indicator D.measurableSet, integral_const_mul, integral_const_mul,
        D.integral_inv]
    _ ≤ ∫ u, ∑ p ∈ s, f p u ∂logHaar := by
      refine integral_mono ((integrable_indicator_iff D.measurableSet).mpr
        ((D.integrable_inv.const_mul _).const_mul _)) (integrable_finsetSum s hi) ?_
      intro u
      by_cases hu : u ∈ (D : Set ℝ)
      · rw [Set.indicator_of_mem hu]
        have := D.mem_pos hu
        refine (mul_le_mul_of_nonneg_right (hs u hu) (by positivity)).trans_eq ?_
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [f, rescale D hk, show u ∈ D from hu, and_true]
      · rw [Set.indicator_of_notMem hu]
        exact Finset.sum_nonneg fun p _ => profile_nonneg D hk E p _
    _ = _ := by
      rw [integral_finsetSum s hi]
      exact Finset.sum_congr rfl fun p _ => logHaar_integral_mul (hc p) (profile D κ E p)

end Echo
end OAI.NumberTheory.Beal
