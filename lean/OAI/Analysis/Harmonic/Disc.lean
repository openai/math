module

public import OAI.Analysis.Harmonic.Poisson
public import OAI.Analysis.Harmonic.CircleMeasure

/-!
# Disc automorphisms; representation of Poisson by averaging after change of center

Automorphism facts adapted (extended to the closed disk) from private T in
`Curves.Localization.Uniformization`.
-/

@[expose] public section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter InnerProductSpace
open scoped Topology ComplexConjugate

def discSwap (a z : ℂ) : ℂ := (a - z) / (1 - conj a * z)

namespace discSwap

variable {a z : ℂ}

@[simp] theorem at_zero (a : ℂ) : discSwap a 0 = a := by simp [discSwap]
@[simp] theorem at_self (a : ℂ) : discSwap a a = 0 := by simp [discSwap]
@[simp] theorem zero (z : ℂ) : discSwap 0 z = -z := by simp [discSwap]

theorem denom (ha : a ∈ ball 0 1) (hz : z ∈ closedBall 0 1) :
    1 - conj a * z ≠ 0 := by
  have h : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)).trans_lt
      (mem_ball_zero_iff.mp ha)
  exact sub_ne_zero.mpr (fun e ↦ (show ‖(1:ℂ)‖ = 1 from norm_one).not_lt
    (by rwa [e]))

private theorem gap :
    ‖1 - conj a * z‖ ^ 2 - ‖a - z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_sub, map_one, map_mul,
    Complex.normSq_conj, starRingEnd_self_apply, one_mul]
  ring

theorem maps_ball (ha : a ∈ ball 0 1) :
    MapsTo (discSwap a) (ball 0 1) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff, discSwap, norm_div,
    div_lt_one (norm_pos_iff.mpr (denom ha (ball_subset_closedBall hz)))]
  have hp {w : ℂ} (hw : w ∈ ball 0 1) : 0 < 1 - ‖w‖ ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw) (by decide))
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    (sub_pos.mp (gap.symm ▸ mul_pos (hp ha) (hp hz)))

theorem maps_sphere (ha : a ∈ ball 0 1) :
    MapsTo (discSwap a) (sphere 0 1) (sphere 0 1) := by
  intro z hz
  have hn := norm_ne_zero_iff.mpr (denom ha (sphere_subset_closedBall hz))
  rw [mem_sphere_zero_iff_norm, discSwap, norm_div, div_eq_one_iff_eq hn]
  have h := gap (a := a) (z := z)
  rw [mem_sphere_zero_iff_norm.mp hz, one_pow, sub_self, mul_zero, sub_eq_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm

theorem maps_closedBall (ha : a ∈ ball 0 1) :
    MapsTo (discSwap a) (closedBall 0 1) (closedBall 0 1) := by
  intro z hz
  rcases (mem_closedBall.mp hz).lt_or_eq with hz | hz
  · exact ball_subset_closedBall (maps_ball ha hz)
  · exact sphere_subset_closedBall (maps_sphere ha hz)

theorem twice (ha : a ∈ ball 0 1) (hz : z ∈ closedBall 0 1) :
    discSwap a (discSwap a z) = z := by
  rw [discSwap, div_eq_iff (denom ha (maps_closedBall ha hz))]
  have h : a - z = discSwap a z * (1 - conj a * z) := (div_eq_iff (denom ha hz)).mp rfl
  linear_combination h

theorem analytic (ha : a ∈ ball 0 1) :
    AnalyticOnNhd ℂ (discSwap a) (closedBall 0 1) := by
  intro z hz
  unfold discSwap
  fun_prop (disch := exact denom ha hz)

theorem continuousOn :
    ContinuousOn (Function.uncurry discSwap) (ball 0 1 ×ˢ closedBall 0 1) := by
  unfold Function.uncurry discSwap
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun p hp ↦ denom hp.1 hp.2)

def circle (a : ℂ) (ha : a ∈ ball 0 1) : C(Circle, Circle) :=
  ⟨fun z ↦ ⟨discSwap a z, maps_sphere ha z.property⟩,
    ((analytic ha).continuousOn.comp_continuous (show Continuous (fun z : Circle ↦ (z:ℂ)) from continuous_subtype_val)
      (fun z ↦ sphere_subset_closedBall z.property)).subtype_mk _⟩

@[simp] theorem coe_circle (ha : a ∈ ball 0 1) (z : Circle) :
    ((circle a ha z : Circle) : ℂ) = discSwap a z := rfl

@[simp] theorem circle_twice (ha : a ∈ ball 0 1) (z : Circle) :
    circle a ha (circle a ha z) = z :=
  Subtype.ext (twice ha (sphere_subset_closedBall z.property))

theorem continuous_circle : Continuous (fun a : ball (0 : ℂ) 1 ↦ circle a a.property) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  apply Continuous.subtype_mk
  exact continuousOn.comp_continuous
    (show Continuous (fun p : ball (0 : ℂ) 1 × Circle ↦ ((p.1:ℂ), (p.2:ℂ))) by fun_prop)
    (fun p ↦ ⟨p.1.property, sphere_subset_closedBall p.2.property⟩)

end discSwap

/-- General change-of-center mean formula. -/
theorem poisson_eq_avg {f : ℂ → ℝ} {φ : ℂ → ℂ} {c c' : ℂ} {r r' : ℝ}
    (hr' : 0 < r') (hf : ContinuousOn f (sphere c r))
    (hφ : DiffContOnCl ℂ φ (ball c' r'))
    (hm : MapsTo φ (ball c' r') (ball c r))
    (hs : MapsTo φ (sphere c' r') (sphere c r)) :
    poisson f c r (φ c') = circleAverage (f ∘ φ) c' r' := by
  obtain ⟨G, hG, he⟩ := poisson.exists_real_part hf
  have ha : HarmonicContOnCl (poisson f c r ∘ φ) (ball c' r') := by
    constructor
    · intro z hz
      apply (harmonicAt_congr_nhds (f₂ := fun w ↦ (G (φ w)).re) ?_).mpr
      · exact (hG.comp (hφ.1.analyticOnNhd isOpen_ball) hm z hz).harmonicAt_re
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (he _ (hm hw)).symm
    · refine (poisson.continuousOn hf).comp hφ.2 (fun z hz ↦ ?_)
      rcases (mem_closedBall.mp (closure_ball_subset_closedBall hz)).lt_or_eq with hz | hz
      · exact ball_subset_closedBall (hm hz)
      · exact sphere_subset_closedBall (hs hz)
  refine (InnerProductSpace.HarmonicContOnCl.circleAverage_eq (R := r') (f := poisson f c r ∘ φ) (c := c')
    (by rwa [abs_of_pos hr'])).symm.trans ?_
  exact circleAverage_congr_sphere (by rw [abs_of_pos hr']; exact fun _ hz ↦ poisson.of_sphere (hs hz))

theorem poisson_eq_swap_avg {a : ℂ} (ha : a ∈ ball 0 1)
    {f : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 1)) :
    poisson f 0 1 a = circleAverage (f ∘ discSwap a) 0 1 := by
  simpa only [discSwap.at_zero] using poisson_eq_avg zero_lt_one hf
    ⟨(discSwap.analytic ha).differentiableOn.mono ball_subset_closedBall,
      (discSwap.analytic ha).continuousOn.mono closure_ball_subset_closedBall⟩
    (discSwap.maps_ball ha) (discSwap.maps_sphere ha)

def discMove (a z : ℂ) : ℂ := discSwap a (-z)

namespace discMove

variable {a z : ℂ}

@[simp] theorem zero (z : ℂ) : discMove 0 z = z := by simp [discMove]

@[simp] theorem at_zero (a : ℂ) : discMove a 0 = a := by simp [discMove]

theorem maps_ball (ha : a ∈ ball 0 1) :
    MapsTo (discMove a) (ball 0 1) (ball 0 1) :=
  fun _ hz ↦ discSwap.maps_ball ha (by simpa using hz)

theorem maps_closedBall (ha : a ∈ ball 0 1) :
    MapsTo (discMove a) (closedBall 0 1) (closedBall 0 1) :=
  fun _ hz ↦ discSwap.maps_closedBall ha (by simpa using hz)

theorem maps_sphere (ha : a ∈ ball 0 1) :
    MapsTo (discMove a) (sphere 0 1) (sphere 0 1) :=
  fun _ hz ↦ discSwap.maps_sphere ha (by simpa using hz)

theorem analytic (ha : a ∈ ball 0 1) :
    AnalyticOnNhd ℂ (discMove a) (closedBall 0 1) :=
  (discSwap.analytic ha).comp analyticOnNhd_id.neg (fun _ hz ↦ by simpa using hz)

theorem diffContOnCl (ha : a ∈ ball 0 1) : DiffContOnCl ℂ (discMove a) (ball 0 1) :=
  ⟨(analytic ha).differentiableOn.mono ball_subset_closedBall,
    (analytic ha).continuousOn.mono closure_ball_subset_closedBall⟩

theorem inv (ha : a ∈ ball 0 1) (hz : z ∈ closedBall 0 1) :
    discMove (-a) (discMove a z) = z := by
  unfold discMove
  rw [show ∀ w, discSwap (-a) (-w) = -discSwap a w from fun w ↦ by
    unfold discSwap
    rw [show -a - -w = -(a - w) by ring, neg_div, map_neg, neg_mul_neg]]
  rw [discSwap.twice ha (by simpa using hz), neg_neg]

def circle (a : ℂ) (ha : a ∈ ball 0 1) : C(Circle, Circle) :=
  (discSwap.circle a ha).comp ⟨(fun z ↦ -z), by fun_prop⟩

@[simp] theorem coe_circle (ha : a ∈ ball 0 1) (z : Circle) :
    ((circle a ha z : Circle) : ℂ) = discMove a z := rfl

theorem continuous_circle : Continuous (fun a : ball (0 : ℂ) 1 ↦ circle a a.property) :=
  discSwap.continuous_circle.compCM continuous_const

end discMove

theorem poisson_eq_move_avg {a : ℂ} (ha : a ∈ ball 0 1)
    {f : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 1)) :
    poisson f 0 1 a = circleAverage (f ∘ discMove a) 0 1 := by
  simpa only [discMove.at_zero] using poisson_eq_avg zero_lt_one hf
    (discMove.diffContOnCl ha) (discMove.maps_ball ha) (discMove.maps_sphere ha)

end OAI.Analysis.Harmonic
