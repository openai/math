module

public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Velocity

/-! # Pointwise consequences of a finite maximal lifespan -/

open OAI.Analysis Calculus.JetBounds HeatKernel
open NormEstimates VectorCalculus

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.BoundedMild

open Set _root_.MeasureTheory Filter
open scoped ContDiff Topology FastNormed FastVector FastLp


variable {ν B T : ℝ} {f : Leb ⊤ R3}

/-- A lower blowup rate for the pointwise velocity, with constant independent of the datum. -/
theorem lower_velocity (hν : 0 < ν) :
    ∃ b > 0, ∀ f {T : ℝ}, lifespan ν f = T → ∀ t ∈ Ioo 0 T,
      ∃ x, b ≤ √(T - t) * ‖velocity ν f t x‖ := by
  obtain ⟨b, hb, rate⟩ := lower hν
  refine ⟨b / 2, half_pos hb, fun f T life t ht => ?_⟩
  have pos := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  by_contra! all
  have bd : ‖solution ν f t‖ ≤ b / 2 / √(T - t) := by
    apply norm_lpTop_le (by positivity)
    filter_upwards [velocity_ae hν ⟨ht.1, by rw [life]; exact EReal.coe_lt_coe ht.2⟩] with x hx
    rw [← hx, le_div_iff₀ pos, mul_comm]
    exact (all x).le
  exact (half_lt_self hb).not_ge ((rate f life t (Ioo_subset_Ico_self ht)).trans
    ((mul_le_mul_of_nonneg_left bd pos.le).trans_eq (mul_div_cancel₀ _ pos.ne')))

/-- The speed exceeds any given bound at all sufficiently late times. -/
theorem eventually_fast (hν : 0 < ν) (life : lifespan ν f = T) (C : ℝ) :
    ∀ᶠ t in 𝓝[<] T, ∃ x, C < ‖velocity ν f t x‖ := by
  obtain ⟨b, hb, rate⟩ := lower_velocity hν
  have cont : Continuous (fun t => √(T - t) * C) := by fun_prop
  have small : ∀ᶠ t in 𝓝 T, √(T - t) * C < b :=
    cont.continuousAt.eventually (gt_mem_nhds (by simpa using hb))
  have pos : 0 < T := by simpa [life] using lifespan_pos hν f
  filter_upwards [Ioo_mem_nhdsLT pos, small.filter_mono nhdsWithin_le_nhds] with t ht lt
  obtain ⟨x, hx⟩ := rate f life t ht
  exact ⟨x, lt_of_mul_lt_mul_left (lt.trans_le hx) (by positivity)⟩

theorem extend_of_bounded (hν : 0 < ν)
    (bound : ∀ t ∈ Ioc 0 T, t < lifespan ν f → ∀ x, ‖velocity ν f t x‖ ≤ B) :
    T < lifespan ν f := by
  by_contra! endTime
  let s := (lifespan ν f).toReal
  have life : lifespan ν f = s :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (by simp) endTime)
      (ne_bot_of_gt (lifespan_pos hν f))).symm
  rw [life, EReal.coe_le_coe_iff] at endTime
  have pos : 0 < s := by simpa [life] using lifespan_pos hν f
  obtain ⟨t, ⟨x, lt⟩, ht⟩ := ((eventually_fast hν life B).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT pos))).exists
  exact lt.not_ge (bound t ⟨ht.1, ht.2.le.trans endTime⟩
    (by rw [life]; exact EReal.coe_lt_coe ht.2) x)

end OAI.MathematicalPhysics.NavierStokes.BoundedMild
