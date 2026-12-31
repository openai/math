module

public import OAI.NumberTheory.Langlands.BlochKato.Sonar
import OAI.NumberTheory.Langlands.BlochKato.Shade.Interaction
import OAI.NumberTheory.Langlands.BlochKato.Eye.Law.Measurable
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Sector test through pings

For an orthogonal pair of states, if pings are nonpositive along
the second generator then the solar distance is exact. Use the
lower side of the interaction trap at small fractions of the
second radius.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab _root_.MeasureTheory _root_.Filter Topology

variable {X : Geo finiteKit} [IsCone X] {A B : Lab finiteKit}

lemma Shade.Law.bubble {d : Shade X} (h : d.Law) (x y : State X A)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (dist x 0 ^ 2 + dist y 0 ^ 2 - d.D x y ^ 2)
      ≤ 2 * d.j x (interp 0 y t) + t^2 * dist y 0 ^ 2 := by
  obtain ⟨F⟩ := h.exists_image A
  have z (u : State X A) : d.D 0 u = dist u 0 := by rw [h.symm, h.norm]
  have v := dist_interp_sq_le (F.pt 0) (F.pt y) (F.pt x) ht ht'
  rw [← h.pt_interp F ((z y).trans (dist_comm ..)) ht ht'] at v
  simp only [F.dist_pt, z] at v
  rw [h.symm, h.symm y x] at v
  have w := (h.trap x (interp 0 y t) one_pos).1
  rw [one_dilate] at w
  linear_combination v + w

namespace Eye.Law

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {e : Eye X Ω} (h : e.Law μ)
include h

theorem integrable_j_fixed (x y : State X A) :
    Integrable (fun ω => (e.shade ω).j x y) μ :=
  .of_bound
    (h.j_aemeasurable aestronglyMeasurable_const aestronglyMeasurable_const).aestronglyMeasurable
    _ (.of_forall fun ω => (h.law ω).abs_j x y)

omit [IsCone X] in
private lemma sq_integrable (x y : State X A) :
    Integrable (fun ω => (e.shade ω).D x y ^ 2) μ :=
  .of_bound ((h.meas_D x y).pow_const 2).aestronglyMeasurable (dist x y ^ 2)
    (.of_forall fun ω => by simpa using (h.law ω).le_sq x y)

private theorem sector (x y : State X A)
    (py : dist x y ^ 2 = dist x 0 ^ 2 + dist y 0 ^ 2)
    (hp : ∀ t, ∫ ω, (e.shade ω).j x (interp 0 y t) ∂μ ≤ 0) :
    ∀ᵐ ω ∂μ, (e.shade ω).D x y = dist x y := by
  let f (ω : Ω) := dist x y ^ 2 - (e.shade ω).D x y ^ 2
  have hf : Integrable f μ := (integrable_const _).sub (h.sq_integrable ..)
  let C := μ.real Set.univ * dist y 0 ^ 2
  have a (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : ∫ ω, f ω ∂μ ≤ t * C := by
    apply le_of_mul_le_mul_left _ ht
    rw [← integral_const_mul]
    have i := (h.integrable_j_fixed x (interp 0 y t)).const_mul 2
    apply (integral_mono (hf.const_mul t)
      (i.add (integrable_const (t^2 * dist y 0 ^ 2))) (fun ω => by
        simpa [f,py] using (h.law ω).bubble x y ht.le ht')).trans
    rw [integral_add' i (integrable_const _), integral_const, integral_const_mul, smul_eq_mul]
    dsimp only [C]
    linear_combination 2 * hp t

  have pos (ω) : 0 ≤ f ω := sub_nonneg.mpr ((h.law ω).le_sq ..)
  have le : ∫ ω, f ω ∂μ ≤ 0 := by
    rw [← zero_mul C]
    have l : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto (l.mul_const C) ?_
    filter_upwards [self_mem_nhdsWithin, l.eventually (ge_mem_nhds one_pos)] with t ht ht'
    exact a t ht ht'

  have eq := (integral_eq_zero_iff_of_nonneg pos hf).mp (le.antisymm (integral_nonneg pos))
  filter_upwards [eq] with ω z
  exact (sq_eq_sq₀ ((h.law ω).nonneg ..) dist_nonneg).mp (sub_eq_zero.mp z).symm

theorem sector_ping (x : State X A)
    (hp : ∀ y : State X B, e.ping μ x y ≤ 0) (y : State X B) :
    ∀ᵐ ω ∂μ, (e.shade ω).D (x ⊗ₑ 0) (0 ⊗ₑ y) = dist (x ⊗ₑ 0) (0 ⊗ₑ y) := by
  apply h.sector
  · rw [dist_tens_sq, dist_tens_zero_sq, dist_tens_zero_sq, dist_comm 0 y]; simp
  · intro t
    rw [← zero_tens_zero, interp_tens, interp_self]
    exact hp _

omit h [IsCone X] in
private theorem pad (x : State X A) (B : Lab finiteKit) :
    dist (x ⊗ₑ (0 : State X B)) 0 = dist x 0 := by
  calc
    _ = dist (x ⊗ₑ (0 : State X B)) (0 ⊗ₑ 0) := by rw [zero_tens_zero]
    _ = _ := dist_tens_tens_right ..

theorem ping_bound (x : State X A) (y : State X B) :
    |e.ping μ x y| ≤ (dist x 0 * dist y 0) * μ.real Set.univ := by
  rw [← Real.norm_eq_abs, ping]
  apply norm_integral_le_of_norm_le_const
  refine .of_forall fun ω => ?_
  rw [Real.norm_eq_abs]
  apply ((h.law ω).abs_j ..).trans_eq
  have r : dist ((0 : State X A) ⊗ₑ y) 0 = dist y 0 :=
    (congrArg (dist _) (zero_tens_zero ..).symm).trans (dist_tens_tens_left ..)
  rw [r, pad]

end Eye.Law
end OAI.NumberTheory.Langlands.BlochKato
