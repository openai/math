module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.RankTerm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Center
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Atomic

/-!
# Zeta calibration
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

open Set Filter MeasureTheory Real Metric Topology InnerProductSpace

namespace BSD.P5

open P3.Potential Common Chart

variable {P : ℂ → ℝ}

lemma right_ae_neBot :
    (𝓝 (0 : ℂ) ⊓ ae (volume.restrict {z : ℂ | 0 < z.re})).NeBot := by
  rw [inf_neBot_iff]
  intro s hs t ht
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hs
  let x : ℂ := ((r/2 : ℝ) : ℂ)
  have hx : x ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hx' : 0 < x.re := by rw [Complex.ofReal_re]; positivity
  have := volume.measure_pos_of_mem_nhds (inter_mem
    (mem_of_superset (isOpen_ball.mem_nhds hx) hr')
    ((isOpen_half _).mem_nhds hx'))
  by_contra h
  have hsub : s ⊆ tᶜ := fun y hys hyt => h ⟨_, hys, hyt⟩
  apply this.ne'
  rw [← Measure.restrict_apply' (isOpen_half _).measurableSet]
  exact measure_mono_null hsub ht

open Polynomial in
lemma Realizes.center_zeta {Z : Euler Nat.Primes}
    (hp : Realizes P Z.L 0)
    (hZ : ∀ p : Nat.Primes, Z p = X - C ((p.val : ℂ)⁻¹)) :
    residue P 0 = -1 ∧ regular P 0 = 0 := by
  let μ := volume.restrict {z : ℂ | 0 < z.re}
  let l := 𝓝 (0 : ℂ) ⊓ ae μ
  have : l.NeBot := right_ae_neBot
  have hr : ∀ᶠ z in l, 0 < z.re :=
    (inf_le_right : l ≤ ae μ) (ae_restrict_mem (isOpen_half _).measurableSet)
  have hs : Tendsto (fun z => 1 + z) l (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · apply Tendsto.mono_left _ inf_le_left
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_id (x := 𝓝 (0 : ℂ))))
    · filter_upwards [hr] with z hz
      simpa using Complex.ne_zero_of_re_pos hz
  refine (hp.atomic.at_point _).eq_of_tendsto (l := l) (inf_le_inf le_rfl ae_restrict_le) ?_
  have ht := (riemannZeta_residue_one.comp hs).norm.log (by simp)
  rw [norm_one, log_one] at ht
  apply ht.congr'
  filter_upwards [hr, hp.matches_log.filter_mono inf_le_right] with z hz he
  simp only [Function.comp_apply]
  rw [add_sub_cancel_left, ← L_eq_riemannZeta hZ hz, norm_mul,
    log_mul (norm_ne_zero_iff.mpr (Complex.ne_zero_of_re_pos hz))
      (norm_ne_zero_iff.mpr (hp.nonzero z hz)), he, sub_zero]
  ring


end BSD.P5

end

noncomputable section

namespace BSD.P6.Interpolation

open Filter Set
open Common P4 P5 P3.Potential Real MeasureTheory
open scoped Topology

open Relative

variable {B : Basin} {S : Finset Nat.Primes}

theorem gamma_of_zeta
    (h : Realizes (restore (GS.Gm ℚ).euler (primary B (GS.Gm ℚ) 1 S) S) (GS.Gm ℚ).euler.L 0) :
    Tendsto (fun z => gamma B S z - log ‖z‖) (ap 0) (𝓝 0) := by
  obtain ⟨hr,hv⟩ := h.center_zeta fun p => GS.euler_Gm (K := ℚ) p
  have ht := (h.atomic 0 trivial).tendsto_regular.mono_left
    (le_inf (ap_le_nhds 0) (ap_le_ae 0))
  rw [hr,hv] at ht
  simpa [gamma, sub_eq_add_neg, add_comm] using ht.neg

theorem Aligned.of_zeta (hd : B.degree (GS.Gm ℚ) = 0)
    (h : Realizes (restore (GS.Gm ℚ).euler (primary B (GS.Gm ℚ) 1 S) S) (GS.Gm ℚ).euler.L 0) :
    Aligned B S := by
  simpa [Aligned, rankTerm, hd] using gamma_of_zeta h

end BSD.P6.Interpolation

end
end OAI.NumberTheory.BirchSwinnertonDyer
