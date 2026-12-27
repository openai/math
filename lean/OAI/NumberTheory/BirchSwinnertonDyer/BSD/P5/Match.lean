module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Realizes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.AtomicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Unique.Unique


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory Real Function Metric InnerProductSpace

namespace BSD.P5

open P3.Potential Common Chart


variable {S₀ : Finset Nat.Primes} {E : Euler Nat.Primes} {σ : ℝ}
  {Φ : Finset Nat.Primes → ℂ → ℝ}

private lemma discrepancy_zero (hE : E.Good σ) (he : Enlarge S₀ E Φ) (hn : Normalized (Φ S₀))
    (hr : Rapid S₀ Φ) {s : ℝ} (hs : 0 ≤ s) (hright : ∀ z ∈ region s, σ + 2 ≤ z.re)
    {h : ℂ → ℝ} (hh : HarmonicOnNhd h (region s))
    (hae : AEOn h (fun w => restore E (Φ S₀) S₀ w - log ‖E.L w‖) (region s)) :
    EqOn h 0 (region s) := by
  obtain ⟨K, hK, bound⟩ := unit_bound hE he hh hae
  obtain ⟨β, hb, hd⟩ := hr
  refine Unique.harmonic (β := min β (1/2)) hs (by positivity)
    ((min_le_right ..).trans_lt (by norm_num)) hh ?_ ?_
  · obtain ⟨C, hC, n, hg⟩ := unit_growth hn
    refine ⟨C+K, by positivity, n, fun z hz => ?_⟩
    have hi := hn.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall z 1)
    refine (bound S₀ (by rfl) z hz hi 0 0
      (fun p _ => (Euler.log_q_pos p).le) le_rfl
      (fun w hw => by rw [add_zero]; exact hright w (hz hw))).trans ?_
    rw [mul_zero, exp_zero, add_mul]
    exact add_le_add (hg z) (mul_le_mul_of_nonneg_left (one_le_pow₀ (by simp)) hK)
  · refine ⟨1+K, by positivity, fun a ha => ?_⟩
    filter_upwards [hd a ha, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2 * (σ + (2+a))))] with T hchoice hT z hz hz'
    obtain ⟨S, hs', hpr, hi, hd⟩ := hchoice
    have hT0 : 0 ≤ (T : ℝ) := by positivity
    have hsub := hz'.trans (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (min_le_left ..) hT0))
    have hr : ∀ w ∈ closedBall z 1, σ + (2+a) ≤ w.re := by
      intro w hw
      have := Complex.re_le_norm (T - w)
      rw [Complex.sub_re, Complex.natCast_re, ← dist_eq_norm, dist_comm] at this
      linarith only [this, mem_closedBall.mp (hz' hw), hT,
        mul_le_mul_of_nonneg_right (min_le_right β (1/2)) hT0]
    have hY : ∀ p : Nat.Primes, p ∉ S → T ≤ log p := fun p hp => by
      contrapose! hp
      exact hpr p (by linarith only [hp, hT0])
    refine (bound S hs' z hz (hi.mono_set hsub) T a hY ha.le hr).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add_left ((abs_mono hi hsub).trans hd) _


theorem realizes_restore (hE : E.Good σ) (he : Enlarge S₀ E Φ)
    (hr : Rapid S₀ Φ) (hn : Normalized (Φ S₀)) (ha : Atomic (Φ S₀))
    (hf : (region (1/2) ∩ support (residue (Φ S₀))).Finite) :
    Realizes (restore E (Φ S₀) S₀) E.L (σ + 1) := by
  have hat := atomic_restore ha E S₀
  refine ⟨hat, ?_, hE.analyticOnNhd_L, fun _ hz => hE.L_ne_zero hz⟩
  have hL : HarmonicOnNhd (fun z => log ‖E.L z‖) {z | σ + 1 < z.re} :=
    fun z hz => (hE.analyticAt_L hz).harmonicAt_log_norm (hE.L_ne_zero hz)
  -- Pick a right chart avoiding singularities
  obtain ⟨M, hM⟩ := (hf.image Complex.re).bddAbove
  obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s : ℝ, 1/2 ≤ s ∧ M+3 ≤ s ∧ σ+5 ≤ s :=
    ⟨max (1/2) (max (M+3) (σ+5)), by simp⟩
  have hs : 0 ≤ s := by linarith only [hs1]
  have hright : ∀ z ∈ region s, σ + 2 ≤ z.re := fun _ hz => by
    linarith only [re_region hz, hs3]
  have hsub : region s ⊆ {z | σ + 1 < z.re} := fun z hz =>
    _root_.Set.mem_ofPred.mpr (by linarith only [hright z hz])
  have hhΦ : HasHarmonicRep (Φ S₀) (region s) := by
    apply (ha.mono (subset_univ _)).hasHarmonicRep (isOpen_region hs)
    intro z hz
    by_contra ne
    have : z.re ≤ M := hM ⟨z, ⟨region_anti hs1 hz, ne⟩, rfl⟩
    linarith only [this, re_region hz, hs2]
  have hhP : HasHarmonicRep (restore E (Φ S₀) S₀) (region s) := by
    rw [restore_eq]
    refine (hhΦ.smul _).sub (.of_harmonic ?_)
    intro z hz
    exact (E.analyticAt_DS S₀ z).harmonicAt_log_norm
      (hE.DS_ne_zero (by linarith only [hright z hz]) S₀)
  obtain ⟨h, hh, hae⟩ := hhP.sub (.of_harmonic (hL.mono hsub))
  have heq := discrepancy_zero hE he hn hr hs hright hh hae.symm
  refine (hat.mono (subset_univ _)).identity (.of_harmonic hL) (isOpen_half _)
    (isPathConnected_half _).isConnected.isPreconnected (isOpen_region hs)
    (by rw [inter_eq_self_of_subset_right hsub]; exact region_nonempty _) ?_
  filter_upwards [hae.trans (AEOn.of_eqOn (isOpen_region hs) heq)] with z hz
  exact sub_eq_zero.mp hz

end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
