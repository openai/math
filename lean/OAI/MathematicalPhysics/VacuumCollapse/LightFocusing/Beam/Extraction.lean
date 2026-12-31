module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Background
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Sharp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Energy.RenderLebesgue
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# From the asymptotic construction to the sequence

We only diagonalize countably many accuracy and moment tests.
Weak convergence for *all* dual tests then follows in ordinary analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set MeasureTheory Filter Optic
open scoped Topology Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

/-! ## Weak convergence from uniform convergence and gradient moments

Test against smooth functions supported in the interior. Integrate by
parts, then use density. -/

section Weak
open SmoothBranching.Extensions

variable {K : Set X}

-- Even moments suffice against any L^Q test.

lemma chooseMoment {Q : ENNReal} (hQ : 1 < Q) :
    ∃ k : ℕ, 0 < k ∧ ∃ q : ENNReal, q ≤ Q ∧ q ≠ ⊤ ∧ q.HolderConjugate ↑(2 * k) := by
  let P := Q.conjExponent
  have : Q.HolderConjugate P := .conjExponent hQ.le
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt P Q).mpr hQ).ne
  let p : ENNReal := ↑(2 * (k + 1))
  let q := p.conjExponent
  have hP : P < p := hk.trans (Nat.cast_lt.mpr (by omega))
  have hp := (ENNReal.HolderConjugate.one_le P Q).trans_lt hP
  have : p.HolderConjugate q := .conjExponent hp.le
  refine ⟨k + 1, Nat.succ_pos _, q, ENNReal.inv_le_inv.mp ?_,
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne,
    inferInstanceAs (q.HolderConjugate p)⟩
  rw [← ENNReal.HolderConjugate.one_sub_inv P Q, ← ENNReal.HolderConjugate.one_sub_inv p q]
  exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr hP.le) 1

variable (hK : IsCompact K)
include hK

lemma boxLp {v : X → ℝ} (hc : ContinuousOn v K) (p : ENNReal) :
    MemLp v p (volume.restrict K) := by
  have := isFiniteMeasure_restrict.mpr (hK.measure_lt_top (μ := volume)).ne
  obtain ⟨C, h⟩ := hK.exists_bound_of_continuousOn hc
  exact MemLp.of_bound (hc.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono h)

/-- To show weak convergence it suffices to bound the moments
and handle interior smooth tests (or all smooth tests supported in K). -/
lemma testLp (conv : Convex ℝ K)
    {v : ℕ → X → ℝ} (hc : ∀ n, ContinuousOn (v n) K)
    (hm : ∀ k : ℕ, 0 < k → ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ᶠ n in atTop,
      eLpNorm (v n) ↑(2 * k) (volume.restrict K) ≤ M)
    (hs : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ K →
      Tendsto (fun n => ∫ x in K, ψ x * v n x) atTop (𝓝 0)) :
    WeakZero K v := by
  intro Q hQ φ hφ
  obtain ⟨k, hk, q, hq, hf, hconj⟩ := chooseMoment hQ
  let p : ENNReal := ↑(2 * k)
  have : q.HolderConjugate p := hconj
  let μ := volume.restrict K
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hqφ : MemLp φ q μ := hφ.mono_exponent hq
  have hv n : MemLp (v n) p μ := boxLp hK (hc n) _
  have hi n : Integrable (fun x => φ x * v n x) μ := hqφ.integrable_mul (hv n)
  refine ⟨hi, EMetric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨M, hM, hm⟩ := hm k hk

  -- Approximate by an interior smooth test to precision δ.
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * M + ENNReal.ofReal δ < ε := by
    have h := ENNReal.tendsto_ofReal (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) _)
    have hp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    have hl := (ENNReal.Tendsto.mul_const h (Or.inr hM)).add h
    rw [ENNReal.ofReal_zero, zero_mul, add_zero] at hl
    exact (hp.and (hl.mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hε))).exists
  have e : volume.restrict (interior K) = volume.restrict K :=
    Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (conv.addHaar_frontier _))
  obtain ⟨ψ, cs, -, ss, he⟩ := Energy.smooth_dense isOpen_interior
    (μ := volume) (lt_of_le_of_lt (measure_mono interior_subset) hK.measure_lt_top).ne
    (ENNReal.HolderConjugate.one_le q p) hf (f := φ) (by rw [e]; exact hqφ) hδ
  rw [e] at he
  have hψ := boxLp hK cs.continuous.continuousOn q

  -- Use convergence on that test, and Hölder on the error.
  have hl := EMetric.tendsto_nhds.mp (hs ψ cs (ss.trans interior_subset)) _ (ENNReal.ofReal_pos.mpr hδ)
  refine (hm.and hl).mono ?_
  rintro n ⟨hn, hs⟩
  refine (edist_triangle _ _ _).trans_lt ((add_le_add ?_ hs.le).trans_lt hδ')
  have hj : Integrable (fun x => ψ x * v n x) μ := hψ.integrable_mul (hv n)
  rw [edist_eq_enorm_sub, ← integral_sub (hi n) hj]
  simp_rw [← sub_mul]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have meas := (hqφ.sub hψ).aestronglyMeasurable.mul (hv n).aestronglyMeasurable
  rw [← eLpNorm_one_eq_lintegral_enorm (f := fun x => (φ x - ψ x) * v n x) meas]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := q) (q := p)
    (hqφ.sub hψ).aestronglyMeasurable (hv n).aestronglyMeasurable).trans (mul_le_mul' he hn)

private lemma boxNorm {v : X → ℝ} (cv : ContinuousOn v K) {k : ℕ} (hk : 0 < k) :
    eLpNorm v k (volume.restrict K) = eLpNorm' v k (volume.restrict K) := by
  rw [eLpNorm_eq_eLpNorm' (by positivity) (by simp) (boxLp hK cv k).aestronglyMeasurable,
    ENNReal.toReal_natCast]

/-- Only the majorant needs to be continuous. Using the lower integral
here gives the moment bound even for a nonmeasurable minorant. -/
lemma momentBound {v w : ℕ → X → ℝ}
    (cw : ∀ n, ContinuousOn (w n) K)
    (hv : ∀ n, ∀ x ∈ K, |v n x| ≤ w n x)
    {k : ℕ} (hk : 0 < k) {C : ℝ}
    (hm : ∀ᶠ n in atTop, (∫ x in K, |w n x| ^ k) ≤ C) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ᶠ n in atTop, eLpNorm' (v n) k (volume.restrict K) ≤ M := by
  refine ⟨ENNReal.ofReal (C ^ (k : ℝ)⁻¹), ENNReal.ofReal_ne_top, hm.mono ?_⟩
  intro n hn
  refine (eLpNorm'_mono_ae (g := w n) (Nat.cast_nonneg _) ((ae_restrict_mem hK.measurableSet).mono
    fun x hx => (hv n x hx).trans (le_abs_self _))).trans ?_
  have g := boxLp hK (cw n) k
  rw [← boxNorm hK (cw n) hk, g.eLpNorm_eq_integral_rpow_norm (by positivity) (by simp),
    ENNReal.toReal_natCast]
  simp_rw [Real.rpow_natCast]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) hn (by positivity))

/-- Weak convergence of first derivatives, via integration by parts
against smooth tests then Hölder. -/
lemma gradient (conv : Convex ℝ K) {u : ℕ → X → Mat 4 4}
    (cu : ∀ n, ∀ x ∈ K, ContDiffAt ℝ ∞ (u n) x)
    (hu : TendstoUniformlyOn u 0 atTop K)
    {h} (wave : AtWavelength K h u) (i j l : Fin 4) :
    WeakZero K (fun n x => pd i (u n) x j l) := by
  let L := (Matrix.entryLinearMap ℝ ℝ j l).toContinuousLinearMap
  have cd n : ContinuousOn (pd i (u n)) K :=
    fun x hx => ((cu n x hx).pd i (by decide : (0 : ℕ∞ω)+1 ≤ ∞)).continuousAt.continuousWithinAt
  have cv n := L.continuous.comp_continuousOn (cd n)
  refine testLp hK conv cv ?_ ?_
  · intro k hk
    obtain ⟨_, he, hm⟩ := wave
    obtain ⟨_, hb⟩ := hm k
    obtain ⟨M, fin, bound⟩ := momentBound hK (fun n => (he n).cont)
      (fun n => (he n).first i j l) (by positivity) hb
    refine ⟨M, fin, bound.mono fun n hn => ?_⟩
    erw [boxNorm hK (cv n) (by positivity)]
    exact hn
  -- Smooth test. We integrate by parts, using that all the relevant
  -- products are supported in K and continuous there.
  intro ψ cs hs
  have c n : ContinuousOn (L ∘ u n) K :=
    L.continuous.comp_continuousOn fun x hx => (cu n x hx).continuousAt.continuousWithinAt
  have cdψ : Continuous (pd i ψ) := (cs.pd i (by decide : (0 : ℕ∞ω)+1 ≤ ∞)).continuous
  have hd : Function.support (pd i ψ) ⊆ K := by
    intro x hx
    apply hs
    by_contra h
    exact hx (by rw [(notMem_tsupport_iff_eventuallyEq.mp h).pd_eq, pd_zero])
  have hψ := (subset_tsupport ψ).trans hs
  have hm {f g : X → ℝ} (hf : Continuous f) (hg : ContinuousOn g K)
      (s : Function.support f ⊆ K) : Integrable (fun x => f x * g x) :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_left _ _).trans s)).mp
        ((hf.continuousOn.mul hg).integrableOn_compact hK)

  -- Integral of undifferentiated metric increment.
  have tend : Tendsto (fun n => ∫ x in K, pd i ψ x * L (u n x)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ in K, (0 : ℝ) from by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖pd i ψ x‖)
      (.of_forall fun n => (hm cdψ (c n) hd).integrableOn.aestronglyMeasurable)
      ?_ (cdψ.norm.continuousOn.integrableOn_compact hK) ?_
    · refine (Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one).mono fun n hn =>
        (ae_restrict_mem hK.measurableSet).mono fun x hx => ?_
      have hh := hn x hx
      rw [Pi.zero_apply, dist_zero_left] at hh
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((Matrix.norm_entry_le_entrywise_sup_norm (u n x) (i := j) (j := l)).trans hh.le)
    · refine (ae_restrict_mem hK.measurableSet).mono fun x hx => ?_
      simpa using (tendsto_const_nhds (x := pd i ψ x)).mul
        (L.continuous.continuousAt.tendsto.comp (hu.tendsto_at hx))

  replace tend := tend.neg
  rw [neg_zero] at tend
  refine tend.congr ?_
  intro n
  have extend {f g : X → ℝ} (s : Function.support f ⊆ K) :
      ∫ x in K, f x * g x = ∫ x, f x * g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      fun _ h => mul_eq_zero_of_left (by_contradiction fun e => h (s e)) _
  rw [extend hd, extend hψ]
  exact (integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) L)
    (f := ψ) (g := u n) (v := Pi.single i 1)
    (hm cdψ (c n) hd) (hm cs.continuous (cv n) hψ) (hm cs.continuous (c n) hψ)
    (fun x _ => cs.differentiable (by decide) x)
    (fun x hx => (cu n x (hs hx)).differentiableAt (by decide))).symm

end Weak

/-! ## One run of the construction

Interface before diagonal extraction. Some conclusions here are
external (using the nonstandard asymptotic language) and must be
converted to countably many internal tests. -/

open Pack SmoothBranching.Ultra SmoothBranching.Stat

variable {Y : Mfd 3} [Pack Y]

public section

structure Success [Freq] (g : MetricField Y) (D : Set Y) (m : Hy (MetricField Y)) : Prop where
  vacuum : Ev (Vacuum m ∧ SameOutside D g m)
  report (i : Disk Y) : Law.Report (precinct i) (formula g i) (formula m i)

class RunAPI : Prop where
  run {Y : Mfd 3} [Pack Y] [Freq] [Later] {g : MetricField Y} {D : Set Y} (a : Auxiliary Y) :
    Matches g a → OnStage g → IsOpen D → a.fuel ⊆ D →
    ∃ m, Success g D m

end

/-! ## Extracting the sequence -/

lemma convex_core (i : Disk Y) : Convex ℝ (core i) := by
  change Convex ℝ ((txCLE 3).symm ⁻¹' (band ×ˢ closedDisk i (1 / 4)))
  exact ((convex_Icc 0 1).prod (convex_closedBall _ _)).linear_preimage
    (txCLE 3).symm.toLinearMap

lemma diagonal {P : Hy Prop} (h : Ev P) (Q : ℕ → Hy Prop) (hq : ∀ k, Ev (Q k)) :
    ∃ s : ℕ → UIdx, (∀ n, @P (s n)) ∧ ∀ k, ∀ᶠ n in atTop, @Q k (s n) := by
  have step (n : ℕ) : ∃ i, @P i ∧ ∀ k : Fin (n + 1), @Q k i :=
    (h.and (q := ∀ k : Fin (n + 1), Q k) (eventually_all.mpr fun _ => hq _)).exists_point
  choose s hs using step
  exact ⟨s, fun n => (hs n).1, fun k =>
    (eventually_ge_atTop k).mono fun n hn => (hs n).2 ⟨k, Nat.lt_succ_of_le hn⟩⟩

lemma some_k {ε : ℝ} (he : 0 < ε) : ∃ k, tol k < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
  rw [one_div] at hk
  exact ⟨k, hk⟩

variable {g : MetricField Y} {D : Set Y} {m : Hy (MetricField Y)}

def moment (i : Disk Y) (w : X → ℝ) (k : ℕ) : ℝ :=
  ∫ x in core i, |w x| ^ (2 * k)

lemma weights [Freq] (s : Success g D m) (i : Disk Y) :
    ∃ w : Hy (X → ℝ), ∃ C : ℕ → ℝ,
      Ev (Envelope (core i) Freq.N⁻¹ (formula m i - formula g i) w) ∧
      ∀ k, Ev (moment i w k ≤ C k) := by
  obtain ⟨w, he, hm⟩ := (s.report i).envelope
    (closedDisk_compact ..) quarter_precinct
  have hc k : ∃ c, Ev (moment i w k ≤ c) := by
    obtain ⟨_, -, h⟩ := hm k
    exact ⟨_, h.mono fun h => (le_abs_self _).trans h⟩
  choose C hC using hc
  exact ⟨_, C, he, hC⟩

lemma close [Freq] (s : Success g D m) (i : Disk Y) (k : ℕ) :
    Ev (∀ x ∈ core i, dist (formula g i x) (formula m i x) < tol k) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have hp : 0 < tol k := by unfold tol; positivity
  refine (((s.report i).close (Optic.Halo.of_plank (closedDisk_compact ..)
    quarter_precinct hx)).strict.lt_mul hp).mono fun h => ?_
  rw [abs_one, mul_one] at h
  rw [dist_comm, dist_eq_norm]
  exact (le_abs_self _).trans_lt h

lemma optics [Kernel.CorrectorAPI] [AgreesAPI] [Freq] (hg : OnStage g) (s : Success g D m) :
    ∀ k : ℕ, Ev (Agrees g m Freq.N⁻¹ k) := by
  have hv := s.vacuum.mono (fun h => h.1.toOnStage)
  have scene (i : Disk Y) : Scene (precinct i) (formula g i) (formula m i) := {
    op := precinct_open i
    background := Optic.regular hg i
    smooth := hv.mono (fun h => Optic.regular h i)
    vacuum := s.vacuum.mono (fun h _ hz => h.1.zero (precinct_box hz))
    close := (s.report i).close
  }
  exact AgreesAPI.agrees hg hv scene
    (fun i => Kernel.CorrectorAPI.corrector (scene i) (s.report i).law)

lemma extract [Kernel.CorrectorAPI] [AgreesAPI] [Freq] (hg : OnStage g) (s : Success g D m) :
    ∃ h g', Realization g D h g' := by
  choose w C hw hc using weights s
  have hp : Ev (0 < Freq.N⁻¹) := Freq.huge.pos.mono fun h => inv_pos.mpr h
  let test (k : ℕ) : Hy Prop :=
    Freq.N⁻¹ < tol k ∧ Agrees g m Freq.N⁻¹ k ∧ ∀ i, moment i (w i) k ≤ C i k ∧
      ∀ x ∈ core i, dist (formula g i x) (formula m i x) < tol k
  have ht k : Ev (test k) := by
    refine ev_and.mpr ⟨(Freq.huge _ (Std.const ((k : ℝ) + 1))).mono ?_, ?_⟩
    · exact fun h => inv_strictAnti₀ (by positivity) h
    exact (optics hg s k).and (eventually_all.mpr fun i => (hc i k).and (close s i k))
  have he : Ev (∀ i, Envelope (core i) Freq.N⁻¹ (formula m i - formula g i) (w i)) :=
    eventually_all.mpr hw
  -- Extract; the Ev conclusions above give all required tests.
  obtain ⟨j, hb, ok⟩ := diagonal ((hp.and s.vacuum).and he) test ht
  let h n := (@Freq.N _ (j n))⁻¹
  let g' n := @m (j n)
  have pos n : 0 < h n := (hb n).1.1
  have hu i : TendstoUniformlyOn (fun n => formula (g' n) i) (formula g i) atTop (core i) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := some_k hε
    exact (ok k).mono fun n hn x hx => ((hn.2.2 i).2 x hx).trans hk
  have wave i : AtWavelength (core i) h (fun n => formula (g' n) i - formula g i) :=
    ⟨fun n => @w i (j n), fun n => (hb n).2 i,
      fun k => ⟨C i k, (ok k).mono fun n hn => (hn.2.2 i).1⟩⟩
  refine ⟨h, g', {
    pos := pos
    to_zero := ?_
    vacuum n := (hb n).1.2.1
    initial n := (hb n).1.2.2
    uniform := hu
    weak := ?_
    wavelength := wave
    optics k := (ok k).mono fun _ hn => hn.2.1
  }⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := some_k hε
    refine (ok k).mono fun n hn => ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos (pos n)]
    exact hn.1.trans hk
  · intro i
    refine gradient (compact_core i) (convex_core i) ?_ ?_ (wave i)
    · exact fun n x hx =>
        ((hb n).1.2.1.cd (core_box hx).2).sub (hg.cd (core_box hx).2)
    · simpa only [Metric.tendstoUniformlyOn_iff, dist_zero_left, dist_eq_norm_sub',
        Pi.zero_apply, sub_zero, Pi.sub_apply] using hu i

public theorem realization_of_matches [Kernel.CorrectorAPI] [AgreesAPI] [RunAPI]
    {a : Auxiliary Y} (hm : Matches g a) (hg : OnStage g)
    (hd : IsOpen D) (hf : a.fuel ⊆ D) :
    ∃ h g', Realization g D h g' := by
  have hh := huge_fresh (k := 2)
  let : Freq := ⟨_, hh.of_level (by decide)⟩
  have : Later := ⟨hh⟩
  obtain ⟨_, s⟩ := RunAPI.run a hm hg hd hf
  exact extract hg s

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
