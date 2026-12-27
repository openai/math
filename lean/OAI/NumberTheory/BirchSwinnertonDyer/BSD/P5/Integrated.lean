module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Growth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.More
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Consequences of Euler comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
open Common P3.Potential Behavior
open Set Filter Real Function MeasureTheory InnerProductSpace Metric
open scoped Topology

namespace Realizes

variable {P : ℂ → ℝ} {L : ℂ → ℂ} {σ : ℝ}

/-- Harmonic representative off a locally finite set, finite on
the chart region. -/

lemma exceptional (h : Realizes P L σ) :
    ∃ E : Set ℂ,
      (∀ K, IsCompact K → (K ∩ E).Finite) ∧
      (Chart.region (1/2) ∩ E).Finite ∧
      HarmonicOnNhd (regular P) Eᶜ ∧
      P =ᵐ[volume] regular P ∧
      ∀ z, σ < z.re → z ∉ E ∧ regular P z = log ‖L z‖ := by
  refine ⟨_, (fun _ hK => h.atomic.finite_residues hK (subset_univ _)),
    h.finite_chart, (fun z hz => (h.atomic.at_point z).harmonic_regular_iff.mpr
      (by simpa using hz)),
    h.atomic.ae_regular_univ, fun z hz => ⟨by simp [h.residue_eq hz], h.regular_eq hz⟩⟩

lemma mono (h : Realizes P L σ) {τ} (hle : σ ≤ τ) :
    Realizes P L τ :=
  let hs := show {z : ℂ | τ < z.re} ⊆ {z : ℂ | σ < z.re} from fun _ hz => hle.trans_lt hz
  ⟨h.atomic, h.matches_log.mono hs, h.analytic.mono hs, fun z hz => h.nonzero z (hs hz)⟩

/-- For a quotient (finite list, arbitrary integer multiplicities).
If the functions are realized on different half-planes, first restrict
to the common half-plane via `mono`. -/
lemma quotient {ι : Type*} [Fintype ι] {P : ι → ℂ → ℝ} {L : ι → ℂ → ℂ}
    (h : ∀ i, Realizes (P i) (L i) σ) (m : ι → ℤ) :
    Realizes (∑ i, (m i : ℝ) • P i) (fun z => ∏ i, L i z ^ m i) σ := by
  have hn (z : ℂ) (hz : σ < z.re) (i : ι) : L i z ^ m i ≠ 0 :=
    zpow_ne_zero _ ((h i).nonzero z hz)
  refine ⟨AtomicOn.sum (fun i _ => (h i).atomic.smul _), ?_, ?_,
    fun z hz => Finset.prod_ne_zero_iff.mpr (fun i _ => hn z hz i)⟩
  · filter_upwards [eventually_all.mpr fun i => (h i).matches_log,
      ae_restrict_mem (Chart.isOpen_half σ).measurableSet] with z h₁ hz
    rw [norm_prod, log_prod (fun i _ => norm_ne_zero_iff.mpr (hn z hz i))]
    simp [Finset.sum_apply, smul_eq_mul, h₁, log_zpow]
  · intro z hz
    exact Finset.analyticAt_fun_prod _ (fun i _ =>
      ((h i).analytic z hz).zpow ((h i).nonzero z hz))

lemma persists (h : Realizes P L σ) {U : Set ℂ}
    (ho : IsOpen U) (hc : IsPreconnected U)
    {F : ℂ → ℂ} (hm : MeromorphicOn F U)
    {z : ℂ} (hz : z ∈ U) (ha : σ < z.re) (he : F =ᶠ[𝓝 z] L) :
    AEOn P (fun z => log ‖F z‖) U ∧
      (∀ w ∈ U, meromorphicOrderAt F w ≠ ⊤) ∧
      (∀ w ∈ U, residue P w = (meromorphicOrderAt F w).untop₀) := by
  refine (h.atomic.mono (subset_univ _)).meromorphic_continue hm ho hc hz ?_ ?_
  · have hf := (h.analytic z ha).congr he.symm
    have hn : F z ≠ 0 := he.self_of_nhds ▸ h.nonzero z ha
    simp [hf.meromorphicOrderAt_eq, hf.analyticOrderAt_eq_zero.mpr hn]
  · filter_upwards [h.matches_log.germ (Chart.isOpen_half _) ha,
      he.filter_mono inf_le_left] with w hw hw'
    rw [hw, hw']

end Realizes

/-- Euler comparison at a puncture set. In `omitted`, the primary
potential enters with factor one half as in matching the log modulus
on the absolute half-plane. -/
structure ComparisonAt (E : Euler Nat.Primes) (Φ : Finset Nat.Primes → ℂ → ℝ)
    (σ : ℝ) (S : Finset Nat.Primes) : Prop where
  restored : Realizes (restore E (Φ S) S) E.L σ
  omitted : Realizes ((2⁻¹ : ℝ) • Φ S) (E.without S).L σ

lemma comparisonAt_of_restored {E : Euler Nat.Primes} {Φ σ S} (hE : E.Good σ)
    (h : Realizes (restore E (Φ S) S) E.L (σ + 1)) :
    ComparisonAt E Φ (σ + 1) S := by
  refine ⟨h, ?_, ?_, (hE.without S).analyticOnNhd_L, fun z hz => (hE.without S).L_ne_zero hz⟩
  · have ha := h.atomic.add
      (atomicOn_log_norm (fun z _ => (E.analyticAt_DS S z).meromorphicAt))
    rwa [restore_eq, sub_add_cancel] at ha
  · filter_upwards [h.matches_log, ae_restrict_mem (Chart.isOpen_half _).measurableSet]
      with z he (hz : σ + 1 < z.re)
    rw [hE.L_without hz S, norm_mul, log_mul
      (norm_ne_zero_iff.mpr (hE.DS_ne_zero (by linarith) _))
      (norm_ne_zero_iff.mpr (hE.L_ne_zero hz)), ← he, Pi.smul_apply,
      smul_eq_mul, restore]
    ring

lemma propagate {E : Euler Nat.Primes} {Φ : Finset Nat.Primes → ℂ → ℝ}
    (hE : ∀ p, (E p).Monic)
    {S : Finset Nat.Primes} (h : Enlarge S E Φ)
    (hcof : ∃ᶠ T in atTop, DiskQuadratic (Φ T)) :
    DiskQuadratic (Φ S) := by
  obtain ⟨T, hT, hsub⟩ := (hcof.and_eventually (eventually_ge_atTop S)).exists
  rw [← Finset.union_eq_left.mpr hsub] at hT
  clear hsub
  induction T using Finset.induction_on with
  | empty => rwa [Finset.empty_union] at hT
  | @insert p T _ ih =>
    rw [Finset.insert_union] at hT
    by_cases hp : p ∈ T ∪ S
    · apply ih; rwa [Finset.insert_eq_of_mem hp] at hT
    refine ih ((hT.sub (((D_growth p (hE p)).1.smul 2).toDiskQuadratic)).congr ?_)
    filter_upwards [h (T ∪ S) Finset.subset_union_right p hp] with z hz
    simp [hz]


/-- Package including one-prime variation and growth bounds as
well as the Euler comparison itself. -/
structure Integrated (E : Euler Nat.Primes) (Φ : Finset Nat.Primes → ℂ → ℝ)
    (σ : ℝ) (S : Finset Nat.Primes) : Prop extends ComparisonAt E Φ σ S where
  enlarge : Enlarge S E Φ
  rapid : Rapid S Φ
  raw_growth : FiniteGrowth (Φ S)
  growth : FiniteGrowth (restore E (Φ S) S)

variable {E : Euler Nat.Primes} {σ : ℝ}

lemma Integrated.of_inputs {Φ S}
    (hE : E.Good σ) (he : Enlarge S E Φ) (hr : Rapid S Φ) (hn : Normalized (Φ S))
    (ha : Atomic (Φ S)) (hf : (Chart.region (1/2) ∩ support (residue (Φ S))).Finite)
    (hc : IsCubic (support (residue (Φ S))))
    (hg : ∃ᶠ T in atTop, DiskQuadratic (Φ T)) :
    Integrated E Φ (σ + 1) S := by
  have hd : FiniteGrowth (Φ S) := ⟨propagate hE.monic he hg, ha, hc⟩
  refine ⟨comparisonAt_of_restored hE (realizes_restore hE he hr hn ha hf),he,hr,hd,?_⟩
  rw [restore_eq]
  exact (hd.smul _).sub (DS_growth S (fun p _ => hE.monic p)).1

lemma moving (hE : E.Good σ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ T : ℝ in atTop, ∀ {S : Finset Nat.Primes} {φ : ℂ → ℝ},
      (∀ p : Nat.Primes, log p ≤ T → p ∈ S) →
      Realizes ((2⁻¹ : ℝ) • φ) (E.without S).L (σ + 1) →
      IntegrableOn φ (closedBall (T : ℂ) (T/4)) volume ∧
      (∫ z in closedBall (T : ℂ) (T/4), |φ z|) ≤ exp (-a * T) := by
  obtain ⟨d,hd⟩ := hE.degree_bdd
  let C : ℝ := d * Euler.bound Nat.Primes 2 0
  let A := volume.real (ball (0:ℂ) 1)
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul (A*C/8)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one), eventually_gt_atTop 0,
    eventually_ge_atTop (2 * (max 0 σ + (2 + (a + 1))))] with T ht hT hl S φ hop h
  have hright : ∀ z ∈ closedBall (T : ℂ) (T/4), σ + (2 + (a+1)) ≤ z.re := by
    intro z hz
    have := Complex.re_le_norm (T-z)
    rw [Complex.sub_re,Complex.ofReal_re,← dist_eq_norm,dist_comm] at this
    linarith [mem_closedBall.mp hz,le_max_right 0 σ]

  have hsub : closedBall (T : ℂ) (T/4) ⊆ {z | σ + 1 < z.re} :=
    fun z hz => _root_.Set.mem_ofPred.mpr (by linarith [hright z hz])
  have hi := h.atomic.smul 2
  rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at hi
  have hii := (locallyIntegrableOn_univ.mp hi.locallyIntegrableOn).integrableOn_isCompact
    (isCompact_closedBall (T : ℂ) (T/4))
  refine ⟨hii,?_⟩
  calc
    _ ≤ ∫ _ in closedBall (T : ℂ) (T/4), 2 * (C * exp (-T * (a+1))) := by
      refine setIntegral_mono_ae_restrict hii.abs
        (continuousOn_const.integrableOn_compact (isCompact_closedBall ..)) ?_
      filter_upwards [h.matches_log.mono hsub,ae_restrict_mem measurableSet_closedBall]
        with z he hz
      rw [(hE.without S).log_norm_L (hsub hz), Pi.smul_apply, smul_eq_mul] at he
      rw [show φ z = 2 * ((E.without S).logL z).re by rw [← he]; ring,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      gcongr
      exact (Complex.abs_re_le_norm _).trans
        (hE.norm_logL_without_le_exp hd S one_lt_two
          (fun p hp => le_of_not_ge (mt (hop p) hp)) (by linarith) (hright z hz))
    _ = (A*C/8 * (T^2 * exp (-T))) * exp (-a * T) := by
      rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_closedBall _ _ (by positivity),
        Complex.finrank_real_complex, show -T * (a+1) = -T + (-a*T) by ring, exp_add]
      dsimp [A]
      ring
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
