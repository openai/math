module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.AtomicLog

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory Real Function Metric InnerProductSpace

namespace BSD.P5

open P3.Potential Common Chart

/-- A potential realizing a log modulus: harmonic apart from a locally finite set,
with logarithmic singularities, and matching log |L| on the absolute convergence
half-plane (here `σ` stands for its left edge). -/
structure Realizes (P : ℂ → ℝ) (L : ℂ → ℂ) (σ : ℝ) : Prop where
  atomic : Atomic P
  matches_log : AEOn P (fun z => log ‖L z‖) {z | σ < z.re}
  analytic : AnalyticOnNhd ℂ L {z | σ < z.re}
  nonzero (z : ℂ) : σ < z.re → L z ≠ 0

namespace Realizes

variable {P Q : ℂ → ℝ} {L L' : ℂ → ℂ} {σ : ℝ}


lemma unique (hp : Realizes P L σ) (hq : Realizes Q L σ) :
    P =ᵐ[volume] Q := by
  have h : AEOn P Q univ := hp.atomic.identity hq.atomic isOpen_univ isPreconnected_univ
    (isOpen_half σ) (by rw [univ_inter]; exact (isPathConnected_half σ).nonempty)
    (hp.matches_log.trans hq.matches_log.symm)
  rwa [AEOn, Measure.restrict_univ] at h

lemma transfer (hp : Realizes P L σ) (he : EqOn L L' {z : ℂ | σ < z.re}) :
    Realizes P L' σ where
  atomic := hp.atomic
  matches_log := hp.matches_log.trans (.of_eqOn (isOpen_half _) fun z hz => by rw [he hz])
  analytic z hz := (hp.analytic z hz).congr (by
    filter_upwards [(isOpen_half _).eventually_mem hz] with z hz
    exact he hz)
  nonzero z hz := by rw [← he hz]; exact hp.nonzero z hz

lemma regular_eq (hp : Realizes P L σ) {z : ℂ} (hz : σ < z.re) :
    regular P z = log ‖L z‖ :=
  ((hp.atomic.mono (subset_univ _)).regular_congr (isOpen_half _) hp.matches_log hz).trans
    (regular_log_norm_of_ne (hp.analytic z hz) (hp.nonzero z hz))

lemma residue_eq (hp : Realizes P L σ) {z : ℂ} (hz : σ < z.re) :
    residue P z = 0 :=
  ((hp.atomic.mono (subset_univ _)).residue_congr (isOpen_half _) hp.matches_log hz).trans
    (residue_log_norm_of_ne (hp.analytic z hz) (hp.nonzero z hz))

/-- Finitely many singularities on the chart. -/
lemma finite_chart (hp : Realizes P L σ) :
    (region (1/2) ∩ support (residue P)).Finite := by
  refine (hp.atomic.finite_residues
    (bounded_region_left (a := 1/2) (by norm_num) σ).isCompact_closure (subset_univ _)).subset ?_
  rintro z ⟨hz, hz'⟩
  refine ⟨subset_closure ⟨hz, show z.re ≤ σ from ?_⟩, hz'⟩
  exact le_of_not_gt fun h => hz' (hp.residue_eq h)

end Realizes

variable {S₀ : Finset Nat.Primes} {E : Euler Nat.Primes} {σ : ℝ}
  {Φ : Finset Nat.Primes → ℂ → ℝ}

lemma restore_eq (E : Euler Nat.Primes) (φ : ℂ → ℝ) (S : Finset Nat.Primes) :
    restore E φ S = (2⁻¹ : ℝ) • φ - fun z => log ‖E.DS S z‖ := by
  ext
  rw [restore, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma atomic_restore {φ : ℂ → ℝ} (ha : Atomic φ) (E : Euler Nat.Primes) (S : Finset Nat.Primes) :
    Atomic (restore E φ S) := by
  rw [restore_eq]
  exact (ha.smul _).sub (atomicOn_log_norm (fun z _ => (E.analyticAt_DS S z).meromorphicAt))


lemma ae_DS_ne (hE : E.Good σ) (S) : ∀ᵐ z ∂volume, E.DS S z ≠ 0 := by
  rw [← Measure.restrict_univ (μ := volume)]
  apply ae_restrict_le_codiscreteWithin MeasurableSet.univ
  obtain ⟨z,hz⟩ := (isPathConnected_half σ).nonempty
  exact AnalyticOnNhd.preimage_zero_mem_codiscreteWithin
    (fun z _ => E.analyticAt_DS S z) (hE.DS_ne_zero hz S) (mem_univ _) isConnected_univ

lemma Enlarge.restore_ae (he : Enlarge S₀ E Φ) (hE : E.Good σ)
    {S : Finset Nat.Primes} (hs : S₀ ⊆ S) :
    restore E (Φ S₀) S₀ =ᵐ[volume] restore E (Φ S) S := by
  rw [← Finset.union_eq_left.mpr hs]
  clear hs
  induction S using Finset.induction_on with
  | empty => rw [Finset.empty_union]
  | @insert p S _ ih =>
    rw [Finset.insert_union]
    by_cases hp : p ∈ S ∪ S₀
    · rwa [Finset.insert_eq_of_mem hp]
    apply ih.trans
    filter_upwards [ae_DS_ne hE (insert p (S ∪ S₀)), he _ Finset.subset_union_right p hp]
      with z hz hez
    rw [E.DS_insert hp,mul_ne_zero_iff] at hz
    rw [restore, restore, E.DS_insert hp, norm_mul,
      log_mul (norm_ne_zero_iff.mpr hz.1) (norm_ne_zero_iff.mpr hz.2),hez]
    ring

lemma Enlarge.restore_right (he : Enlarge S₀ E Φ) (hE : E.Good σ)
    {S : Finset Nat.Primes} (hs : S₀ ⊆ S) :
    AEOn (restore E (Φ S₀) S₀) (restore E (Φ S) S) {z | σ < z.re} :=
  ae_restrict_of_ae (he.restore_ae hE hs)


lemma abs_mono {s t : Set ℂ} {f : ℂ → ℝ} (h : IntegrableOn f t volume) (hst : s ⊆ t) :
    (∫ w in s, |f w|) ≤ ∫ w in t, |f w| :=
  setIntegral_mono_set h.abs (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hst)

lemma unit_growth {f : ℂ → ℝ} (hf : Normalized f) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ z, (∫ w in closedBall z 1, |f w|) ≤ C * (1 + ‖z‖) ^ n := by
  obtain ⟨n, hn⟩ := hf.growth
  obtain ⟨C, hC, hg⟩ := hn.exists_pos
  obtain ⟨R, hR, hh⟩ := (eventually_ge_atTop (1 : ℝ) |>.and
    (eventually_forall_ge_atTop.mpr hg.bound)).exists
  refine ⟨C * R ^ n, by positivity, n, fun z => ?_⟩
  have hR0 : 0 < R := by linarith
  rw [mul_assoc, ← mul_pow]
  have := hh (R * (1 + ‖z‖)) (le_mul_of_one_le_right hR0.le (by simp))
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)] at this
  refine le_trans ?_ this
  refine abs_mono (hf.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall ..)) ?_
  apply closedBall_subset_closedBall'
  rw [dist_zero_right, add_comm]
  nlinarith [norm_nonneg z]


lemma unit_bound (hE : E.Good σ) (he : Enlarge S₀ E Φ)
    {U : Set ℂ} {h : ℂ → ℝ} (hh : HarmonicOnNhd h U)
    (hae : AEOn h (fun w => restore E (Φ S₀) S₀ w - log ‖E.L w‖) U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ S : Finset Nat.Primes, S₀ ⊆ S →
      ∀ z, closedBall z 1 ⊆ U → IntegrableOn (Φ S) (closedBall z 1) volume →
      ∀ Y u : ℝ, (∀ p : Nat.Primes, p ∉ S → Y ≤ log p) → 0 ≤ u →
      (∀ w ∈ closedBall z 1, σ + (2 + u) ≤ w.re) →
      (∫ w in closedBall z 1, |h w|) ≤
        (∫ w in closedBall z 1, |Φ S w|) + K * exp (-u * Y) := by
  obtain ⟨d, hd⟩ := hE.degree_bdd
  let B := d * Euler.bound Nat.Primes 2 0
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Euler.bound_nonneg ..)
  refine ⟨volume.real (closedBall (0 : ℂ) 1) * B, by positivity,
    fun S hs z hz hint Y u hY hu hright => ?_⟩
  have hi := (hh.continuousOn.mono hz).integrableOn_compact (μ := volume) (isCompact_closedBall ..)
  have hc : IntegrableOn (fun _ => B * exp (-u * Y)) (closedBall z 1) volume :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall ..)
  have hsub : closedBall z 1 ⊆ {w | σ < w.re} :=
    fun w hw => _root_.Set.mem_ofPred.mpr (by linarith only [hright w hw, hu])
  calc
    _ ≤ ∫ w in closedBall z 1, |Φ S w| + B * exp (-u * Y) := by
      refine integral_mono_ae hi.abs (hint.abs.add hc) ?_
      filter_upwards [hae.mono hz, (he.restore_right hE hs).mono hsub,
        ae_restrict_mem measurableSet_closedBall] with w hw hew hw'
      have hwr : σ + 1 < w.re := by linarith only [hright w hw', hu]
      rw [hw, hew, restore, sub_sub,
        ← log_mul (norm_ne_zero_iff.mpr (hE.DS_ne_zero (hsub hw') S))
          (norm_ne_zero_iff.mpr (hE.L_ne_zero hwr)), ← norm_mul, ← hE.L_without hwr S,
          (hE.without S).log_norm_L hwr]
      apply (abs_sub _ _).trans
      refine add_le_add ?_ ((Complex.abs_re_le_norm _).trans ?_)
      · rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        linarith only [abs_nonneg (Φ S w)]
      rw [show -u * Y = -Y * u by ring]
      exact hE.norm_logL_without_le_exp hd S one_lt_two hY hu (hright w hw')
    _ = _ := by
      rw [integral_add hint.abs hc, setIntegral_const, smul_eq_mul,
        Measure.addHaar_real_closedBall_center, ← mul_assoc]


end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
