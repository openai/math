module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Pot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.RankTerm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SectionFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Sampling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Ratio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.AtomicLog


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open Common P4 P5 P3.Potential Real MeasureTheory
open scoped Topology ComplexOrder


variable (B : Basin)

variable {ι : Type*} [Fintype ι]

def combo (S : Finset Nat.Primes) (E : ι → EC ℚ) (n : ι → ℤ) (z : ℂ) : ℝ :=
  ∑ i, n i * (SampleSeed.ell (E i)).pot B S z

variable (E : ι → EC ℚ) (n : ι → ℤ)

open Relative SampleSeed

variable {S : Finset Nat.Primes}

lemma primary_eq_section (Y : GS ℚ) [Y.IsSplitSemiAV] (hs : Guarded S)
    (hy : Entry S Y.primary) :
    primary B Y 1 S = sectionPotential B S hs Y.primary hy := by
  rw [sectionPotential_eq_def, primary_eq B hs hy .one, sheet_one]
  rfl

/-- At any guarded puncture set where E is entered, its restored
potential is the interpolation potential. -/
lemma surface (A : EC ℚ) (hs : Guarded S) (he : Entry S A.toGS.primary) :
    R B A S = (ell A).pot B S := by
  rw [R,primary_eq_section B _ hs he,pot,dite_eq_left ⟨hs,he⟩]
  rfl

lemma entry_ell (S : Finset Nat.Primes) (A : EC ℚ) :
    Entry S A.toGS.primary ↔ (ell A).Supports S :=
  (ell A).entry_shift_iff 0 S _ (.refl _)

/-- The arithmetic-volume limit of the combination, at a puncture
set common to the curves. -/
lemma combo_limit (hs : Guarded S) (he : ∀ i, Entry S (E i).toGS.primary) :
    Tendsto (fun z => combo B S E n z - gap E n * rankTerm B S z)
      (ap 0) (𝓝 (log (∏ i, (E i).B ^ n i) + ∑ i, n i * B.degree (E i).toGS)) := by
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    (rank_germ B (E i) hs (he i)).const_mul (n i : ℝ)
  rw [log_prod (fun i _ => zpow_ne_zero _ (E i).B_ne_zero)]
  simp only [log_zpow]
  simp only [mul_add, Finset.sum_add_distrib] at ht
  refine ht.congr fun z => ?_
  simp only [mul_sub, Finset.sum_sub_distrib, combo, fun i => surface B _ hs (he i), gap, Int.cast_sum,
    Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring


lemma ae_entire (A : EC ℚ) (h : Realizes ((ell A).pot B S) A.euler.L (1/2)) :
    (ell A).pot B S =ᵐ[volume] (fun z => log ‖A.entireL (1+z)‖) := by
  have h' := h.transfer (L' := fun z => A.entireL (1+z)) fun z hz => by
    change 1/2 < z.re at hz
    dsimp only
    rw [A.entireL_eq_L (by simp; linarith), AV.L, add_sub_cancel_left]
  exact h'.unique
    ⟨atomicOn_log_norm (fun z _ => (A.analyticAt_entireL_shift z).meromorphicAt),
      .refl _ _,h'.analytic,h'.nonzero⟩

lemma ae_nonzero (A : EC ℚ) : ∀ᵐ z ∂volume, A.entireL (1+z) ≠ 0 := by
  rw [← Measure.restrict_univ (μ := volume)]
  apply ae_restrict_le_codiscreteWithin MeasurableSet.univ
  exact AnalyticOnNhd.preimage_zero_mem_codiscreteWithin
    (fun z _ => A.analyticAt_entireL_shift z)
    (show A.entireL (1+(1:ℂ)) ≠ 0 by norm_num; exact A.entireL_ne_two) (mem_univ _) isConnected_univ

lemma ae_combo (h : ∀ i, Realizes ((SampleSeed.ell (E i)).pot B S) (E i).euler.L (1/2)) :
    combo B S E n =ᵐ[volume] fun z => log ‖∏ i, (E i).entireL (1+z) ^ n i‖ := by
  filter_upwards [eventually_all.mpr fun i => ae_entire B _ (h i),
    eventually_all.mpr fun i => ae_nonzero (E i)] with z he hn

  rw [norm_prod, log_prod (fun i _ => norm_ne_zero_iff.mpr (zpow_ne_zero _ (hn i)))]
  simp [combo, he, norm_zpow, log_zpow]

variable {B E n}

/-- The Euler quotient comparison is the actual input used here.
Not necessary to assume equality for each individual function. -/
def Match (B : Basin) (S : Finset Nat.Primes) (E : ι → EC ℚ) (n : ι → ℤ) : Prop :=
  combo B S E n =ᵐ[volume] fun z => log ‖∏ i, (E i).entireL (1+z) ^ n i‖

/-- At a common puncture set. -/
theorem Match.quotient_ae (h : Match B S E n)
    (hs : Guarded S) (he : ∀ i, Entry S (E i).toGS.primary) :
    (fun z => ∑ i, (n i:ℝ) * R B (E i) S z)
      =ᵐ[volume] fun z => log ‖∏ i, (E i).entireL (1+z) ^ n i‖ := by
  simp_rw [fun i => surface B _ hs (he i)]
  exact h

variable (B E n)

lemma combo_atomic (hs : Guarded S) (he : ∀ i, Entry S (E i).toGS.primary) : Atomic (combo B S E n) := by
  have hy (i : ι) : (ell (E i)).Here S := ⟨hs,(entry_ell _ _).mp (he i)⟩
  have ha (i : ι) := ((ell (E i)).restores_coeff B (hy i) (E i).toGS.primary (.refl _)).atomic
  have eq : combo B S E n = ∑ i, (n i : ℝ) • ((ell (E i)).pot B S) := by
    funext z
    simp [combo]
  rw [eq]
  exact .sum fun i _ => (ha i).smul _

private lemma ap0 : ap 0 ≤ 𝓝 (0:ℂ) ⊓ ae volume :=
  le_inf (ap_le_nhds _) (ap_le_ae _)

/-- Arithmetic log + harmonic germ (residue and regular value).
In particular for rank-balanced quotients this gives a **harmonic
representative** with computed value (`harmonic_regular_iff`), before
matching with L-functions. -/
lemma combo_center (hs : Guarded S) (he : ∀ i, Entry S (E i).toGS.primary)
    (hg : gap E n = 0 ∨ Aligned B S) :
    residue (combo B S E n) 0 = gap E n ∧
    regular (combo B S E n) 0 =
      log (∏ i, (E i).B ^ n i) + ∑ i, n i * B.degree (E i).toGS := by
  have ht : Tendsto (fun z => combo B S E n z - gap E n * log ‖z‖)
      (ap 0) (𝓝 (log (∏ i, (E i).B ^ n i) + ∑ i, n i * B.degree (E i).toGS)) := by
    rcases hg with hg | hg
    · simpa [hg] using combo_limit B E n hs he
    · have ht := (combo_limit B E n hs he).add ((show Tendsto _ _ _ from hg).const_mul (gap E n : ℝ))
      rw [mul_zero,add_zero] at ht
      exact ht.congr fun _ => by ring
  apply ((combo_atomic B E n hs he).at_point 0).eq_of_tendsto ap0
  simpa using ht

variable {B E n}

/-- If the quotient is matched, also the analytic computation. -/
lemma Match.center (h : Match B S E n) :
    residue (combo B S E n) 0 = an E n ∧
    regular (combo B S E n) 0 = log ‖lead E n‖ := by
  obtain ⟨f,hf,hc,he⟩ := lead_factor E n
  let j : ℂ → ℂ := fun z => f (1+z)
  have hj : AnalyticAt ℂ j 0 :=
    (by simpa using hf : AnalyticAt ℂ f (1+0)).comp (f := fun z => 1+z)
      (analyticAt_const.fun_add analyticAt_id)
  have hj0 : j 0 = lead E n := by simp [j,hc]
  have hn := hj0.symm ▸ lead_ne E n
  rw [← hj0]
  refine (AtomicAt.of_model (hj.harmonicAt_log_norm hn) ?_).2
  unfold Match at h
  refine (h.filter_mono inf_le_right).trans (Eventually.filter_mono (nhds_ae_le_nhdsNE _) ?_)
  have ht : Tendsto (fun z : ℂ => 1+z) (𝓝[≠] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,by
      simp; exact self_mem_nhdsWithin⟩
    simpa using (tendsto_id (x := 𝓝 (0:ℂ))).const_add 1 |>.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually he, self_mem_nhdsWithin,
    hj.continuousAt.continuousWithinAt.tendsto.eventually (eventually_ne_nhds hn)] with z hz h0 hv
  rw [hz,add_sub_cancel_left,sub_zero,norm_mul,norm_zpow,
    log_mul (zpow_ne_zero _ (norm_ne_zero_iff.mpr h0)) (norm_ne_zero_iff.mpr hv), log_zpow]

/-- Central evaluation of the Euler quotient, if the degrees cancel.
And conversely: exact leading coefficient gives degree cancellation. -/
theorem Match.verified_iff (h : Match B S E n)
    (hs : Guarded S) (he : ∀ i, Entry S (E i).toGS.primary)
    (hg : gap E n = 0 ∨ Aligned B S) :
    Verified E n ↔ ∑ i, n i * B.degree (E i).toGS = 0 := by
  obtain ⟨hr,hc⟩ := combo_center B E n hs he hg
  obtain ⟨ha,hb⟩ := h.center
  have han := ha.symm.trans hr
  have eq := hb.symm.trans hc
  constructor
  · intro v
    rw [v.norm_eq] at eq
    exact (left_eq_add.mp eq)
  · intro hd
    rw [hd, add_zero] at eq
    exact ⟨by exact_mod_cast han, log_injOn_pos (norm_pos_iff.mpr (lead_ne E n))
      (Finset.prod_pos fun i _ => zpow_pos (E i).B_pos _) eq⟩

/-- With an individual match, the actual degree. -/
lemma goal_iff {A : EC ℚ} (hs : (ell A).Here S) (h : Realizes ((ell A).pot B S) A.euler.L (1/2))
    (ha : A.rank = 0 ∨ Aligned B S) :
    Goal A ↔ B.degree A.toGS = 0 := by
  have hm : Match B S (fun _ : Unit => A) (fun _ => 1) := ae_combo B _ _ fun _ => h
  have hg : gap (fun _ : Unit => A) (fun _ => 1) = 0 ∨ Aligned B S := by
    simpa [gap]
  rw [← show (∑ _ : Unit, ((1:ℤ):ℝ) * B.degree A.toGS) = B.degree A.toGS by simp,
    ← hm.verified_iff hs.1 (fun _ => (entry_ell _ _).mpr hs.2) hg]
  constructor
  · rintro ⟨hr,hc⟩
    exact ⟨by simpa [gap,an], by simpa [lead]⟩
  · rintro ⟨hr,hc⟩
    exact ⟨by simpa [gap,an] using hr, by simpa [lead] using hc⟩

theorem Match.aligned (h : Match B S E n)
    (hs : Guarded S) (he : ∀ i, Entry S (E i).toGS.primary)
    (hd : ∑ i, n i * B.degree (E i).toGS = 0)
    (hg : gap E n ≠ 0) (hv : Verified E n) :
    Aligned B S := by
  have ht : Tendsto (fun z => combo B S E n z - an E n * log ‖z‖)
      (ap 0) (𝓝 (log ‖lead E n‖)) := by
    simpa [h.center.1,h.center.2] using
      ((combo_atomic B E n hs he).at_point 0).tendsto_regular.mono_left ap0
  rw [hv.order, hv.norm_eq] at ht
  have hr := (ht.sub (combo_limit B E n hs he)).div_const (gap E n : ℝ)
  rw [hd, add_zero, sub_self, zero_div] at hr
  refine hr.congr fun z => ?_
  rw [div_eq_iff (by exact_mod_cast hg)]
  ring

theorem Aligned.of_pair (hs : Guarded S) (F G : EC ℚ) (hr : G.rank ≠ F.rank)
    (hf : Goal F) (hg : Goal G) (h : Match B S ![G,F] ![1,-1]) :
    Entry S F.toGS.primary → Entry S G.toGS.primary →
      F.GeomIsogenous G.toGS → Aligned B S := by
  intro ef eg geom
  have hd := B.degree_eq_of_geom geom
  refine h.aligned hs (by intro i; fin_cases i; exact eg; exact ef)
    (by simp [Fin.sum_univ_two,hd]) ?_ ⟨?_,?_⟩
  · simpa [gap,Fin.sum_univ_two,← sub_eq_add_neg,sub_eq_zero] using hr
  · simp [gap,an,Fin.sum_univ_two,hg.1,hf.1]
  · simp [lead,Fin.prod_univ_two,hg.2,hf.2]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
