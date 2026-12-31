module

public import OAI.Analysis.Langlands.Age.Tape
public import OAI.Analysis.Langlands.Age.Laws
import OAI.NumberTheory.Langlands.JumpBasic
import OAI.Analysis.Langlands.Age.Support
import OAI.NumberTheory.Langlands.ArchMeasure
import OAI.NumberTheory.Langlands.PrimeMeasure

/-!
# The distant contact estimate

Polarization-`I` for disjoint profiles equals the integral of the correlation
against the jump measure. With the left profile a scalar window, use the
universal scalar-time marginal. The archimedean integral sees only a short
interval, and at most one power of each prime can contribute.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Multiplicative
open scoped Real ENNReal Topology

namespace OAI.Analysis.Langlands.Age.Score

open NumberTheory.Langlands

open TimeGroup ArithmeticIntersections

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {M : Score G} {Ω : Measure (TimeGroup G)}

def JumpPair (M : Score G) (Ω : Measure (TimeGroup G)) : Prop :=
  ∀ {f g : Age G}, f.Compact → g.Compact → (∀ᵐ x ∂kappa G, f.sig x * g.sig x = 0) →
    Integrable (corr f.sig g.sig) Ω ∧ M.I f g = ∫ z, corr f.sig g.sig z ∂Ω


theorem Hears.jumpPair {μ} [Ω.IsInvInvariant] (h : M.Hears μ)
    (hj : HasJumpFormula (fun F => spectralEnergy μ (fun z => F z)) Ω) :
    M.JumpPair Ω := by
  intro f g hf hg hd
  have ef (a : Age G) : cost μ a ≠ ∞ := by rw [h]; exact ENNReal.ofReal_ne_top
  have hc := (hj.disjoint hf.isSignal_sig hg.isSignal_sig (ef f) (ef g) hd).2
  refine ⟨hc.1, ?_⟩
  have e (a : Age G) : (spectralEnergy μ (fun z => a.sig z)).toReal = M.Q a :=
    (h.Q_eq a).symm
  have t := hc.2
  simp only [← sig_add, e, pole_sig, map_add, Q_add] at t
  rw [I_def]
  linear_combination -t

section

variable (bad : Finset Nat.Primes) {l r : ℝ} (hl : 1 ≤ l) (hr : l ≤ r)
  (hw : r - l < Real.log 2)
  {φ : ℝ → ℝ} (iφ : Integrable φ (betaMeasure univ))
  (sφ : ∀ x ∉ Icc l r, φ x = 0)
  {C : ℝ} (hC : 0 ≤ C) (bφ : ∀ x, Real.exp (-x/2) * φ x ≤ C)

include hl hr hw iφ sφ hC bφ


private theorem arch_le : ∫ x, φ x ∂archMeasure (1/2) ≤ 10 * C := by
  rw [integral_archMeasure]
  have hs : Icc l r ⊆ Ioi 0 := fun x hx => show 0 < x from lt_of_lt_of_le (by linarith : 0 < l) hx.1
  have hi := (integrable_archMeasure_iff.mp (integrable_add_measure.mp iφ).1).mono_set hs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro x hx
    rw [sφ x (mt (@hs x) hx), smul_zero]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc l r) (by
      intro x hx
      rw [sφ x hx, smul_zero])]
  calc
    _ ≤ ∫ _ in Icc l r, 2 * C := by
      refine setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Icc ?_
      intro x hx
      have hz : Real.exp (-2*x) ≤ 1/2 := by
        rw [neg_mul, Real.exp_neg, inv_eq_one_div]
        apply one_div_le_one_div_of_le (by norm_num)
        linarith [Real.add_one_le_exp (2*x), hx.1]
      rw [smul_eq_mul, archDensity, show -(1/2)*x = -x/2 by ring, div_mul_eq_mul_div,
        div_le_iff₀ (by linarith)]
      refine (bφ x).trans ?_
      nlinarith
    _ ≤ 10 * C := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hr, ← mul_assoc]
      gcongr
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem beta_le :
    ∃ s : Finset (Nat.Primes × ℕ+), (∀ q ∈ s, q.1 ∉ bad) ∧
      ∫ x, φ x ∂betaMeasure univ ≤
        (10 + ∑ p ∈ bad, logPrime p) * C + ∑ q ∈ s, primeWeight q * φ (primeTime q) := by
  classical
  let u := {q | primeTime q ∈ Icc l r}
  have hu : u.Finite := (finite_primeTime_le r).subset (fun _ hx => hx.2)
  let v := hu.toFinset.filter (fun q => q.1 ∈ bad)
  have him : v.image Prod.fst ⊆ bad := by simp [v, Finset.subset_iff]
  have inj : InjOn Prod.fst (v : Set (Nat.Primes × ℕ+)) := by
    rintro ⟨p, n⟩ h ⟨p', m⟩ h' he
    change p = p' at he
    subst p'
    simp only [v, u, Finset.mem_coe, Finset.mem_filter, Finite.mem_toFinset, mem_ofPred_eq,
      mem_Icc, primeTime] at h h'
    have hp := log_two_le_logPrime p
    have hp' := logPrime_pos p
    have h1 : n.val < m.val + 1 := by
      have : (n.val:ℝ) < m.val + 1 := by apply lt_of_mul_lt_mul_right _ hp'.le; linarith
      exact_mod_cast this
    have : m.val < n.val + 1 := by
      have : (m.val:ℝ) < n.val + 1 := by apply lt_of_mul_lt_mul_right _ hp'.le; linarith
      exact_mod_cast this
    congr 1
    exact Subtype.ext (show n.val = m.val from by omega)
  refine ⟨hu.toFinset.filter (fun q => q.1 ∉ bad),
    fun q h => (Finset.mem_filter.mp h).2, ?_⟩
  obtain ⟨ia, ip⟩ := integrable_add_measure.mp iφ
  let e : powersOf univ ≃ Nat.Primes × ℕ+ := Equiv.subtypeUnivEquiv (fun _ => trivial)
  rw [betaMeasure, integral_add_measure ia ip, integral_primeMeasure ip]
  have he : (∑' q : powersOf univ, primeWeight q • φ (primeTime q)) =
      ∑' q, primeWeight q * φ (primeTime q) := e.tsum_eq (fun q => primeWeight q * φ (primeTime q))
  rw [he, tsum_eq_sum (s := hu.toFinset) (by
    intro q hq
    rw [sφ _ (mt hu.mem_toFinset.mpr hq), mul_zero]),
    ← Finset.sum_filter_add_sum_filter_not _ (fun q => q.1 ∈ bad),
    ← add_assoc, add_mul]
  refine add_le_add_left (add_le_add (arch_le hl hr hw iφ sφ hC bφ) ?_) _
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg him (fun p _ _ =>
    mul_nonneg (logPrime_pos p).le hC))
  rw [Finset.sum_image inj]
  apply Finset.sum_le_sum
  intro q _
  rw [primeWeight, mul_assoc]
  exact mul_le_mul_of_nonneg_left (bφ _) (logPrime_pos _).le

end

private theorem fee_eq (f g : Age G) (q : Nat.Primes × ℕ+) :
    primeWeight q * corr f.sig g.sig (ofAdd (primeTime q), 1)
      = scalarFee f g q.1 q.2 := by
  let a : TimeGroup G := (ofAdd (primeTime q), 1)
  rw [primeWeight, corr, mul_assoc, ← integral_const_mul]
  change _ = logPrime q.1 * ∫ z, u z * f z * g (z * a) ∂kappa G
  have : Real.exp (-primeTime q/2) * rt a = 1 := by
    rw [rt, ← Real.exp_add]; simp [a, neg_div]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change Real.exp (-primeTime q/2) * (f.sig z * g.sig (z * a)) = _
  dsimp only
  rw [sig_apply, sig_apply, rt_mul, ← rt_mul_rt]
  linear_combination (rt z ^ 2 * f z * g (z*a)) * this

theorem JumpPair.distant (h : M.JumpPair Ω)
    (hm : (Ω.map fun z => z.1.toAdd).restrict (Ioi 0) = betaMeasure univ) :
    M.Distant := by
  intro bad a δ dpos dsmall b hb g gp hg
  let f : Age G := box 0 a (a+δ)
  have fc : f.Compact := compact_box ..
  have gc := hg.compact (isCompact_Icc.isBounded.subset Ioc_subset_Icc_self)
  obtain ⟨ic, hI⟩ := h fc gc (Eventually.of_forall fun z => by
    by_cases hz : z.1.toAdd ∈ Ioc b (b+δ)
    · have hz' : z.1.toAdd ∉ Ioc a (a+δ) := fun hz' => by linarith [hz.1, hz'.2]
      simp [f, sig_box, hz']
    · rw [g.sig_apply, hg z hz, mul_zero, mul_zero])
  let φ := fun x => corr f.sig g.sig (ofAdd x, 1)
  have cφ : Continuous φ :=
    (continuous_corr fc.isSignal_sig gc.isSignal_sig).comp (by fun_prop)
  have eφ (z : TimeGroup G) : φ z.1.toAdd = corr f.sig g.sig z := by
    dsimp [φ]
    rw [← corr_inv, ← corr_inv _ _ z]
    simp [corr, f, sig_box]
  have mt : Measurable fun z : TimeGroup G => z.1.toAdd :=
    (by fun_prop : Continuous _).measurable
  have iφ : Integrable φ (betaMeasure univ) := by
    rw [← hm]
    apply Integrable.restrict
    rw [integrable_map_measure cφ.aestronglyMeasurable mt.aemeasurable]
    simpa only [Function.comp_def, eφ] using ic
  have sφ : ∀ x ∉ Icc (b-(a+δ)) (b+δ-a), φ x = 0 := by
    intro x hx
    rw [show φ x = corr g.sig f.sig (ofAdd x, 1)⁻¹ from (corr_inv ..).symm, corr]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [g.sig_apply]
    by_cases hz : z.1.toAdd ∈ Ioc b (b+δ)
    · have hz' : z.1.toAdd + -x ∉ Ioc a (a+δ) :=
        fun h => hx ⟨by linarith [hz.1, h.2], by linarith [hz.2, h.1]⟩
      simp [f, sig_box, hz']
    · rw [hg z hz, mul_zero, zero_mul]; rfl
  have bφ (x) : Real.exp (-x/2) * φ x ≤ Real.exp ((a+δ)/2) * H g := by
    rw [show φ x = corr g.sig f.sig (ofAdd x, 1)⁻¹ from (corr_inv ..).symm, corr, H_def,
      ← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((integrable_corr gc.isSignal_sig fc.isSignal_sig _).const_mul _)
      (g.integrable.const_mul _) ?_
    intro z
    have gz : 0 ≤ g z := gp z
    simp [f, sig_box, g.sig_apply]
    split
    next hz =>
      rw [← mul_assoc, rt, ← Real.exp_add]
      gcongr
      linarith [hz.2]
    next => positivity
  obtain ⟨s, hs, hs'⟩ := beta_le bad (by linarith) (by linarith) (by linarith) iφ sφ
    (mul_nonneg (Real.exp_pos _).le (H_nonneg gp)) bφ
  rw [← hm, setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) (fun x hx =>
    sφ x (fun hz => hx (show 0 < x by linarith [hz.1]))),
    integral_map mt.aemeasurable cφ.aestronglyMeasurable] at hs'
  simp_rw [eφ] at hs'
  unfold φ at hs'
  simp_rw [fee_eq] at hs'
  refine ⟨s, hs, ?_⟩
  rw [hI, mul_comm (Real.exp _), mul_assoc]
  exact hs'

end OAI.Analysis.Langlands.Age.Score
