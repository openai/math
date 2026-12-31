module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Glued
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Call computations with scalar padding
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open _root_.MeasureTheory Set Topology Filter
open scoped ENNReal

/-- Law reading on an interval, with scalar pad mass j in addition to
active mass d. -/
structure Meter (M : ℝ) where
  d : ℝ
  j : ℝ
  pos : 0 < d
  nonneg : 0 ≤ j
  law : Measure ℝ
  [finite : IsFiniteMeasure law]
  mass : law.real univ = d + j
  ae : ∀ᵐ x ∂law, x ∈ Icc 0 M

namespace Meter

attribute [instance] finite

variable {M : ℝ} (m n : Meter M)

def high (u : ℝ) := (∫ x, max (u-x) 0 ∂m.law) - m.j * max u 0
def low (u : ℝ) := (∫ x, max (u+x) 0 ∂m.law) - m.j * max u 0
def pair (u : ℝ) :=
  (∫ x, ∫ y, max (u-(x-y)) 0 ∂n.law ∂m.law) -
    (m.high u * n.j + m.j * n.low u + m.j*n.j * max u 0)

/-- Integrability on bounded support. -/
private lemma int {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, x ∈ Icc 0 M)
    {f : ℝ → ℝ} (cf : Continuous f) : Integrable f μ := by
  have hc : IntegrableOn f (Icc 0 M) μ := cf.continuousOn.integrableOn_compact isCompact_Icc
  simpa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem h] using hc

private def Active := ∀ᶠ u in 𝓝[>] 0, 0 ≤ m.high u
private def err : NNReal := ⟨m.j,m.nonneg⟩
private def pad : Measure ℝ := m.err • Measure.dirac 0
private def live : Measure ℝ := m.law - m.pad
private def rate : NNReal := ⟨m.d⁻¹, inv_nonneg.mpr m.pos.le⟩
private def dist : Measure ℝ := m.rate • m.live

private instance : IsFiniteMeasure m.pad := by unfold pad; infer_instance
private instance : IsFiniteMeasure m.live := by unfold live; infer_instance

private lemma enough (h : m.Active) : m.pad ≤ m.law := by
  obtain ⟨r,hr,hp,hl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hm := tendsto_measure_iInter_atTop (μ := m.law)
    (s := fun i => Icc 0 (r i)) (fun _ => measurableSet_Icc.nullMeasurableSet)
    (fun _ _ g => Icc_subset_Icc le_rfl (hr.antitone g)) ⟨0, measure_ne_top _ _⟩
  have hj : ENNReal.ofReal m.j ≤ m.law (⋂ i, Icc 0 (r i)) := by
    apply ge_of_tendsto hm
    filter_upwards [(tendsto_nhdsWithin_iff.mpr
      ⟨hl,.of_forall hp⟩).eventually h] with i hi
    have le : m.j * r i ≤ ∫ x, max (r i-x) 0 ∂m.law := by
      simpa [high,max_eq_left (hp i).le] using hi
    have ub : (∫ x, max (r i-x) 0 ∂m.law) ≤
        ∫ x, (Icc 0 (r i)).indicator (fun _ => r i) x ∂m.law := by
      refine integral_mono_ae (int m.ae (by fun_prop))
        ((integrable_const _).indicator measurableSet_Icc) ?_
      filter_upwards [m.ae] with x hx
      by_cases q : x ≤ r i
      · rw [indicator_of_mem (show x ∈ Icc 0 (r i) from ⟨hx.1,q⟩)]
        exact max_le (sub_le_self _ hx.1) (hp i).le
      · rw [indicator_of_notMem (fun g => q g.2)]
        exact max_le (sub_nonpos.mpr (le_of_not_ge q)) le_rfl
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul] at ub
    exact ENNReal.ofReal_le_of_le_toReal ((mul_le_mul_iff_left₀ (hp i)).mp (le.trans ub))
  intro s
  rw [pad,Measure.smul_apply,Measure.dirac_apply]
  by_cases hs : (0 : ℝ) ∈ s
  · simp only [hs,indicator_of_mem,Pi.one_apply]
    change (m.err : ENNReal)*1 ≤ _
    rw [mul_one, ← ENNReal.ofReal_coe_nnreal]
    refine hj.trans (measure_mono fun x hx => ?_)
    have hx := mem_iInter.mp hx
    have : x = 0 := le_antisymm (ge_of_tendsto' hl (fun i => (hx i).2)) (hx 0).1
    rwa [this]
  simp [hs]

private lemma dist_ae : ∀ᵐ x ∂m.dist, x ∈ Icc 0 M := by
  rw [ae_iff,dist,Measure.smul_apply]
  have h : ∀ᵐ x ∂m.live, x ∈ Icc 0 M := m.ae.filter_mono (ae_mono Measure.sub_le)
  rw [ae_iff] at h
  rw [h,smul_zero]

private lemma split (h : m.Active) {f : ℝ → ℝ} (hi : Integrable f m.law) :
    (∫ x, f x ∂m.law) = m.d * (∫ x, f x ∂m.dist) + m.j * f 0 := by
  have he : m.live + m.pad = m.law := Measure.sub_add_cancel_of_le (m.enough h)
  rw [← he, integral_add_measure (show Integrable f m.live from hi.mono_measure Measure.sub_le) (hi.mono_measure (m.enough h)),
    pad,dist,integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac]
  exact (congrArg (· + m.j * f 0) (mul_inv_cancel_left₀ m.pos.ne' _)).symm

private lemma prob (h : m.Active) : IsProbabilityMeasure m.dist := by
  have he := m.split h (integrable_const (1:ℝ))
  rw [integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    mul_one,m.mass,add_left_inj] at he
  have hu : m.dist.real univ = 1 := (mul_left_cancel₀ m.pos.ne' (by rw [← he,mul_one]))
  have : IsFiniteMeasure m.dist := by unfold dist; infer_instance
  exact ⟨by simpa using congrArg ENNReal.ofReal hu⟩

private lemma high_eq (h : m.Active) (u) :
    m.high u = m.d * ∫ x, max (u-x) 0 ∂m.dist := by
  rw [high,m.split h (int m.ae (by fun_prop)),sub_zero,add_sub_cancel_right]

private lemma int2 {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : ∀ᵐ x ∂μ, x ∈ Icc 0 M) (b : ∀ᵐ x ∂ν, x ∈ Icc 0 M) (u : ℝ) :
    Integrable (fun x => ∫ y, max (u-(x-y)) 0 ∂ν) μ := by
  have h : ∀ᵐ z ∂μ.prod ν, z ∈ Icc 0 M ×ˢ Icc 0 M := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).mpr
    exact a.mono fun x hx => b.mono fun y hy => ⟨hx,hy⟩
  apply Integrable.integral_prod_left (f := fun z => max (u-(z.1-z.2)) 0)
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) (by fun_prop)

private lemma pair_eq (h : m.Active) (k : n.Active) (u) :
    m.pair n u = (m.d * n.d) * ∫ x, ∫ y, max (u-(x-y)) 0 ∂n.dist ∂m.dist := by
  have := m.prob h
  have := n.prob k
  have g x := n.split k (f := fun y => max (u-(x-y)) 0) (int n.ae (by fun_prop))
  rw [pair, m.split h (int2 m.ae n.ae u)]
  conv => lhs; lhs; rhs; rhs; simp only [zero_sub,sub_neg_eq_add]
  simp_rw [g,sub_zero]
  rw [integral_add ((int2 m.dist_ae n.dist_ae u).const_mul _) (int m.dist_ae (by fun_prop)),
      integral_const_mul,integral_const_mul,m.high_eq h,low]
  ring

private lemma active_of {s : Set ℝ} (hs : IsOpen s) (h : s.Nonempty)
    (hn : ∀ t ∈ s, ∀ v ∈ s, 0 ≤ m.high (t-v)) :
    m.Active := by
  obtain ⟨x,hx⟩ := h
  have hc : Tendsto (fun u => u + x) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi 0) (tendsto_id.add (tendsto_const_nhds (x := x))) (a := (0:ℝ)))
  exact (hc.eventually (hs.mem_nhds hx)).mono fun u hu => by
    simpa using hn (u+x) hu x hx

theorem glued {s : Set ℝ} (hs : IsOpen s) (h : s.Nonempty)
    {l r j : ℝ → ℝ → ℝ} (lp : ∀ t u, 0 ≤ l t u) (rp : ∀ t u, 0 ≤ r t u)
    (el : ∀ t ∈ s, ∀ u ∈ s, l t u = n.d * m.high (t-u))
    (er : ∀ t ∈ s, ∀ u ∈ s, r t u = m.d * n.high (t-u))
    (ej : ∀ t ∈ s, ∀ u ∈ s, j t u = m.pair n (t-u)) :
    Glued s M (m.d * n.d) l r j := by
  have hm : m.Active :=
    m.active_of hs h fun t ht u hu =>
      nonneg_of_mul_nonneg_right (by rw [← el t ht u hu]; exact lp ..) n.pos
  have hn : n.Active :=
    n.active_of hs h fun t ht u hu =>
      nonneg_of_mul_nonneg_right (by rw [← er t ht u hu]; exact rp ..) m.pos
  exact ⟨_,_,⟨m.prob hm,m.dist_ae,fun t ht u hu => by
      rw [el t ht u hu,m.high_eq hm]; ring⟩,
    ⟨n.prob hn,n.dist_ae,fun t ht u hu => by rw [er t ht u hu,n.high_eq hn]; ring⟩,
    fun t ht u hu => (ej t ht u hu).trans (m.pair_eq n hm hn _)⟩

end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
