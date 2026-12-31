module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Certificate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Scalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyProfile
import OAI.NumberTheory.Langlands.Profile.Continuous

/-!
# Restriction restated using energy; local integrability
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable [T2Space G] [SecondCountableTopology G]
  {N : Profile G → ℝ → ℝ → ℝ} {h : ℝ → Profile G → ℝ≥0∞} {E : (TimeGroup G → ℝ) → ℝ≥0∞}

omit [T2Space G] [SecondCountableTopology G] in
lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Semienergy.lsc_pair (e : Semienergy E) (f g : Profile G) :
    LowerSemicontinuous (fun z => E (f + g.zoom z).signal) := by
  intro z a ha
  obtain ⟨K,hK,hz⟩ := exists_compact_mem_nhds z
  have hc := f.hasCompactSupport.union (hK.mul g.hasCompactSupport)
  have hs (y) (hy : y ∈ K) :
      support (f + g.zoom y : Profile G) ⊆ tsupport f ∪ K * tsupport g := by
    intro x hx
    by_cases hf : f x ≠ 0
    · exact Or.inl (subset_tsupport f hf)
    refine Or.inr ⟨_,hy,_,subset_tsupport g ?_,mul_inv_cancel_left y x⟩
    change f x + g.zoom y x ≠ 0 at hx
    intro ht
    rw [Profile.zoom_apply,ht,not_not.mp hf,zero_div,zero_add] at hx
    exact hx rfl
  have hf : Continuous (fun y => f + g.zoom y) :=
    continuous_const.add (Profile.continuous_zoom continuous_const continuous_id')
  have ht : Tendsto (fun y => f + g.zoom y) (𝓝 z)
      (𝓝[{p : Profile G | support p ⊆ tsupport f ∪ K * tsupport g}] (f + g.zoom z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.continuousAt, mem_of_superset hz (fun _ hy => hs _ hy)⟩
  exact ht.eventually (e.signal_lsc hc _ (hs z (mem_of_mem_nhds hz)) a ha)

namespace Certificate

omit [T2Space G] [SecondCountableTopology G] in
lemma bound (c : Certificate N h E) {k : Profile G} (hk : k.Jordan) {d e : ℝ}
    (hw : Wide N k d e) :
    Law.Bound (fun f => E f.signal) k d e := by
  intro f g hf hg hf' hg'
  dsimp only
  simp_rw [c.intercept_eq _ hf, c.intercept_eq _ hg] at *
  have hm (z) := c.intercept_eq _ (hf.add (hg.zoom z))
  simp_rw [hm]
  exact c.restriction k hk _ _ hw f g hf hg hf' hg'

lemma local_integrable (c : Certificate N h E) (m : Market N) (he : Semienergy E)
    {f g : Profile G} (hf : f.Jordan) (hg : g.Jordan)
    (hf' : E f.signal ≠ ∞) (hg' : E g.signal ≠ ∞) :
    Measurable (fun z => E (f + g.zoom z⁻¹).signal) ∧
    ∀ K : Set (TimeGroup G), IsCompact K →
      (∫⁻ z in K, E (f + g.zoom z⁻¹).signal ∂kappa G) < ∞ := by
  refine ⟨(he.lsc_pair f g).measurable.comp measurable_inv, fun K hK => ?_⟩
  obtain ⟨k,hk,-,-,hk1⟩ := Profile.exists_bump hK isOpen_univ (subset_univ _) 1
  obtain ⟨d,hd⟩ := exists_gt k.moment
  have hj := Profile.Jordan.of_continuous hk
  obtain ⟨e,hw⟩ := (m.eventually_wide hj hd).exists
  rw [← lintegral_indicator hK.measurableSet]
  refine lt_of_le_of_lt (le_trans (lintegral_mono ?_) (c.bound hj hw f g hf hg hf' hg')) ?_
  · intro z
    by_cases hz : z ∈ K
    · simp [hz,hk1 z hz]
    · simp [hz]
  · finiteness

end Certificate

omit [T2Space G] in
lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.IsEnergy.local_existence (he : IsEnergy E)
    {U : Set (TimeGroup G)} (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ f : Profile G, tsupport f ⊆ U ∧ f.Jordan ∧ f.mass = 1 ∧ E f ≠ ∞ := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨g,hg,-,hc,hs,hgx,h0,-,hf⟩ :=
    he.cutoff {x} U isCompact_singleton hU (singleton_subset_iff.mpr hx)
  let f : Profile G := ⟨g, .of_continuous hg hc,h0⟩
  have hm : 0 < f.mass := integral_pos_of_integrable_nonneg_nonzero (x := x) hg f.integrable h0
    (by rw [nhdsSet_singleton] at hgx; rw [show f x = 1 from hgx.self_of_nhds]; exact one_ne_zero)
  let a : ℝ≥0 := ⟨_,inv_nonneg.mpr hm.le⟩
  refine ⟨a • f, ?_, (Profile.Jordan.of_continuous (f := f) hg).smul _, ?_, ?_⟩
  · refine (closure_mono ?_).trans hs
    intro y hy hz
    apply hy
    rw [Profile.smul_apply, show f y = 0 from hz, mul_zero]
  · rw [Profile.mass_smul]; exact inv_mul_cancel₀ hm.ne'
  · rw [he.profile_smul]; exact ENNReal.mul_ne_top (by finiteness) hf


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
