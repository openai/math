module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.DeltaExists
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Dilute
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Amplification
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.Analysis.Langlands.Conv
import OAI.Analysis.Langlands.SignalDensity

/-!
# Seed smoothing and extension from triples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

namespace SpecSky

open Analysis.Langlands

open scoped Frobenius Topology ContDiff Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable {s : SpecSky E S h}

variable [SecondCountableTopology G]

lemma stir_assoc (f g k : Profile G) : stir (stir f g) k = stir f (stir g k) :=
  Profile.coe_injective (mulConv_assoc f.isSignal g.isSignal k.isSignal)

lemma mass_stir (f g : Profile G) : (stir f g).mass = f.mass * g.mass :=
  integral_mulConv f.isSignal g.isSignal

lemma seed_finite (s : SpecSky E S h) (f : Profile G) {d : Profile G} (hd : E d ≠ ⊤) :
    E (stir (stir f d) d) ≠ ⊤ := by
  rw [stir_assoc, coe_stir, coe_stir, ← measConv_densityMeasure f.measurable f.nonneg]
  have := densityMeasure_finite f.integrable f.nonneg
  refine ne_top_of_le_ne_top ?_ (s.input.measure_conv d.isSignal d.nonneg hd
    d.isSignal d.nonneg hd _ this (f.isSignal.densityMeasure_compact))
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) hd) hd

lemma Q_stir (s : SpecSky E S h) (f : Profile G) {d : Profile G} (hd : d.mass = 1) :
    s.Q (spec (stir f d)) ≤ s.Q (spec f) := by
  rw [spec_stir]
  exact ENNReal.tsum_le_tsum fun p ↦ ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (spec_contract hd p (spec f p)) _) (s.wt_nonneg p))

omit [SecondCountableTopology G] in
lemma Approx.lsc {f : ℕ → Profile G} {g : Profile G} (s : SpecSky E S h)
    (hf : Approx f g) {b} (hb : ∀ n, E (f n) ≤ b) :
    E g ≤ b := by
  obtain ⟨h,K,hK,hf⟩ := hf
  obtain ⟨m,hm⟩ := eventually_atTop.mp hf
  have ht := h.comp (tendsto_add_atTop_nat m)
  refine (s.input.lsc (hK.union g.hasCompactSupport) (fun n ↦ f (n+m)) g
    g.isSignal g.nonneg (fun _ hz ↦ .inr (subset_tsupport _ hz))
    (fun n ↦ ⟨(f _).isSignal, (f _).nonneg,
      fun _ hz ↦ .inl (hm _ (Nat.le_add_left ..) hz)⟩) ?_).trans ?_
  · simpa [comp_def, Profile.dist_eq] using tendsto_iff_dist_tendsto_zero.mp ht
  · exact liminf_le_of_frequently_le (Frequently.of_forall fun _ ↦ hb _)

variable [T2Space G]

lemma of_lower_cancels (hl : s.Lower) (hc : s.Cancels) : s.Exact := by
  obtain ⟨a,ha,hb⟩ := bright_delta (G := G)
  obtain ⟨d,hd,de⟩ := s.tiny_exists
  let u n := stir (stir (a n) (d n)) (d n)
  have um n : (u n).mass = 1 := by simp [u, mass_stir, ha.prob, hd.prob]
  have ub n : Bright (u n) := ((hb n).stir_left _).stir_left _
  have ue n := s.seed_finite (a n) (de n)
  have step {f : ℕ → Profile G} {g} (h : Approx f g) :
      Approx (fun n ↦ stir (f n) (u n)) g := by
    simp only [u, ← stir_assoc]
    exact ((h.stir_delta ha).stir_delta hd.delta).stir_delta hd.delta
  intro F hF hn
  let f : Profile G := ⟨F,hF,hn⟩
  rw [spectralEnergy_eq_Q]
  change E f = s.Q (spec f)
  refine le_antisymm ?_ (hl f)
  refine (step (step (step (Approx.const f)))).lsc s fun n ↦ ?_
  have he : E (stir f (u n)) ≠ ⊤ := by
    simp only [u, ← stir_assoc]
    exact s.seed_finite _ (de n)
  calc
    _ ≤ _ := amplify_triple hl hc ((ub n).stir_right f) (ub n) (ub n) he (ue n) (ue n)
    _ ≤ _ := s.Q_stir _ (um n)
    _ ≤ _ := s.Q_stir _ (um n)
    _ ≤ _ := s.Q_stir _ (um n)

/-- An array achieved as a limit (on atoms, with envelopes). -/
def Achievable (s : SpecSky E S h) (x : Grid G) : Prop :=
  ∃ g : ℕ → Profile G, (∀ n, Bright (g n)) ∧ s.Melts atTop (fun n ↦ spec (g n)) x

variable {x : Grid G}

lemma Achievable.regularize (hx : s.Achievable x) :
    ∃ g : ℕ → Profile G, (∀ n, Bright (g n)) ∧ (∀ n, E (g n) ≠ ⊤) ∧
      s.Melts atTop (fun n ↦ spec (g n)) x := by
  obtain ⟨f,hf,h⟩ := hx
  obtain ⟨d,hd,de⟩ := s.tiny_exists
  refine ⟨fun n ↦ stir (stir (f n) (d n)) (d n),
    fun n ↦ ((hf n).stir_left _).stir_left _,fun n ↦ s.seed_finite _ (de n),?_⟩
  simp only [spec_stir]
  have hm := hd.delta.drifts s
  simpa only [one_mul] using (h.mul_left hm).mul_left hm

lemma Achievable.dual (hx : s.Achievable x) (f : Profile G) (he : E f ≠ ⊤) :
    0 ≤ (E f).toReal + s.q x + s.cross (spec f) x := by
  obtain ⟨g,hg,ge,h⟩ := hx.regularize
  exact ge_of_tendsto' ((tendsto_const_nhds.add h.q).add (h.cross (mild_spec f).drifts))
    (fun n ↦ s.dual_profile he (hg n) (ge n))

omit [T2Space G] [SecondCountableTopology G] in
lemma Exact.eq_Q (h : s.Exact) (f : Profile G) : E f = s.Q (spec f) :=
  (h _ f.isSignal f.nonneg).trans (s.spectralEnergy_eq_Q _)

omit [SecondCountableTopology G] in
lemma Exact.bright (h : s.Exact) {f : Profile G} (hf : Bright f) :
    (E f : EReal) = s.q (spec f) :=
  (congrArg _ (h.eq_Q f)).trans (hf.fast s).coe_Q

lemma Exact.q_mul (h : s.Exact) (hx : s.Achievable x) :
    s.q (x*x) ≤ s.q x * s.q x := by
  obtain ⟨g,hg,ge,hm⟩ := hx.regularize
  refine le_of_tendsto_of_tendsto' (hm.mul_left hm.drifts).q (hm.q.mul hm.q) (fun n ↦ ?_)
  have le : (E (stir (g n) (g n)) : EReal) ≤ ↑(E (g n) * E (g n)) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (s.input.conv (g n).isSignal (g n).nonneg (ge n) (g n).isSignal (g n).nonneg (ge n))
  rw [h.bright ((hg n).stir_left _), spec_stir, EReal.coe_ennreal_mul, h.bright (hg n),
    ← EReal.coe_mul] at le
  exact_mod_cast le

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
