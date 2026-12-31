module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Chirp

/-! # Replica background -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open Boiler EN Lab Filter _root_.MeasureTheory Topology TimeGroup
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {E : Engine B} {d : PosReal}
  {A U C : Lab finiteKit}
  {x : State (replica d E.X) A} {y : State (replica d E.X) U}
  {a b : ℝ} {u : RepSeq E.X A} {v : RepSeq E.X U}
  {σ τ : ℕ → ℝ}

private lemma split_abs {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (h : Integrable f μ)
    {c : ℝ} (k : ∀ t : Set Ω, MeasurableSet t → |∫ ω in t, f ω ∂μ| ≤ c) :
    (∫ ω, |f ω| ∂μ) ≤ c+c := by
  have m := h.aestronglyMeasurable
  let t := {ω | 0 ≤ m.mk f ω}
  have ht : MeasurableSet t := measurableSet_le measurable_const m.stronglyMeasurable_mk.measurable
  calc
    _ = ∫ ω, t.indicator f ω - tᶜ.indicator f ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [m.ae_eq_mk] with ω e
      by_cases p : ω ∈ t
      · rw [Set.indicator_of_mem p, Set.indicator_of_notMem (not_not.mpr p), sub_zero, e,
          abs_of_nonneg p]
      · rw [Set.indicator_of_notMem p, Set.indicator_of_mem p, zero_sub, e, abs_of_neg (not_le.mp p)]
    _ ≤ _ := by
      rw [integral_sub (h.indicator ht) (h.indicator ht.compl), integral_indicator ht,
        integral_indicator ht.compl, sub_eq_add_neg]
      exact add_le_add (abs_le.mp (k _ ht)).2 (neg_le.mpr (abs_le.mp (k _ ht.compl)).1)

private lemma bump {b z : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z) : 20*b*z ≤ 100*b*z := by
  gcongr; norm_num

private lemma spec_dist {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y : H} {b z : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z)
    (h : ∀ v, |⟪x,v⟫ - ⟪y,v⟫| ≤ 20 * ‖v‖ * b * z) :
    dist x y ≤ 100 * b * z := by
  apply le_trans _ (bump hb hz)
  rw [dist_eq_norm]
  rcases (norm_nonneg (x-y)).eq_or_lt with e|e
  · rw [← e]; positivity
  apply le_of_mul_le_mul_left _ e
  rw [← sq, ← real_inner_self_eq_norm_sq, inner_sub_left]
  exact (abs_le.mp (h _)).2.trans_eq (by ring)

private lemma dark_dist {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {a l b z : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (h : ∀ t, MeasurableSet t →
      |(∫ ω in t, f ω ∂μ) - (∫ ω in t, g ω ∂μ)| ≤ 20 * (a*l) * b * z) :
    (∫ ω, |f ω - g ω| ∂μ) ≤ 100 * a * l * b * z := by
  have k t (ht : MeasurableSet t) := h t ht
  simp_rw [← integral_sub hf.integrableOn hg.integrableOn] at k
  apply (split_abs (hf.sub hg) k).trans
  linarith only [show 0 ≤ a*l*b*z by positivity]

variable
  [ReplicaAPI] [ReplicaInteractionAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI] [HS.TraceAPI]

theorem Backed.background (h : E.Backed d) (S : E.Sonar) : (E.repl d).Background where
  spectral hx hy e :=
    spec_dist hy.nonneg dist_nonneg fun v =>
      (h.chirp_spectral S.toSource v).increment h.toCoreLaw S.sharp (S.rings_spectral v) hx hy e
  dark := by
    intro p hp r hr A U C x y a b hx hy e
    obtain ⟨mf,mg⟩ := h.pair_mem S.sharp hx hy e
    exact dark_dist
      ((h.shades S.toSource hp hr mf).mem.integrable (by norm_num))
      ((h.shades S.toSource hp hr mg).mem.integrable (by norm_num))
      (Real.sqrt_nonneg _) (logPrime_pos p).le hy.nonneg dist_nonneg
      fun _ ht =>
        (h.chirp_dark S.toSource hp hr ht).increment h.toCoreLaw S.sharp
          (S.rings_dark hp hr ht) hx hy e

end OAI.NumberTheory.Langlands.BlochKato.Engine
