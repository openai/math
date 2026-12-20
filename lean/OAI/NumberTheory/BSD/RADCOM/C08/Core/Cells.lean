module

public import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts

/-!
# Small cell induction

A convenient proof pattern for profiles: local to global arguments on a measurable
domain, by decomposing it into finitely many measurable pieces on which a bounded
function has small oscillation. We provide an elimination form: for proving that
the domain has a property stable under finite disjoint unions, we may assume that
the domain has small oscillation. No need to actually work with partitions.

Also: uniform relative oscillation estimates for the frequency `Z.R`.
-/

public section
noncomputable section
open Set Filter MeasureTheory Bornology
namespace OAI.NumberTheory.BSD.RADCOM

/-- Measurable domain induction. -/
theorem cell_induction {α β : Type*} [MeasurableSpace α]
    [PseudoMetricSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {s : Set α} (hs : MeasurableSet s) {f : α → β} (hf : Measurable f)
    (hb : TotallyBounded (f '' s)) {ε : ℝ} (hε : 0 < ε)
    (P : Set α → Prop)
    (union : ∀ ⦃a b⦄, a ⊆ s → b ⊆ s → MeasurableSet a → MeasurableSet b →
      Disjoint a b → P a → P b → P (a ∪ b))
    (small : ∀ ⦃a⦄, a ⊆ s → MeasurableSet a →
      (∀ ⦃x⦄, x ∈ a → ∀ ⦃y⦄, y ∈ a → dist (f x) (f y) < ε) → P a) :
    P s := by
  obtain ⟨T,hT,h⟩ := Metric.totallyBounded_iff.mp hb (ε / 2) (half_pos hε)
  suffices ∀ a ⊆ s, MeasurableSet a →
      (∀ x ∈ a, ∃ t ∈ T, dist (f x) t < ε / 2) → P a by
    apply this _ le_rfl hs
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (h (mem_image_of_mem _ hx))
    exact ⟨i,hi,hxi⟩
  clear h
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    intro a ha hma hc
    apply small ha hma
    intro x hx
    obtain ⟨_, ht, _⟩ := hc x hx
    exact ht.elim
  | @insert t T _ _ ih =>
    intro a ha hma hc
    let U := f ⁻¹' Metric.ball t (ε / 2)
    have hm : MeasurableSet U := Metric.isOpen_ball.measurableSet.preimage hf
    have ha₁ : a \ U ⊆ s := sdiff_subset.trans ha
    have ha₂ : a ∩ U ⊆ s := inter_subset_left.trans ha
    rw [← sdiff_union_inter a U]
    apply union ha₁ ha₂ (hma.diff hm) (hma.inter hm) disjoint_sdiff_inter
    · apply ih _ ha₁ (hma.diff hm)
      intro x hx
      obtain ⟨t',rfl|ht,hxt⟩ := hc x hx.1
      · exact (hx.2 hxt).elim
      · exact ⟨t',ht,hxt⟩
    · apply small ha₂ (hma.inter hm)
      intro x hx y hy
      exact (dist_triangle_right _ _ t).trans_lt <| (add_lt_add
        (show dist _ _ < ε / 2 from hx.2) (show dist _ _ < ε / 2 from hy.2)).trans_eq
          (add_halves ε)


/-- On a short log-shift a bounded thickness need increase only slightly
to compensate for frequency. -/
lemma exists_exp_mul_le (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃s t a : ℝ⦄, s ≤ t + δ → 0 ≤ a → a ≤ M →
      Real.exp s * a ≤ Real.exp t * (a + ε) := by
  obtain ⟨δ,hδ,h⟩ : ∃ δ > 0, (Real.exp δ - 1) * M < ε := by
    have h' : ∀ᶠ d in nhds (0:ℝ), (Real.exp d - 1) * M < ε :=
      ((Real.continuous_exp.sub continuous_const).mul continuous_const).continuousAt.eventually
        (gt_mem_nhds (by simpa using hε))
    exact (eventually_mem_nhdsWithin.and (h'.filter_mono (nhdsWithin_le_nhds
      (s := Ioi (0:ℝ))))).exists
  refine ⟨δ,hδ,?_⟩
  intro s t a hst ha haM
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hst) ha).trans ?_
  rw [Real.exp_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos t).le
  rw [← sub_le_iff_le_add', ← sub_one_mul]
  exact (mul_le_mul_of_nonneg_left haM (sub_nonneg.mpr (Real.one_le_exp hδ.le))).trans h.le

namespace Z

variable {G : QGroup} {x y : Z G}

lemma dist_t_le (x y : Z G) : dist x.t y.t ≤ dist x y :=
  (le_max_left _ _).trans_eq (dist_eq ..).symm

lemma t_le_add {d : ℝ} (h : dist x y ≤ d) : x.t ≤ y.t + d :=
  sub_le_iff_le_add'.mp <| (le_abs_self _).trans ((dist_t_le ..).trans h)

lemma R_le_mul_exp {d : ℝ} (h : dist x y ≤ d) : x.R ≤ y.R * Real.exp d :=
  (Real.exp_le_exp.mpr (t_le_add h)).trans_eq (Real.exp_add ..)

lemma R_le_exp_mul {d : ℝ} (h : dist x y ≤ d) : x.R ≤ Real.exp d * y.R :=
  (R_le_mul_exp h).trans_eq (mul_comm ..)

/-- Smaller metric-scale variation gives uniform additive slack when
working with frequency times thickness. -/
lemma exists_R_mul_le (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃x y : Z G⦄ ⦃a : ℝ⦄, dist x y ≤ δ → 0 ≤ a → a ≤ M →
      x.R * a ≤ y.R * (a + ε) := by
  obtain ⟨δ,hδ,h⟩ := exists_exp_mul_le M hε
  exact ⟨δ,hδ,fun _ _ _ hxy => h (t_le_add hxy)⟩

end Z
end OAI.NumberTheory.BSD.RADCOM
