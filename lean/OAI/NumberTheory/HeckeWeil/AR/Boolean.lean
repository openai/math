module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.NumberTheory.HeckeWeil.AR.TileScore

/-!
# Boolean subfield

Complemented coordinates generate a σ-algebra of events representable
by cuts. The distance–mass identity is crucial for countable operations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

open scoped symmDiff

namespace Tiles

variable {X : Type*} [Flags X] {D : Set (Obj X)}
    {μ : Measure (X → ℝ)} {c : ℝ} (h : Tiles D μ c)

/-- Event is represented by a patch object, mod null. -/
def Represents (_ : Tiles D μ c) (A : Set (X → ℝ)) : Prop :=
  ∃ U ∈ D, seen U =ᵐ[μ] A

include h

lemma empty : h.Represents ∅ := ⟨_, h.bot_mem, h.seen_bot⟩

lemma whole : h.Represents univ := ⟨_, h.top_mem, h.seen_top⟩

lemma union {A B} : h.Represents A → h.Represents B → h.Represents (A ∪ B)
  | ⟨_, hu, eu⟩, ⟨_, hv, ev⟩ => ⟨_, h.sup_mem hu hv, (h.seen_sup hu hv).trans (eu.union ev)⟩

lemma inter {A B} : h.Represents A → h.Represents B → h.Represents (A ∩ B)
  | ⟨_, hu, eu⟩, ⟨_, hv, ev⟩ => ⟨_, h.inf_mem hu hv, (h.seen_inf hu hv).trans (eu.inter ev)⟩

lemma delta {U V} (hu : U ∈ D) (hv : V ∈ D) :
    μ.real (seen U ∆ seen V) = c * dist U V := by
  have := h.finite
  have sub : seen U ∩ seen V ⊆ seen U ∪ seen V :=
    inter_subset_left.trans subset_union_left
  erw [symmDiff_eq_sup_sdiff_inf, measureReal_sdiff sub
    ((measurableSet_seen _).inter (measurableSet_seen _)),
    ← measureReal_congr (h.seen_sup hu hv), ← measureReal_congr (h.seen_inf hu hv),
    h.mass (h.sup_mem hu hv), h.mass (h.inf_mem hu hv), dist_eq_d1, d1_eq_sub, mul_sub]

lemma limit {A : Set (X → ℝ)} (ma : MeasurableSet A)
    (B : ℕ → Set (X → ℝ)) (r : ∀ n, h.Represents (B n))
    (lim : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ B n ↔ ω ∈ A) : h.Represents A := by
  have := h.finite
  choose U hu e using r
  let S n := seen (U n) ∆ A
  have ms n : MeasurableSet (S n) := (measurableSet_seen _).symmDiff ma
  have p : Tendsto (fun n => μ.real (S n)) atTop (𝓝 0) := by
    simp_rw [← integral_indicator_one (ms _)]
    rw [← integral_zero (α := X → ℝ) (μ := μ) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((measurable_const (a := (1 : ℝ))).indicator (ms n)).aestronglyMeasurable)
      (integrable_const _)
      (fun n => .of_forall fun ω => by by_cases g : ω ∈ S n <;> simp [g])
    filter_upwards [lim, ae_all_iff.mpr e] with ω k j
    refine tendsto_const_nhds.congr' (k.mono fun n hn => (indicator_of_notMem ?_ _).symm)
    have z : ω ∈ seen (U n) ↔ ω ∈ A := (Iff.of_eq (j n)).trans hn
    simp [S, mem_symmDiff, z]
  obtain ⟨V, hv, t⟩ : ∃ V ∈ D, Tendsto (fun n => c * dist V (U n)) atTop (𝓝 0) := by
    rcases h.nonneg.eq_or_lt with k | k
    · exact ⟨_, h.top_mem, by simp [← k]⟩
    have ca : CauchySeq U := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
      refine squeeze_zero (fun _ => dist_nonneg) ?_
        (show Tendsto (fun n : ℕ × ℕ => (μ.real (S n.1) + μ.real (S n.2)) / c) _ _ from ?_)
      · intro n
        rw [le_div_iff₀' k, ← h.delta (hu _) (hu _)]
        dsimp only [S]
        rw [symmDiff_comm (seen (U n.2))]
        exact measureReal_symmDiff_le _
      · simpa using ((p.comp tendsto_fst).add (p.comp tendsto_snd)).div_const c
    obtain ⟨V, t⟩ := cauchySeq_tendsto_of_complete ca
    exact ⟨V, h.closed.mem_of_tendsto t (.of_forall hu),
      by simpa using ((tendsto_const_nhds (x := V)).dist t).const_mul c⟩
  have z : μ.real (seen V ∆ A) ≤ 0 + 0 :=
    ge_of_tendsto' (t.add p) fun n => by
      rw [← h.delta hv (hu n)]
      exact measureReal_symmDiff_le _
  have zz : μ (seen V ∆ A) = 0 := by
    rw [← ofReal_measureReal, ENNReal.ofReal_eq_zero]
    simpa using z
  exact ⟨V, hv, by simpa using zz⟩

omit h in
/-- Events for which both the event itself and its complement are representable. -/
@[implicit_reducible] def σ (h : Tiles D μ c) : MeasurableSpace (X → ℝ) where
  MeasurableSet' A := MeasurableSet A ∧ h.Represents A ∧ h.Represents Aᶜ
  measurableSet_empty := ⟨.empty, h.empty, by rw [compl_empty]; exact h.whole⟩
  measurableSet_compl A ha := ⟨ha.1.compl, ha.2.2, by rw [compl_compl]; exact ha.2.1⟩
  measurableSet_iUnion A ha := by
    have ma := MeasurableSet.iUnion fun i => (ha i).1
    let B (n : ℕ) := ⋃ i < n, A i
    have r n : h.Represents (B n) ∧ h.Represents (B n)ᶜ := by
      induction n with
      | zero => simpa [B] using And.intro h.empty h.whole
      | succ n ih =>
        rw [show B (n + 1) = B n ∪ A n by ext; simp [B, le_iff_lt_or_eq, or_and_right, exists_or],
          compl_union]
        exact ⟨h.union ih.1 (ha n).2.1, h.inter ih.2 (ha n).2.2⟩
    have l : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ B n ↔ ω ∈ ⋃ i, A i := by
      refine .of_forall fun ω => ?_
      simp only [B, mem_iUnion, exists_prop]
      by_cases p : ∃ i, ω ∈ A i
      · obtain ⟨i, hi⟩ := p
        filter_upwards [eventually_gt_atTop i] with n hn
        exact iff_of_true ⟨i, hn, hi⟩ ⟨i, hi⟩
      · push Not at p
        simp [p]
    exact ⟨ma, h.limit ma B (fun n => (r n).1) l,
      h.limit ma.compl _ (fun n => (r n).2)
        (l.mono fun _ he => he.mono fun _ hn => hn.not)⟩

variable [LawTheory X] [StrikeAPI] [CutTheory X]

/-- Coordinates with opposites have representable superlevel events *and* (by
taking increasing limits of superlevel events of the opposite) representable
complements. -/
lemma boolean_le : booleanEvents (supported D) ≤ h.σ := by
  refine measurable_iff_comap_le.mp (@Measurable.of_eval _ _ _ h.σ _ _ fun x => ?_)
  rcases x with ⟨x, hx, y, hy, e⟩
  apply measurable_of_Ici
  intro t
  have ma := measurableSet_le (measurable_const (a := t)) (measurable_pi_apply (X := fun _ => ℝ) x)
  obtain ⟨s, _, ls, ts⟩ := exists_seq_strictAnti_tendsto (-t)
  refine ⟨ma, ⟨_, hx t, h.seen_cut hx t⟩, h.limit ma.compl (fun n => {ω | s n ≤ ω y})
    (fun n => ⟨_, hy (s n), h.seen_cut hy (s n)⟩) ?_⟩
  filter_upwards [h.ae_cadd hx hy, h.ae_zero] with ω k z
  rw [e, z] at k
  change ∀ᶠ n in atTop, s n ≤ ω y ↔ ¬ t ≤ ω x
  rcases le_or_gt (ω y) (-t) with p | p
  · exact .of_forall fun n => iff_of_false (by linarith [ls n]) (not_not.mpr (by linarith))
  · exact (ts.eventually (ge_mem_nhds p)).mono fun n hn => iff_of_true hn (by linarith)

lemma law : ScoreLaw (supported D) μ c where
  finite := h.finite
  mass := h.total
  lp := h.lp
  integral := h.mean
  integral_mul := h.integral_mul
  map_eval := h.map_eval
  map_diff := h.map_diff
  ae_zero := h.ae_zero
  ae_anchor := h.ae_anchor
  ae_inf := h.ae_inf
  ae_sup := h.ae_sup
  ae_shift := h.ae_shift
  ae_dil := h.ae_dil
  ae_cadd := h.ae_cadd
  ae_chord := h.ae_chord
  seen_cut := h.seen_cut
  seen_bot := h.seen_bot
  seen_top := h.seen_top
  ae_ind hu := h.ae_ind (h.ind_mem_iff.mp hu)
  measure_seen hu := h.mass (h.ind_mem_iff.mp hu)
  seen_inf hu hv := h.seen_inf (h.ind_mem_iff.mp hu) (h.ind_mem_iff.mp hv)
  seen_sup hu hv := h.seen_sup (h.ind_mem_iff.mp hu) (h.ind_mem_iff.mp hv)
  boolean ha := by
    obtain ⟨U, hu, e⟩ := (h.boolean_le _ ha).2.1
    exact ⟨U, h.ind_supported hu, e⟩

end Tiles

lemma MaxFlat.law {X : Type*} [Flags X] [CutTheory X] [LawTheory X] [StrikeAPI]
    {S : Set X} (h : MaxFlat S) {c : ℝ} (hc : 0 ≤ c) : ∃ μ, ScoreLaw S μ c := by
  obtain ⟨μ, k⟩ := h.panel.tiles hc
  rw [h.eq_supported]
  exact ⟨μ, k.law⟩

end OAI.NumberTheory.HeckeWeil.AR
