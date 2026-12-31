module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Project
import OAI.NumberTheory.Langlands.Profile.StepApprox
import OAI.NumberTheory.Langlands.Generators

/-!
# Carrying pairings

Given mates, obtain full data. Given steps on the left and paired projection kernels,
obtain steps and pairings on the right. Fullness persists by continuity.
-/

public section

open scoped Topology
open Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed

open Mixed
open scoped RankMetric

variable {K : GField} {L M : Type}
    [CompleteLattice L] [Ranked L]
    [CompleteLattice M] [Ranked M]
    {D : Reed K L} {E : Reed K M}
    {r r' s w u v : ℝ}

theorem Valid.full [MetricSpace L] [RankMetric L]
    (h : D.Valid r w) (hc : Continuous D.slot) :
    D.Full r w where
  toValid := h
  slot_rank f := by
    refine Profile.dense_step.induction ?_ ?_ f
    · exact fun _ => h.slot_rank_step
    · exact isClosed_eq (continuous_rk.comp hc) (by fun_prop)
  slot_sup f g := by
    suffices ∀ x : Profile K.G × Profile K.G,
        D.slot (x.1 ⊔ x.2) = D.slot x.1 ⊔ D.slot x.2 from this (f,g)
    intro x
    refine (Profile.dense_step.prod Profile.dense_step).induction ?_ ?_ x
    · exact fun _ hx => h.sup hx.1 hx.2
    · exact isClosed_eq (hc.comp (continuous_fst.sup continuous_snd))
        ((hc.comp continuous_fst).sup (hc.comp continuous_snd))

theorem Full.continuous_slot [MetricSpace L] [RankMetric L] (h : D.Full r w) :
    Continuous D.slot := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous fun g => dist (D.slot g) (D.slot f) := by
    simp only [dist_eq_rdist, rdist, gap_eq, ← h.slot_sup, h.slot_rank]
    fun_prop
  simpa using hc.tendsto f

variable [CutOK L] [CutOK M] {P : ScorePair L M}

theorem Admits.exists_sync (ha : D.Admits P) (hD : D.Valid r w) :
    ∃ E, E.Full (P.ratio * r) w ∧ D.Sync E P := by
  obtain ⟨E, h⟩ := ha.exists_matches hD
  have hE := h.valid hD
  let := Ranked.metricSpace M
  let F := {f : Profile K.G | f.Step}.domRestrict E.slot
  have hF : LipschitzWith (rk (⊤ : M) / w).toNNReal F := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    rw [Real.coe_toNNReal _ (div_nonneg hE.rk_pos.le hE.w_pos.le), dist_eq_rdist,
      mul_comm, ← mul_div_assoc]
    exact hE.rdist_le f.prop g.prop
  let E' := { E with slot := Profile.dense_step.extend F }
  have h' : D.Matches E' P := by
    refine ⟨fun {f} hf => ?_, h.index⟩
    rw [show E'.slot f = E.slot f from Profile.dense_step.extend_eq hF.continuous ⟨f,hf⟩]
    exact h.slot hf
  exact ⟨E', (h'.valid hD).full
    (Profile.dense_step.uniformContinuous_extend hF.uniformContinuous).continuous,
    h'.sync hD ha⟩

variable {L' M' : Type} [CompleteLattice L'] [Ranked L'] [CutOK L']
    [CompleteLattice M'] [Ranked M'] [CutOK M']
    {D' : Reed K L'} {i : Ix}

theorem Steps.ramp (q : RankProjection L L') (h : D.Steps D' i q.map)
    (hD : D.Valid r w) (hD' : D'.Valid r' v)
    {f : Profile K.G} (hf : f.Step) :
    q.score (D.ramp f) = D'.ramp f := by
  refine Score.ext_gt_nonneg (q.score_zero ▸ q.score_mono (D.ramp_nonneg f))
    (D'.ramp_nonneg f) fun s hs => ?_
  rw [q.score_gt, hD.gt_ramp hf hs, hD'.gt_ramp hf hs, h.slot (hf.smul _)]

private theorem pad (hi : 0 ≤ i) (p : Nat.Primes) (t s : ℝ) :
    i ⊔ Finsupp.single p (max (i p + t - s) 0) = i + Finsupp.single p (max (t-s) 0) := by
  change ∀ k, 0 ≤ i k at hi
  ext k
  by_cases hk : p = k
  · subst k
    rw [Finsupp.sup_apply, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same,
      add_max, add_zero, ← add_sub_assoc, max_comm (i p + t - s) 0, ← max_assoc,
      max_eq_left (hi p), max_comm]
  · simp [hk, hi k]

theorem Steps.weight (q : RankProjection L L') (h : D.Steps D' i q.map)
    (hD : D.Valid r w) (hD' : D'.Valid r' v)
    (hi : 0 ≤ i) (p : Nat.Primes) (t : ℝ) :
    q.score (D.weight p (i p + t)) = D'.weight p t := by
  have kill : q.map (D.index i) = ⊥ := by
    rw [← add_zero i, h.index le_rfl, hD'.index_zero]
  refine Score.ext_gt_nonneg (q.score_zero ▸ q.score_mono (D.weight_nonneg _ _))
    (D'.weight_nonneg _ _) fun s hs => ?_
  have hn (x : ℝ) : 0 ≤ Finsupp.single p (max x 0) :=
    Finsupp.single_nonneg.mpr (le_max_right _ _)
  rw [q.score_gt, hD.gt_weight _ _ hs, hD'.gt_weight _ _ hs, ← h.index (hn _),
    ← pad hi, hD.index_sup hi (hn _), q.sup, kill, bot_sup_eq]

theorem Sync.project_valid (h : D.Sync E P) (hD : D.Valid r w)
    (hE : E.Valid s u) (hD' : D'.Valid r' v) (hi : 0 ≤ i)
    (q : RankProjection L L') (q' : RankProjection M M')
    (step : D.Steps D' i q.map)
    (ker : P.cut (q.comap ⊥) (q'.comap ⊥)) :
    (E.project i q'.map).Valid (P.ratio * r') v ∧
    D'.Sync (E.project i q'.map) (P.project q q' ker) := by
  let E' := E.project i q'.map
  have hm : D'.Matches E' (P.project q q' ker) := by
    refine ⟨fun hf => ?_, fun hj => ?_⟩
    · rw [← step.slot hf]
      exact (h.slot hD hE hf).project ker
    · rw [← step.index hj]
      exact (h.index hD hE (add_nonneg hi hj)).project ker
  have he := hm.valid hD'
  have s' : E.Steps E' i q'.map := ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨he, fun hf => ?_, fun p t => ?_⟩
  · change (P.project q q' ker).rel (D'.ramp _) (E'.ramp _)
    rw [← step.ramp q hD hD' hf, ← s'.ramp q' hE he hf]
    exact (h.ramp hf).project ker
  · change (P.project q q' ker).rel (D'.weight p t) (E'.weight p t)
    rw [← step.weight q hD hD' hi, ← s'.weight q' hE he hi]
    exact (h.weight ..).project ker

theorem Sync.project_full (h : D.Sync E P) (hD : D.Valid r w)
    (hE : E.Full s u) (hD' : D'.Valid r' v) (hi : 0 ≤ i)
    (q : RankProjection L L') (q' : RankProjection M M')
    (step : D.Steps D' i q.map)
    (ker : P.cut (q.comap ⊥) (q'.comap ⊥)) :
    (E.project i q'.map).Full (P.ratio * r') v ∧
    D'.Sync (E.project i q'.map) (P.project q q' ker) := by
  obtain ⟨hv, hs⟩ := h.project_valid hD hE.toValid hD' hi q q' step ker
  let := Ranked.metricSpace M
  let := Ranked.metricSpace M'
  exact ⟨hv.full (q'.continuous.comp hE.continuous_slot), hs⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed
