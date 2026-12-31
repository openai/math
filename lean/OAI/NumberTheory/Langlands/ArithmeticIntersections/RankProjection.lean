module

public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Projection as to a quotient object

For ScorePair projection. A small interface using map and comap, rank
of full preimages, kernel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

structure RankProjection (L M : Type) [CompleteLattice L] [Ranked L]
    [CompleteLattice M] [Ranked M] where
  map : L → M
  comap : M → L
  gc : GaloisConnection map comap
  mc y : map (comap y) = y
  cm x : comap (map x) = x ⊔ comap ⊥
  rc y : rk (comap y) = rk y + rk (comap ⊥)

namespace RankProjection

variable {L M : Type} [CompleteLattice L] [Ranked L]
    [CompleteLattice M] [Ranked M] (q : RankProjection L M)

theorem bot : q.map ⊥ = ⊥ := q.gc.l_bot

theorem top : q.map ⊤ = ⊤ := by
  apply top_unique
  exact le_trans (q.mc ⊤).symm.le (q.gc.monotone_l le_top)

theorem sup (x y) : q.map (x ⊔ y) = q.map x ⊔ q.map y := q.gc.l_sup

theorem rk_map (x) : rk (q.map x) = gap x (q.comap ⊥) := by
  rw [gap_eq, ← q.cm, q.rc, add_sub_cancel_right]

theorem gap_map (x y) : gap (q.map x) (q.map y) = gap x (y ⊔ q.comap ⊥) := by
  rw [gap_eq, ← q.sup, q.rk_map, q.rk_map, gap_eq, gap_eq, gap_eq, sup_assoc,
    sub_sub_sub_cancel_right]

theorem gap_map_le (x y) : gap (q.map x) (q.map y) ≤ gap x y := by
  rw [q.gap_map, gap, gap]
  exact sub_le_sub_left (rk_mono (inf_le_inf_left _ le_sup_left)) _

theorem rdist_map_le (x y) : rdist (q.map x) (q.map y) ≤ rdist x y :=
  add_le_add (q.gap_map_le ..) (q.gap_map_le ..)

theorem continuous [MetricSpace L] [RankMetric L] [MetricSpace M] [RankMetric M] :
    Continuous q.map := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_rdist, dist_eq_rdist]
  exact q.rdist_map_le x y

variable [CutOK L] [CutOK M]

/-- Push scores to the quotient. -/
def score (x : Score L) : Score M :=
  letI := Ranked.metricSpace L
  letI := Ranked.metricSpace M
  x.push q.map q.gc.monotone_l q.continuous q.bot q.top

@[simp] theorem score_ge (x t) : (q.score x).ge t = q.map (x.ge t) := rfl

@[simp] theorem score_gt (x t) : (q.score x).gt t = q.map (x.gt t) := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  exact x.gt_push t

theorem score_mono : Monotone q.score := fun _ _ h _ => q.gc.monotone_l (h _)

theorem score_const (t) : q.score (.constant t) = .constant t := by
  ext
  simp only [q.score_ge, Score.ge_constant]
  split_ifs <;> [exact q.top; exact q.bot]

theorem score_zero : q.score 0 = 0 := q.score_const 0

theorem score_sup (x y) : q.score (x ⊔ y) = q.score x ⊔ q.score y := by
  apply Score.ext_gt
  intro t
  simp only [Score.gt_sup, q.score_gt, q.sup]

theorem score_map (x) {φ : ℝ → ℝ} (h : Monotone φ) :
    q.score (Score.map x φ h) = (q.score x).map φ h := by
  apply Score.ext_gt
  intro t
  simp only [q.score_gt, Score.gt_map, q.gc.l_iSup, q.score_ge]

theorem score_addConst (x t) : q.score (Score.addConst x t) = (q.score x).addConst t :=
  q.score_map x _

theorem score_scale (x t) : q.score (Score.scale x t) = (q.score x).scale t :=
  q.score_map x _

theorem score_inRange {x : Score L} {a b} (h : x.InRange a b) :
    (q.score x).InRange a b :=
  ⟨q.score_const a ▸ q.score_mono h.1, q.score_const b ▸ q.score_mono h.2⟩

theorem score_bounded {x : Score L} (h : x.Bounded) : (q.score x).Bounded :=
  let ⟨a, b, h⟩ := h
  ⟨a, b, q.score_inRange h⟩

end RankProjection
end OAI.NumberTheory.Langlands.ArithmeticIntersections
