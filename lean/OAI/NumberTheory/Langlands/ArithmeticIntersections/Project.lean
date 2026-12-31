module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Pair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankProjection

/-!
# Pairing after projecting by paired kernels
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {L L' M M' : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice L'] [Ranked L'] [CutOK L']
    [CompleteLattice M] [Ranked M] [CutOK M]
    [CompleteLattice M'] [Ranked M'] [CutOK M']

namespace RankProjection

variable (q : RankProjection L M)

/-- Upstairs degree agrees exactly, including kernel degree 0 (assuming lower endpoint zero).
This is the case of a saturated projection of neutrals. -/
def Costs (d : L → EReal) (e : M → EReal) : Prop :=
  ∀ v, d (q.comap v) = e v

/-- To recover charge on a projected reference vs a cut, boost above kernel.
Had we been allowed binary indicator references, we'd just charge on the upstairs
reference joined with a large multiple of the kernel indicator. Instead we can
boost with any reference whose strictly positive support is the kernel. -/
def Bills (b : Score L → L → ℝ) (c : Score M → M → ℝ) : Prop :=
  ∀ (x y : Score L) (_ : x.Bounded) (_ : y.Bounded) (_ : 0 ≤ x)
    (_ : y.gt 0 = q.comap ⊥) (v),
    Tendsto (fun n : ℝ =>
      b (x ⊔ y.scale n) (q.comap v) - b (x ⊔ y.scale n) (q.comap ⊥))
      atTop (𝓝 (c (q.score x) v))

end RankProjection

namespace ScorePair

variable (p : ScorePair L L') (q : RankProjection L M) (q' : RankProjection L' M')
  (h : p.cut (q.comap ⊥) (q'.comap ⊥))

/-- Pair the projected images. -/
def project : ScorePair M M' where
  ratio := p.ratio
  pos := p.pos
  rel x y := ∃ u v, p.rel u v ∧ q.score u = x ∧ q'.score v = y
  const a := ⟨_, _, p.const a, q.score_const a, q'.score_const a⟩
  shift_rel := by
    rintro _ _ ⟨_, _, hx, rfl, rfl⟩ a
    exact ⟨_, _, hx.shift a, q.score_addConst .., q'.score_addConst ..⟩
  scale_rel := by
    rintro _ _ ⟨_, _, hx, rfl, rfl⟩ a
    exact ⟨_, _, hx.scale a, q.score_scale .., q'.score_scale ..⟩
  sup_rel := by
    rintro _ _ _ _ ⟨_, _, hx, rfl, rfl⟩ ⟨_, _, hy, rfl, rfl⟩
    exact ⟨_, _, hx.sup hy, q.score_sup .., q'.score_sup ..⟩
  rank_gt := by
    rintro _ _ ⟨_, _, hx, rfl, rfl⟩ t
    rw [q.score_gt, q'.score_gt, q.rk_map, q'.rk_map]
    exact (hx.gt t).gap h
  bounded_left := by
    rintro _ _ ⟨_, _, hx, rfl, rfl⟩
    exact q.score_bounded hx.bounded.1

@[simp] theorem project_ratio : (p.project q q' h).ratio = p.ratio := rfl

variable {p q q'}

theorem rel.project {x y} (hx : p.rel x y) :
    (p.project q q' h).rel (q.score x) (q'.score y) := ⟨_, _, hx, rfl, rfl⟩

theorem cut.project {x y} (hx : p.cut x y)
    (h : p.cut (q.comap ⊥) (q'.comap ⊥)) :
    (p.project q q' h).cut (q.map x) (q'.map y) := by
  rcases hx with ⟨_, _, hx, rfl, rfl⟩
  rw [← q.score_gt, ← q'.score_gt]
  exact (hx.project h).gt 0

theorem project_cut_iff {x y} :
    (p.project q q' h).cut x y ↔ p.cut (q.comap x) (q'.comap y) := by
  constructor
  · rintro ⟨_, _, ⟨u, v, hx, rfl, rfl⟩, rfl, rfl⟩
    rw [q.score_gt, q'.score_gt, q.cm, q'.cm]
    exact (hx.gt 0).sup h
  · intro h'
    simpa only [q.mc, q'.mc] using h'.project h

theorem Costs.project {d d' e e'}
    (hp : p.Costs d d') (hq : q.Costs d e) (hq' : q'.Costs d' e') :
    (p.project q q' h).Costs e e' := by
  intro x y h'
  rw [←hq, ←hq']
  exact hp ((project_cut_iff h).mp h')

private theorem nonneg_project {x y}
    (hx : (p.project q q' h).rel x y) (h0 : 0 ≤ x) :
    ∃ u v, p.rel u v ∧ 0 ≤ u ∧ 0 ≤ v ∧ q.score u = x ∧ q'.score v = y := by
  have h1 := ((p.project q q' h).zero.le hx).mp h0
  rcases hx with ⟨u, v, hu, rfl, rfl⟩
  refine ⟨_, _, hu.sup p.zero, le_sup_right, le_sup_right, ?_, ?_⟩
  · rw [q.score_sup, q.score_zero, sup_eq_left.mpr h0]
  · rw [q'.score_sup, q'.score_zero, sup_eq_left.mpr h1]

theorem Bills.project {b b' c c'}
    (hp : p.Bills b b') (hq : q.Bills b c) (hq' : q'.Bills b' c') :
    (p.project q q' h).Bills c c' := by
  intro x x' v v' hx h0 hv
  simp only [project_ratio]
  rw [project_cut_iff] at hv
  obtain ⟨u, u', hu, hu0, hu'0, rfl, rfl⟩ := nonneg_project h hx h0
  obtain ⟨y, y', hy, hy0, hy'0⟩ := h
  refine tendsto_nhds_unique (hq' u' y' hu.bounded.2 hy.bounded.2 hu'0 hy'0 v')
    (((hq u y hu.bounded.1 hy.bounded.1 hu0 hy0 v).const_mul p.ratio).congr (fun n => ?_))
  have htest {w w'} (h : p.cut w w') := hp (hu.sup (hy.scale n)) (hu0.trans le_sup_left) h
  rw [mul_sub, ←htest hv, ←htest (show p.cut (q.comap ⊥) (q'.comap ⊥) from
    ⟨y, y', hy, hy0, hy'0⟩)]

end ScorePair
end OAI.NumberTheory.Langlands.ArithmeticIntersections
