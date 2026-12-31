module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Blends

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Dense
public import OAI.NumberTheory.Langlands.RankSpan
public import OAI.NumberTheory.Langlands.RankHomScore
public import OAI.NumberTheory.Langlands.RankedDegree
import OAI.NumberTheory.Langlands.RankHom.RankHomLiftScore
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Degree.DegreeSlice

/-!
# Trimming a comparison
-/

public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair

variable {L M N : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M] [CompleteLattice N] [Ranked N] [CutOK N]
    (D : Degree L) (F : Degree M) (e : N → EReal)
    (P : ScorePair L M) (s : RankSpan M N)

/-- Finite costs through the span. -/
structure Keeping : Prop where
  visible (v) : F v ≠ ⊥ → s.Visible v
  cost (w) : e (s.dst w) = F (s.src w)

/-- Trim to the final target and keep only finite-cost levels. -/
def trimmed : ScorePair L N where
  ratio := P.ratio
  pos := P.pos
  rel f g := (∀ t, D (f.gt t) ≠ ⊥) ∧ ∃ z, P.rel f (s.src.mapScore z) ∧ s.dst.mapScore z = g
  const a := by
    refine ⟨fun t => ?_, .constant a, by simpa using P.const a, by simp⟩
    rw [Score.gt_constant]
    split
    · exact D.top_ne_bot
    · exact D.bot_ne_bot
  shift_rel := by
    rintro f _ ⟨hf,z,hz,rfl⟩ a
    exact ⟨fun t => by rw [Score.gt_addConst]; exact hf _, z.addConst a,
      by simpa using hz.shift a, by simp⟩
  scale_rel := by
    rintro f _ ⟨hf,z,hz,rfl⟩ a
    refine ⟨fun t => ?_, z.scale a, by simpa using hz.scale a, by simp⟩
    rcases le_or_gt a 0 with ha|ha
    · rw [Score.scale_neg_or_zero _ ha, Score.zero_def, Score.gt_constant]
      split
      · exact D.top_ne_bot
      · exact D.bot_ne_bot
    · rw [Score.gt_scale _ ha]
      exact hf _
  sup_rel := by
    rintro f _ g _ ⟨hf,z,hz,rfl⟩ ⟨hg,w,hw,rfl⟩
    refine ⟨fun t => ?_, z ⊔ w, by simpa using hz.sup hw, by simp⟩
    rw [Score.gt_sup]
    exact (D.finite_sup_inf (hf _) (hg _)).1
  rank_gt := by
    rintro f _ ⟨_, z, hz, rfl⟩ t
    simpa using P.rank_gt hz t
  bounded_left := fun h =>
    let ⟨_,_,hz,_⟩ := h
    hz.bounded.1

theorem trimmed_ratio : (P.trimmed D s).ratio = P.ratio := by exact Eq.refl _

variable {D F e P s}

theorem trimmed_rel {f g} (h : (P.trimmed D s).rel f g) :
    ∃ z, P.rel f (s.src.mapScore z) ∧ s.dst.mapScore z = g := h.2

theorem trimmed_cut {u v} (h : (P.trimmed D s).cut u v) :
    D u ≠ ⊥ ∧ ∃ w, P.cut u (s.src w) ∧ s.dst w = v := by
  rcases h with ⟨f,g,⟨hf,z,hz,rfl⟩,rfl,rfl⟩
  exact ⟨hf _, z.gt 0, by simpa using hz.gt 0, by simp⟩

structure Saved (D : Degree L) (F : Degree M) (e : N → EReal)
    (P : ScorePair L M) (s : RankSpan M N) : Prop where
  keeping : Keeping F e s
  level {u v} : P.cut u v → F v = P.ratio * D u

theorem trimmed_blends (h : P.Blends D) : (P.trimmed D s).Blends D := by
  rintro f _ g _ ⟨_,z,hz,rfl⟩ ⟨_,w,hw,rfl⟩ hp hb
  exact ⟨hb, z+w, by simpa using h hz hw hp hb, by simp⟩

variable (k : Saved D F e P s)
include k

theorem Saved.costs : (P.trimmed D s).Costs D e := by
  intro u v h
  obtain ⟨hu, w, hw, rfl⟩ := trimmed_cut h
  exact ⟨hu, (k.keeping.cost w).trans (k.level hw)⟩

theorem Saved.mate {f g} (h : P.rel f g) (hf : ∀ t, D (f.gt t) ≠ ⊥) :
    ∃ y, (P.trimmed D s).rel f y := by
  have visible t : g.gt t ∈ Set.range s.src := by
    refine k.keeping.visible _ ?_
    rw [k.level (h.gt t), ← EReal.coe_toReal (D.ne_top _) (hf t), ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  choose x hx using visible
  have vis (t) : g.ge t ∈ Set.range s.src := by
    refine ⟨⨅ a, ⨅ (_ : a < t), x a, ?_⟩
    rw [Score.ge_eq_iInf_gt]
    simp only [RankHom.map_iInf, hx]
  obtain ⟨z,rfl⟩ := (s.src.exists_mapScore_eq_iff _ (by simp)).mpr vis
  exact ⟨_, hf, z, h, rfl⟩

theorem Saved.dense (hd : P.Dense D) : (P.trimmed D s).Dense D := by
  intro f hb hf hm
  have hm' z hz :=
    let ⟨g, ⟨y, hy⟩, h⟩ := hm z hz
    let ⟨_, hw, _⟩ := trimmed_rel hy
    show ∃ g, (∃ w, P.rel g w) ∧ g ≤ f ∧ z < g.mean from ⟨g, ⟨_,hw⟩, h⟩
  obtain ⟨y,hy⟩ := hd f hb hf hm'
  exact k.mate hy hf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair
