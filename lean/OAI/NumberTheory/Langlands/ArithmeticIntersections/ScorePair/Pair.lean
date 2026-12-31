module

public import OAI.NumberTheory.Langlands.Score.Score
public import Mathlib.Data.EReal.Operations

/-!
# Pairs after restriction

Common API at the output of the restriction theorem, for transferring
height and local comparisons; cf. `fixed:pairing` and `fixed:restriction`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable (L M : Type) [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]

/-- A relation pairing (some) bounded scores on two lattices.
`ratio` multiplies all extensive quantities in the direction first → second.
Score values are intensive: we get equality of laws up to that multiplier,
indeed of pair laws since one can test joins of levels.
-/
structure ScorePair where
  ratio : ℝ
  pos : 0 < ratio
  rel : Score L → Score M → Prop
  const (a) : rel (.constant a) (.constant a)
  shift_rel {x y} : rel x y → ∀ a, rel (x.addConst a) (y.addConst a)
  scale_rel {x y} : rel x y → ∀ a, rel (x.scale a) (y.scale a)
  sup_rel {x y x' y'} : rel x y → rel x' y' → rel (x ⊔ x') (y ⊔ y')
  rank_gt {x y} : rel x y → ∀ t, rk (y.gt t) = ratio * rk (x.gt t)
  bounded_left {x y} : rel x y → x.Bounded

namespace ScorePair

variable {L M} (p : ScorePair L M)

/-- Strict level cuts of paired scores. -/
def cut (u : L) (v : M) : Prop :=
  ∃ x y, p.rel x y ∧ x.gt 0 = u ∧ y.gt 0 = v

/-- Agreement of (finite) degrees up to multiplier on paired cuts. -/
def Costs (d : L → EReal) (e : M → EReal) : Prop :=
  ∀ ⦃u v⦄, p.cut u v → d u ≠ ⊥ ∧ e v = p.ratio * d u

/-- Agreement of local charges between a paired score (nonnegative) and a paired cut. -/
def Bills (b : Score L → L → ℝ) (b' : Score M → M → ℝ) : Prop :=
  ∀ ⦃x y u v⦄, p.rel x y → 0 ≤ x → p.cut u v → b' y v = p.ratio * b x u

theorem zero : p.rel 0 0 := p.const 0

theorem top : p.cut ⊤ ⊤ := by
  refine ⟨_, _, p.const 1, top_unique ?_, top_unique ?_⟩
  · exact le_trans (by simp) (Score.ge_le_gt _ zero_lt_one)
  · exact le_trans (by simp) (Score.ge_le_gt _ zero_lt_one)

theorem bot : p.cut ⊥ ⊥ := by
  refine ⟨_, _, p.const (-1), bot_unique ?_, bot_unique ?_⟩
  · exact le_trans (Score.gt_le_ge _ _) (by simp)
  · exact le_trans (Score.gt_le_ge _ _) (by simp)

variable {p} {u u' : L} {v v' : M}

theorem cut.rk (h : p.cut u v) : rk v = p.ratio * rk u := by
  rcases h with ⟨_, _, h, rfl, rfl⟩
  exact p.rank_gt h _

theorem cut.sup (h : p.cut u v) (h' : p.cut u' v') : p.cut (u ⊔ u') (v ⊔ v') := by
  rcases h with ⟨_, _, h, rfl, rfl⟩
  rcases h' with ⟨_, _, h', rfl, rfl⟩
  exact ⟨_, _, p.sup_rel h h', Score.gt_sup .., Score.gt_sup ..⟩

theorem cut.gap (h : p.cut u v) (h' : p.cut u' v') :
    gap v v' = p.ratio * gap u u' := by
  rw [gap_eq, gap_eq, mul_sub, (h.sup h').rk, h'.rk]

theorem cut.rdist (h : p.cut u v) (h' : p.cut u' v') :
    rdist v v' = p.ratio * rdist u u' := by
  rw [Langlands.rdist, Langlands.rdist, mul_add, h.gap h', h'.gap h]

theorem cut.rk_inf (h : p.cut u v) (h' : p.cut u' v') :
    Ranked.rk (v ⊓ v') = p.ratio * Ranked.rk (u ⊓ u') := by
  have e := h.gap h'
  rwa [Langlands.gap, Langlands.gap, mul_sub, h.rk, sub_right_inj] at e

theorem cut.le (h : p.cut u v) (h' : p.cut u' v') : u ≤ u' ↔ v ≤ v' := by
  rw [← gap_eq_zero, ← gap_eq_zero, h.gap h', mul_eq_zero, or_iff_right p.pos.ne']

theorem cut.eq (h : p.cut u v) (h' : p.cut u' v') : u = u' ↔ v = v' := by
  rw [le_antisymm_iff, h.le h', h'.le h, ← le_antisymm_iff]

variable {x x' : Score L} {y y' : Score M}

theorem rel.sup (h : p.rel x y) (h' : p.rel x' y') : p.rel (x ⊔ x') (y ⊔ y') := p.sup_rel h h'

theorem rel.shift (h : p.rel x y) (a) :
    p.rel (x.addConst a) (y.addConst a) := p.shift_rel h a

theorem rel.scale (h : p.rel x y) (a) :
    p.rel (x.scale a) (y.scale a) := p.scale_rel h a

omit [Ranked L] [CutOK L] in
private lemma recenter (x : Score L) (t) : (x.addConst (-t)).gt 0 = x.gt t := by
  simp only [Score.addConst, Score.gt_map, ← sub_eq_add_neg, sub_pos]
  rfl

theorem rel.gt (h : p.rel x y) (t) : p.cut (x.gt t) (y.gt t) :=
  ⟨_, _, h.shift (-t), recenter x t, recenter y t⟩

theorem rel.le (h : p.rel x y) (h' : p.rel x' y') : x ≤ x' ↔ y ≤ y' := by
  rw [Score.le_iff_gt, Score.le_iff_gt]
  exact forall_congr' fun t => (h.gt t).le (h'.gt t)

theorem rel.eq (h : p.rel x y) (h' : p.rel x' y') : x = x' ↔ y = y' := by
  rw [le_antisymm_iff, h.le h', h'.le h, ← le_antisymm_iff]

theorem rel.inRange (h : p.rel x y) (a b) : x.InRange a b ↔ y.InRange a b :=
  and_congr ((p.const _).le h) (h.le (p.const _))

theorem rel.bounded (h : p.rel x y) : x.Bounded ∧ y.Bounded :=
  ⟨p.bounded_left h, let ⟨a,b,hx⟩ := p.bounded_left h; ⟨a,b,(h.inRange a b).mp hx⟩⟩

end ScorePair
end OAI.NumberTheory.Langlands.ArithmeticIntersections
