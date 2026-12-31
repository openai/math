module

public import OAI.NumberTheory.Langlands.LevelBook
public import OAI.NumberTheory.Langlands.FundamentalCurve.Refrain

/-!
# Invariant categories
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve Refrain

/-- For trivial subgroup this is the original system, so we can use
the chapter on it with the whole action. -/
lemma WireSys.SubRightAct.sub_refrain_bot {R : Arith} [R.NeutralTensor]
    {G : Type} [Group G] (D : R.wires.SubRightAct (TimeGroup G)) :
    (fixed ⊥ D).sub = D.sub := by
  refine le_antisymm (sub_le ..) ?_
  rw [fiber_fixed]
  intro X p hp
  exact D.fiber.mem_fix.mpr ⟨hp, fun g (e : g = 1) => e.symm ▸ D.fiber.eval_one hp⟩

variable [ChapterAPI] [BaseFormCompleteAPI] {B : Base} [B.Valid]
  [LevelRegularFixAPI]

lemma Base.fixed_book
    {G : Type} [Group G] (D : B.R.wires.SubRightAct (TimeGroup G))
    (hd : D.sub.Regular) (hs : D.ScalesDegree) (J : Subgroup G) :
    (fixed J D).Book := by
  apply Base.book _ _ (scales J D hs)
  rw [fiber_fixed]
  exact LevelRegularFixAPI.regular_fix D hd hs _

variable [LevelCoverAPI]

lemma ArithmeticIntersections.PrimeMotion.IsLevel.fixed_book [LevelRegularAPI]
    {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G} (hm : m.IsLevel) (J : Subgroup G) :
    (fixed J m.D).Book :=
  Base.fixed_book _ hm.regular hm.cover.scales J

omit [LevelRegularFixAPI] in
lemma FundamentalCurve.Tower.Level.fixed_book [TowerCompletionAPI] [TowerRegularAPI]
    {T : Tower B} [T.Valid] (L : T.Level) (J : Subgroup L.K) :
    (fixed J L.D).Book :=
  Base.fixed_book _ L.regular L.scales J

end OAI.NumberTheory.Langlands
