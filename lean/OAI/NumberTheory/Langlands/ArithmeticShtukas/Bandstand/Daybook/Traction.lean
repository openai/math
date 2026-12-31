module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook.Ringing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Pour
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Plate

/-! Kernel tapes run in every echo district. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook

open _root_.Filter ArithmeticIntersections Arith FundamentalCurve GlobalLanglandsGroup Spool

theorem traction [KernelAPI] [OptimizationAPI] [FocusSlopeAPI]
    [HaveContact] [HaveRestoration] [RankQuotients.{0}] [EvalRank] [ChamberGrade] [HaveCanSpec]
    [HaveAtlas] [LevelSourceAPI] [TowerCompletionAPI]
    {B : Base} [B.Valid] [B.R.Ambient] [B.R.GroupingKit]
    {T : Tower B} [T.Valid] [T.ProductLaws]
    [HasPicard T.K] [LevelPolicy T.K] [Picard T.K] [ScopeAPI T] [Absorption T.K] [Hushing T]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} [AuthenticPolicy g T.K] {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)
    (P : PlaceTower) :
    Traction T g S := by
  intro d
  obtain ⟨q,hq,h⟩ := bowls T.K d hs
  have hj : Tendsto (beat T g) (lateBeat T g) atTop := tendsto_comap
  refine servable_of_sloshes (U := T.levelLock S) (j := ZF.subtype T.K g.i) hj q hq ?_
  intro e he he'
  obtain ⟨c,b,f⟩ := h e he (by linarith)
  exact ⟨c,f,b.slosh P hs⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook
