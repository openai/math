module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Roller
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup.SipLie
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup.SloshUp

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open _root_.Filter ArithmeticIntersections Arith FundamentalCurve Tower

theorem servable_of_sloshes [KernelAPI] [OptimizationAPI] [FocusSlopeAPI]
    [HaveContact] [HaveRestoration] [RankQuotients.{0}] [EvalRank] [ChamberGrade] [HaveCanSpec]
    [HaveAtlas] [LevelSourceAPI] [TowerCompletionAPI]
    {B : Base} [B.Valid] [B.R.Ambient] [B.R.GroupingKit] {T : Tower B} [T.Valid]
    {E : GField} {M : Type} {U : T.Lock} {j : M → T.Z} {l : Filter M}
    {t : Request M (Cell E)} (hj : Tendsto (fun a => (j a).1.toAdd) l atTop)
    (q : LieQuotient T.K) (deep : U.H ≤ q.proj.ker)
    (get : ∀ (e : ℝ), 0 < e → e ≤ 1/10 →
      ∃ c : Cup q.G, c.Full e ∧ c.Sloshes (T.motion q) (TimeGroup.map q.proj ∘ j) t) :
    Servable (posts B) U.ambient l (fun a => (j a).scale) (U.shift ∘ j) t := by
  obtain ⟨A,_,_⟩ := HaveAtlas.valid T
  have h := Valid.level q
  apply servable_of_level (L := .lie q) deep A hj
  apply Cup.slosh_housing h.horizon h.continuous_h hj
  intro e he he'
  obtain ⟨c,hf,hc⟩ := get e he he'
  exact ⟨c,hf,hc,c.flows A q E⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
