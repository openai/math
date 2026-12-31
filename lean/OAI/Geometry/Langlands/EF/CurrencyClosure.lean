module

public import OAI.Geometry.Langlands.EF.CurrencyAPI
public import OAI.Geometry.Langlands.EF.TemplateAPI
import OAI.Geometry.Langlands.EF.Currency.Window.Paths
import OAI.Geometry.Langlands.EF.Compactor.DSLClosure

public section

namespace OAI.Geometry.Langlands.EF

open Currency

theorem currencyExists (k : ℕ) (hk : 1 ≤ k) (W : World)
    (hr : W.RankLE k) (ht : TemplatePrinciple (@W.Has)) : CurrencyExists k := by
  intro Z _
  obtain ⟨p,target,test⟩ := Plan.choose_plan Z W hr hk
  obtain ⟨c,avail⟩ := catalog W ht test
  obtain ⟨t⟩ := tune c
  exact ⟨_, Window.stages t target avail⟩

end OAI.Geometry.Langlands.EF
