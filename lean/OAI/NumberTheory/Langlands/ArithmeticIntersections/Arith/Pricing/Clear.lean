module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tariff
public import OAI.NumberTheory.Langlands.WireSys.TariffAttain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitAPI
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# The clear subsystem
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pricing

open MeasureTheory.Langlands
open scoped Ac
open WireSys

variable {R : Arith} [R.Coherent] [R.NeutralTensor] (h : R.Pricing)

noncomputable def clear : R.wires.Sub := (h.fees 0).clear

theorem mem_clear {X : R.N} {x : R.wires.pred X} :
    h.clear.mem x ↔ R.wireDeg x = 0 :=
  R.levy_zero_iff 0 _

instance [R.wires.Attained] : h.clear.sys.Attained :=
  (h.fees 0).attainClosed_clear.attained

variable [R.wires.Attained] [R.wires.Independent]

attribute [local instance 90] polishSpace_of_lc

theorem clear_allSplit [ClearSplitAPI] (r : R.DescentScope) :
    h.clear.sys.AllSplit := by
  intro G _ _ _ _ _ X p hp
  obtain ⟨u,hu,hc⟩ := ClearSplitAPI.splits r (hp.emb h.clear.incl)
    (fun d => h.mem_clear.mp (p.cell d).property)
  have hc' : h.clear.HasLabel u := fun d => h.mem_clear.mpr (hc d)
  exact (h.clear.canSplit_iff_of_splits hu (hp.emb h.clear.incl).pos).mpr hc'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pricing
