module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.API
public import OAI.NumberTheory.Langlands.WireRealization
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Maximize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Conclude

/-!
# Proof of the battery theorem

Remaining inputs of Conclude via the realization API and Maximize.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery

private theorem read : Read := by
  intro C _ _ _ _
  refine ⟨WireSys.ofCategory C, inferInstance, WireSys.mass_ofCategory C, ?_⟩
  intro X Y f
  change (len C).sb (f.push ⊤) = (len C).sb f.range
  rw [f.push_top]

private theorem realize [HasWireRealizations.{0}] : Realize := by
  intro C _ S ind
  obtain ⟨D, a, t, m, tm, F, e, -, -⟩ := WireSys.exists_wire_realization S
  refine ⟨D, t, a, m, tm, F, fun X => ?_, fun {X Y} f => ?_⟩
  · rw [← S.rk_top, ← e.rk_app, e.app_top]
    exact ((len D).sb_top _).symm
  · rw [← e.rk_app, e.app_map, e.app_top]
    change (len D).sb (F.map f).range = (len D).sb ((F.map f).push ⊤)
    rw [Mor.push_top]

public theorem law_of [RankQuotients.{0}] [HasWireRealizations.{0}] : Law :=
  conclude read realize upgrade

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery
