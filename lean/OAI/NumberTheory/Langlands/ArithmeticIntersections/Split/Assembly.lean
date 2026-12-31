module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Split.Reduction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.API
public import OAI.NumberTheory.Langlands.WireRealization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange.Retract
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.OfCategoryBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Split: assembly
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Split

open scoped Ac

theorem bridge [HasWireRealizations.{0}] : Bridge where
  independent _ := inferInstance
  realize S _ := by
    obtain ⟨D, _, _, _, _, F, e, d, h⟩ := S.exists_wire_realization
    exact ⟨D, _, _, _, _, F, e.asOver, d, fun _ p => h p⟩
  send {C D} _ _ _ _ _ _ _ _ F h l := by
    let e : (WireSys.ofCategory C).Emb F.wireSys :=
      { toHom := h.hom
        rk_app {X} p :=
          ((len D).rk_monic (h.map_monic (Sb.incl_monic (X := X) p))).trans (l _)
        app_cyl Y {X} p := by
          have ht := F.sub_tensor h.rightExact p (⊤ : Sb Y)
          rwa [Sb.tensor_top, F.sub_top, Sb.tensor_top] at ht }
    exact ⟨e.asOver, fun _ => rfl⟩

public theorem assembly [RankQuotients.{0}] [HasWireRealizations.{0}] [Battery.Law] :
    Law ∧ Statement := by
  have := Exchange.retract_law
  have := bridge
  have h : Retract := @Exchange.Law.retract ‹_›
  have := law_of_oneStep fun _ _ _ => oneStep h
  exact ⟨this, split_of_law⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Split
