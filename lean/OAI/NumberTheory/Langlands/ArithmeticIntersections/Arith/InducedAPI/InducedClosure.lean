module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Induced
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Forward
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftAPI.LiftClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-! # Componentwise maps via charts -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem InducedAPI.proved : InducedAPI := by
  have := LiftAPI.proved
  constructor
  intro I U R S T T' L s _ _ m h l p
  let r : U.Reindex U := ⟨id,Filter.tendsto_id⟩
  obtain ⟨d⟩ := Forward.exists_data r (R := R) m l p.core
  obtain ⟨q⟩ := Chart.exists_signal p (d.chart (Filter.Eventually.of_forall h)) (p.core.routes _)
  exact ⟨q.m,⟨{
    strong := q.strong
    bridge a := q.bridge (Forward.Data.Mark.hit a)
    cut a _ _ e := q.cut (q.sends _) (d.cut_eq a e)
    mor a b f := q.mor (q.sends _) (q.sends _) _ _ (d.map_eq a b f)
    tensor a b := q.align _ _ _ (q.tensorSent (q.sends _) (q.sends _))
      (q.sends _) _ (d.tensor_t a b)
    unit := q.align _ _ _ q.unitSent (q.sends _) _ d.unit_t
  }⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
