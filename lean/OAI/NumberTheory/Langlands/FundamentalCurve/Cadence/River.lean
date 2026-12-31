module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Sweep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lift
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Tempo
import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Wave.WavePass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Forward
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.EquivBasic

/-! # Sweeping via a shift of scales -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

variable [Serre.Available.{0}] [LiftAPI]
variable {I : Type} {U : UFrame I} {R S : I → Arith} {T T' : Arith}
variable (u : Wide U R T) (v : Wide U S T')

-- Both limits are wide,
-- so no density/trimming requirement.
private theorem current (a : ∀ i, Map (R i) (S i)) (h : ∀ i, (a i).Strong) :
    ∃ m : Map T T', m.Strong ∧
      Nonempty (ByTerms u.pass v.pass (fun i => (a i).toTMap) m.toTMap) := by
  let r : U.Reindex U := ⟨id, Filter.tendsto_id⟩
  obtain ⟨d⟩ := Forward.exists_data r (R := R) a u v
  obtain ⟨q⟩ := Chart.exists_signal v.pass
    (d.chart (Filter.Eventually.of_forall h)) (Routes.id _ _)
  exact ⟨q.m, q.strong, ⟨{
    ride b := q.bridge (Forward.Data.Mark.hit b)
    cut b _ _ e := q.cut (q.sends _) (d.cut_eq b e)
    mor b c f := q.mor (q.sends _) (q.sends _) _ _ (d.map_eq b c f)
    tensor b c := q.align _ _ _ (q.tensorSent (q.sends _) (q.sends _))
      (q.sends _) _ (d.tensor_t b c)
    unit := q.align _ _ _ q.unitSent (q.sends _) _ d.unit_t
  }⟩⟩

private theorem tidal {a : ∀ i, TMap (R i) (S i)}
    (w : Wave U) (h : ∀ i, Zoom (a i) (w.c i)) :
    ∃ m, Sweep u.pass v.pass a w.r m := by
  have := u.coherent_src
  have := u.coherent
  have := v.coherent
  obtain ⟨m, hm, ⟨k⟩⟩ := current (w.wide u) v
    (fun i => tune (w.c i) (a i) (h i).rank (h i).deg) (fun i => (h i).tuned)
  exact ⟨untune m, zoom m hm, ⟨{
    ride b := k.ride (w.climb b)
    cut b _ _ e := k.cut (w.climb b) e
    mor b d f := k.mor (w.climb b) (w.climb d) f
    tensor b d := k.tensor (w.climb b) (w.climb d)
    unit := k.unit
  }⟩⟩

theorem SweepLaw.complete : SweepLaw where
  of_strong := zoom_of_strong
  of_equivalence m c hc hr hd n l r :=
    zoom_of_equiv (r := ⟨c, hc⟩) m hr hd (AF.IsEquiv.of_inverse (G := n.c)
      l.some.c.toAI.symm r.some.c.toAI)
  sweep u v _ _ _ h t hr := tidal u v
    ⟨fun i => ⟨_, (h i).pos⟩, ⟨_, hr⟩, t⟩ h

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
