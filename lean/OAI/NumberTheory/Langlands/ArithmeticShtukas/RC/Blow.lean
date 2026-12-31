module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Round
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Comparison
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NarrowAPI
public import OAI.NumberTheory.Langlands.Law.Main
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Beam
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SquareZero
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HN
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

open ArithmeticIntersections Arith Law

theorem blow [Map.SpecAPI] [NarrowAPI] [JoinAPI] [AttainAPI] [ModelAPI]
    (R : Arith) [R.HRich] (c : R.Comparison)
    (hs : HasSeed R.N) (ha : BatteryRich R.N)
    (comp : R.nGenT.Compresses (len R.N))
    (thaw : ∀ s : (Map.id R).Spec,
      ∀ (r : R.Radix) (T : (Map.id R).Disj), r.Tiled ((Map.id R).disjIncl T) →
        len _ T = 1 → Ink.Reflects s.ratAct.toBiAF T) : Round R where
  lengths := inferInstance
  complete := inferInstance
  vista := ⟨(beam_of_place (Rich.radix (R := R)).some.v).scanner c.tilt, AttainAPI.attains hs ha⟩
  join := JoinAPI.join hs
  spec := ⟨(Map.id R).specialization, reflects_here _ (thaw _)⟩
  fresh _ _ := fresh_of_square
  cofinal := Slot.cofinal ⟨Basy.gen,Corner.neutral_scales _,comp⟩
  external := c.external

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
