module

public import OAI.NumberTheory.Langlands.TailTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Install
public import OAI.NumberTheory.Langlands.Digit.Direct
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! # Physical heat tests -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct
open Arith EN Meters Digit
open scoped NNReal

variable {B : Base} [HaveSun] [Full B.R] {T : PlaceTower}
    {P : Portable B T} (h : P.Correct) (w : PosReal) {p : Nat.Primes}
    [Digit.API]

include h

theorem catalyst_suffix [Meters.Narrow] [EvalRank]
    (r : Reading) {u : ℝ≥0} (hu : 0 < u)
    {n} (s : r.F ≤ T.K n) (v : AbovePrime (T.K n) p)
    (D : ALab finiteKit) [PPower p D]
    (d : D →+ DepthRing p (r.b * u)) (z : r.lab → D)
    (hm : r.Match (branchEmb T s v) u d z) :
    (P.states w p).SuffixTest (fun e => B.sector p e (T.K n) = v.1)
      (fun t => 0 ⊗ₑ anchor _ D.lab t)
      (fun t => P.here w p r u ⊗ₑ anchor _ D.lab t)
      (push (back r.lab D z) (0 ⊗ₑ (P.model w p).read D (catalyst r.a r.b u d)))
      u (w * Real.log (Nat.card D.lab)) 0 := by
  have H := h.states w p
  have g := H.good
  have m := h.digits w p
  have i := h.installed w r
  refine .snd H (g.reg_push _ (g.reg_tens (g.reg_zero _) (m.regular ..)))
    (i.regular ..) (g.reg_zero _) ?_
  intro e he
  rw [g.eval_zero,lon_zero,g.eval_push _ _ (g.reg_tens (g.reg_zero _) (m.regular ..)),
    g.eval_tens _ (g.reg_zero _) (m.regular ..), g.eval_zero, m.eval]
  exact ⟨(m.modelAt e).hasRate _,rfl, i.catalyst p e u s v hu he D d z hm⟩

theorem digit_suffix [EvalRank]
    (D E : ALab finiteKit) [PPower p D] [PPower p E]
    {U : DShell p (D × E)} (hU : IsShell U) {a b : ℝ}
    (hb : BetweenOn a b U (-logP p) 0) :
    (P.states w p).SuffixTest (fun _ => True)
      (fun t => 0 ⊗ₑ anchor _ E.lab t)
      (fun t => (P.model w p).read D (left U) ⊗ₑ warm ((P.model w p).read E (right U)) t)
      ((P.model w p).read (D.prod E) U)
      (b-a) (w * Real.log (Nat.card E.lab)) (w * (physical p E).cost (right U)) := by
  have m := h.digits w p
  let : PPower p (D.prod E) := (inferInstance : PPower p (D × E))
  refine .snd (h.states ..) (m.regular ..) (m.regular ..) (m.regular ..) ?_
  intro e _
  erw [m.eval,m.eval,m.eval]
  have g := m.modelAt e
  refine ⟨g.hasRate _,(g.laws E).lon hU.right,?_⟩
  intro t ht
  -- as in Meters.PhysicalModel.Valid.heat_snd_of_le
  have c := dSq_heated_of_le hU (heated_le hb ht)
  erw [← (g.laws E).delta _ hU.right, ← g.direct D E hU.left (hU.right.delta t)]
  exact ((g.laws (D.prod E)).dSq hU (hU.heated t)).trans <|
    (congrArg (w.val * ·) c).trans (by rw [(g.laws E).rate, mul_left_comm])

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct
