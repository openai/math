module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.GatewayReady.GatewayKit
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Low.SpiresClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BookProofClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.FuseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Packed
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.RefrainClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.IssueClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SundayClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Service
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Closure.CrossingClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Closure.EchoClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Slope.Fiesta
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Closure.OfficeClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Aureole
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Depot
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Separable
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Warranty

/-! # Gateway closure -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications

attribute [local instance]
  BUP.law_closed
  Emission.bareDepotLaw
  Teller.refrainLaw
  Tyrol.Closure.officeLaw
  Lab.bookLaw
  DayLaw.proved
  sealLaw
  Teller.Close.deposit
  Price.InitialAPI.proved
  Author.Closure.linkKit
  haveCastLaw
  haveCanvasLaw
  Tyrol.Closure.crossingLaw
  Tyrol.Closure.echoLaw
  sundayKit
  Low.churchAPI

open Tyrol LatticeModifications
open scoped AG.Concrete LatticeModifications.Concrete
open _root_.Filter

set_option backward.isDefEq.lazyProjDelta false

theorem gatewayReady [Zenith] : ∀ᶠ t in season, GatewayReady t := by
  have := Mitten.thawKit
  have := Supply.standardLaw
  filter_upwards [tendsto_day.eventually Day.ecology,
    tendsto_day.eventually Day.perennial, serves, hired, amber]
    with t eco per serves hires gold p d hd
  have mood := t.W.dayWarranty eco d hd
  have pos := t.day.hd
  have str := t.W.strong d hd
  have packed := Atrium.Ecology.gains (W := t.day.W) eco pos per d.p str d.eval (t.W.scope d hd)
  have c : (t.W.t d hd).DayRights t.W.shop (t.W.scope d hd)
      (fun _ => t.g.slot (t.W.scope d hd)) (t.W.fleet d.p) :=
    ⟨mood, packed.house, packed.cafe, packed.auth.general, pos, (gold d hd _).toAmber⟩
  refine ⟨c, ?_⟩
  have gate : Tyrol.Slope.Permit mood c.amber.valid t.c (p.sash d hd) (p.slot d hd) := by
    refine ⟨hires p d hd, serves p d hd, Mitten.ThawKit.market (ω := t.day.W.frost t.c) ?_, Closure.fuse, ?_⟩
    · exact ⟨gold d hd _, t.W.bright d hd, t.W.separable d hd, per _,
        eco.winter _ str _, pos⟩
    have high : t.g.setup.n ≤ t.g.setup.spanCost := by
      unfold FieldSetup.spanCost
      omega
    have small : t.g.setup.n < d.p.val :=
      (high.trans (Nat.le_self_pow (by decide : 64 ≠ 0) _)).trans_lt str
    intro bad
    exact (not_le.mpr small) (Nat.le_of_dvd (by exact Nat.zero_lt_of_lt t.g.hn) bad)
  intro M h v
  exact gate.gateway (d := c) Supply.StandardLaw.main_valid h (t.g.grant _ v)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
