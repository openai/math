module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Chart.Spume
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Reaching
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Haul
import OAI.NumberTheory.Langlands.BookUtil

/-! # The accelerated sample -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open DG PIT Bench Filter Supply Lab

namespace Chart

variable {x : Plan s} (z : Chart x)

abbrev dues : BUP.Prices z.songbook.C := fun i => (z.row i).price

variable {z} [BareLaw] [BookLaw] [Price.InitialAPI]

theorem song (h : z.Choir) :
    ∃ m : z.book.MatchesNow z.dues,
      z.sample.Shows z.fast.price (z.book.nowPrice z.dues m.priced) 1 := by
  have := h.ci
  have law := bareLaw K z.p.c
  have stock : z.songbook.Stock (z.p.F.light z.p.schedule) :=
    Catalog.family_stock (h.rows.mono fun _ hi => law.base.bench hi)
  have hp := stock.inPrint
  have e := (law.scanRules.passport h).shows (law.base.bench h.full)
    hp.bench z.p.zone (.self z.p.zone)
  refine ⟨hp.family_matches z.p.zone, ?_⟩
  exact (hp.family_price z.p.zone).symm ▸ e

variable {a : x.Flag} {h : x.Helm} {f : z.Fees}
  {r : Thread.Coast x.late.waters} (hr : Reserve x.late x.tide.late r)

abbrev shore (l : z.Live a) :=
  l.late.littoral z.p.c hr.inlet

variable [DayLaw] [SealLaw]

theorem anchorage (L : z.Licensed h f a) :
    ∃ W : (PlanSea x).Rep z.book.pre.Obj,
      (∀ i, Nonempty (Gleam L.live W i)) ∧
      Floats z.late.price f.late (shore hr L.live)
        z.dues f.row (W.pre hr.inlet.incl) := by
  obtain ⟨m, shows⟩ := song L.choir
  obtain ⟨v, valid, lim, fee⟩ := L.priced.sample
  obtain ⟨W, ⟨flat⟩, row⟩ := spume L.live L.choir
  refine ⟨W, row, m, v, valid, lim, ?_⟩
  have leg := L.beat.reach hr (bareLaw K z.p.c).toBasicLaw L.live.late L.live.fast
  exact leg.trans ⟨_, Pass.shows shows fee, ⟨Graph.Rep.isoPre flat hr.inlet.incl⟩⟩

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
