module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Chart.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Sounding
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Chart.Trawl
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Flotsam

/-! # The port net puts the flame out -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open Filter Topology Confluence Bench
open scoped Ac

variable {x : Plan s} {q : Budget} {j : x.Battery} {P B : x.Cargo}

variable {C : Ac.{0}} [Abel C] [Measured C] {H : AF K C} {ac : Active H}
  [Brew] {r : s.Repeat} {D : Stored S ac} {b : s.Floor H}

variable {h : x.Helm} {c : Plan.Burn q j P B} {lock : c.Locker} {w : j.Lights}

variable {z : Chart x} {a : x.Flag} {f : z.Fees}

open Lab PIT Supply

variable [BareLaw] [BookLaw] [Price.InitialAPI] [DayLaw] [SealLaw] [BUP.Law]

namespace Chart

theorem douse (L : z.Licensed h f a)
    (dock : Dock L.live f q.k) (vq : q.Valid)
    (F : Fuel q j r D b)
    (bound : ∀ᶠ i in x.y.f, q.k * P.rank i ≤ q.M)
    (flame : Flame L.live f lock b) : False := by
  obtain ⟨Z, t, narrow, chall⟩ := flame
  obtain ⟨test, net⟩ := trawl B vq L dock.1 lock.reserve t narrow
  obtain ⟨w, g, shield⟩ := protect L dock vq F lock bound test
  exact net P _ _ lock.port (lock.starboard g.loaded)
    (chall w g _ _) _ c.vanish shield

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
