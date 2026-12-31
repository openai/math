module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Entitlement

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Chandler.Icebox
import OAI.NumberTheory.Langlands.LatticeModifications.JacketClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.SeaportClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.GatewayClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Separable
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Ascent
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.InletClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Lantern
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Entitlement at Estate

Gateway day's rights, dock and passive launch.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete
variable [Zenith]

namespace HalfDay

theorem eventually_entitled : ∀ᶠ t in season, t.Each Estate.Entitled := by
  have := jacketKit
  filter_upwards [gatewayReady, promenade] with t rights prom p b e
  intro rx S _ hS d hd hp ha s z lamp
  obtain ⟨c, gate⟩ := rights p d hd
  obtain ⟨M, suites, y⟩ := Tyrol.seaport c (t.W.separable d hd)
  have gate := gate M suites (b.weight (t.W.scope d hd))
  have pastel :=
    (suites {(0,0)} ⟨0, by simp only [Supply.Face.slots, Finset.image_singleton]⟩).pastel
  have launch := t.W.arcLaunch t.W.inlet prom
  intro I J U V pkt r spark pad k
  exact ((e.estate t.W p).chandler d hd hp).winter_quota ha z hS launch c.amber lamp M
    pastel y gate

end HalfDay
end OAI.NumberTheory.Langlands.ArithmeticShtukas
