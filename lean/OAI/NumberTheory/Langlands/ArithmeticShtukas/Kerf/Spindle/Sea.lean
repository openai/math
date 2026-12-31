module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ship
import OAI.NumberTheory.Langlands.LatticeModifications.WidenPin
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Keel

/-!
# Width fittings on deck
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}


namespace Spindle

open Bench Thread TriCat

variable [GeneralizedBooleanAlgebra M]
variable (d : Spindle K S M)

open scoped Water

theorem rig [WaterLaw] {l : d.Stock} (p : d.Press l) {h w : Win} (e : h ≤ w) :
    d.U.CI ∧ d.Rig h w := by
  obtain ⟨bt,s,_,_,_,z⟩ := p.ready
  have x : d.xYears.Ship d.U d.F d.m := ⟨bt, s, fun u => (z.valid u).gx⟩
  have y : d.yYears.Ship d.U d.G d.m := ⟨bt, s, fun u => (z.valid u).gy⟩
  refine ⟨x.ci, ?_⟩
  have j := x.flotilla w
  have k := y.flotilla w
  have wx := x.widening e
  have wy := y.widening e
  obtain ⟨_,pin⟩ := wx.pinned
  obtain ⟨_,pin'⟩ := wy.pinned
  exact ⟨e, j.oar, k.oar, j.rivet, k.rivet,
    x.pier e wx pin.pin d.peg, fun a => y.pier e wy pin'.pin (d.loaded a),
    j.breakwater, wy.shows p.axis⟩

end Spindle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
