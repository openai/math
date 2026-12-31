module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Lens
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Coupon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Pooling
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Rig
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Keel

/-!
# Commissioning the scanner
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

theorem lights [AltitudeKit] [MintLaw] [LuminaLaw] [Forge.DialLaw]
    [GammaWidthLaw] [d.U.CI]
    (pool : Pooling)
    {l : d.Stock} (press : d.Press l)
    {h w : Win} (e : h ≤ w) : d.Lights l h w := by
  obtain ⟨bt,n,j,wide,fee,z⟩ := press.ready
  have a : (d.pairY h w).Both d.U bt n d.G d.m :=
    ⟨(z.valid h).gy, (z.valid w).gy⟩
  have r : (d.pairY h w).Regular d.U (rel h w) (d.yYears.slides e) :=
    d.yYears.regular d.U e
  obtain ⟨b,hb⟩ := z.threshold h
  obtain ⟨c,hc⟩ := z.threshold w
  obtain ⟨t,ht⟩ := add_white d.grownY.width.supports (max b c)
  refine lens r a t ?_
  intro Y Z k packet mix legal white high
  obtain ⟨white',high'⟩ := ht _ white.supports high
  obtain ⟨pay,v⟩ := hb _ white' fun i hi => (le_max_left ..).trans (high' i hi)
  have pay' := (hc _ white' fun i hi => (le_max_right ..).trans (high' i hi)).1
  obtain ⟨_,_,_,sw⟩ := pool (z.valid w) z.graft (l w).t (d.seed w)
    (l w).px packet d.grownY z.white white'
  exact coupon r a k (l w).rent (l h).rent mix (z.good w) (z.good h) (z.cross e) v sw
    ((l w).lease.earns packet pay')
    ((l h).lease.earns ⟨_,legal⟩ pay)

end Spindle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
