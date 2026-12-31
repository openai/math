module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.VJaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Gold
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Drum

/-!
Activating fee control in a vertical jaw (era law).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest VHS
open Filter
open Jewel _root_.Topology

section

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    {c : Cumulus W S h hs} (d : Drum c)
    {I : Type} {U : UFrame I} (i : Node (W.G S (h.next hs)) U)

/-- Vertical jaw at the standard plan, with Y income. -/
abbrev highJaw (f : ℂ →L[ℝ] ℝ) (P : Pact W S (h.next hs)) (a : ℚ) (Ω : Worth.Mask g.setup) :=
  vjaw c d.b P i d.ι (VHS.plan.cfg (vc (W := W) c.d (fun _ : I => W₁))) d.z d.ζ a Ω (d.income f i)

structure Braked (f : ℂ →L[ℝ] ℝ) : Prop where
  fleeting
      (v : ((c.diary I).noon.noonSeeds i.data U d.t.fy).Obj)
      (width : v.1.val.width = d.ζ) :
    Tendsto (fun w => d.income f i w
      ((Cache.Stand.gen ((c.diary I).years w) U d.t.fy i.data).obj v))
      (comap Subtype.val (𝓝 0)) (𝓝 0)
  guard (P : Pact W S (h.next hs)) (a : ℚ) (Ω : Worth.Mask g.setup)
      (fl : P.Floats d.b c.d) (ri : P.Rings d.b c.d)
      (pos : 0 < a) (cash : (highJaw d i f P a Ω).Cash) : (highJaw d i f P a Ω).Guard

end

def BrakeHigh : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    {c : Cumulus W S h hs} (d : Drum c)
    {I : Type} {U : UFrame I} (i : Node (W.G S (h.next hs)) U)
    (f : ℂ →L[ℝ] ℝ),
    d.Offer → Stem d.b (W.G S (h.next hs)) i → Braked d i f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
