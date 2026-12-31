module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Jaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.LookLaw.Look

/-!
A vertical station jaw, all widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest VHS
open Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    (c : Cumulus W S h hs) (b : Spark g) (P : Pact W S (h.next hs))
    {I : Type} {U : UFrame I} (i : Node (W.G S (h.next hs)) U)
    (ι : Bool) (cfg : Cache.Config ((c.diary I).years W₁))
    (z : (xy b ι).fy → ℂ)
    (ζ : PIT.Qty) (a : ℚ) (Ω : Worth.Mask g.setup)
    (yy : ∀ w, ((((c.diary I).years w).resize cfg.B).venue U .direct (xy b ι).fy i.data).C.Obj → ℝ)

abbrev vjaw : Jaw W.bg.N.op ((W.G S (h.next hs)).script.theme I)
    (fun _ => c.d.s.D) U (Worth.Mask g.setup) where
  x := c.diary I
  t := xy b ι
  m := i.data
  cfg := cfg
  recipe w := (P.v c.d U (fun _ => w)).recipe i.data ι a
  Ω := Ω
  σ := strait b ι P.t a
  center := z
  ζ := ζ
  yy := yy

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
