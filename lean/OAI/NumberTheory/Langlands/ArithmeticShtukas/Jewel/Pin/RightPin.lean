module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Pin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Diadem.Coach
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Onyx
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Moorage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Pact.Float
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Capsule

/-! # Licensing both costumes from Era authority -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac
open _root_.CategoryTheory Filter ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest VHS

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {S : Finset Nat.Primes}
  {h : Stage g.d.N} {hs : h.size < g.d.N}
  {c : Cumulus W S h hs}
  {I J : Type} {U : UFrame I} {V : UFrame J}


namespace Pin

variable {p : Pin c}

/-- The inputs for the path of a candle. Nonnegative mass parameter suffices. -/
structure Right (p : Pin c) : Prop where
  ok : c.Capsule
  moorage : Moorage p.stone.b c.d
  floats : p.pact.Floats p.stone.b c.d
  cut : p.stone.Cut
  y : p.stone.faces.fy.supports p.stone.ζ
  small : p.stone.r < 1 / 8
  mass : 0 ≤ p.stone.rX

abbrev payer (p : Pin c) : W.bg.N.op := W.foundry.costumer.aux p.stone.rX

namespace Right
variable (s : p.Right)
include s

private theorem dressed (U : UFrame I) {x : Craft W S (h.next hs)} (hx : c.d.Crew x)
    (z : Routing x W.routes) (w : I → x.View)
    (native : p.stone.Same (p.costume U x z w)) :
    p.stone.Wear (p.costume U x z w) :=
  ⟨s.cut, native, s.moorage.lit U hx w, s.floats.current U hx w⟩

private theorem fits (U : UFrame I) {x : Craft W S (h.next hs)} (hx : c.d.Crew x)
    (w : I → x.View) :
    Shell.Fits (x.years W.shop w) p.stone.game U p.payer :=
  tendsto_const_nhds.congr fun _ =>
    ((s.ok.register.key x hx).shiny.rank p.payer |>.trans (s.ok.register.on.aux s.mass)).symm

theorem atNorth (U : UFrame I) : p.stone.Wear (p.north U) :=
  s.dressed U .north _ _ rfl

theorem atVert (U : UFrame I) (w : I → SpanWidth) : p.stone.Wear (p.vert U w) :=
  s.dressed U .vert _ _ rfl

theorem fitsNorth (U : UFrame I) :
    Shell.Fits (p.north U).x.years p.stone.game U p.payer :=
  s.fits U .north _

theorem fitsVert (U : UFrame I) (w : I → SpanWidth) :
    Shell.Fits (p.vert U w).x.years p.stone.game U p.payer :=
  s.fits U .vert w

theorem launch [TicketKit] [RankQuotients.{0}] (r : Regatta) (hr : r.Brisk) :
    p.stone.Launch (p.north r.y)
      (p.vert (c.d.plan (B := W.bg) W.shop r).tide.slow (fun i => r.width i.2))
      (c.d.helm (B := W.bg) W.shop r).thin := by
  have ok := (Harbor.armed (B := W.bg) s.moorage.ready hr).thin
  have fair := s.ok.register.fair .north .vert ok
  refine ⟨s.floats.rolls .north .vert _ ok, ?_, ok.adjusts fair _ _, ?_⟩
  · intro _ _ here _ v
    exact s.moorage.air .north .vert _ ok here v
  · -- As in Tempest Align, Fair.closed.
    intro _
    exact (show ∀ᶠ i in r.y.f, (c.d.topThin (B := W.bg) r).cruise.Fine W.shop i from fair).mono
      fun _ t e => (t.printed.ticket _ _ e).closed

end Right
end Pin
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
