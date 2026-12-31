module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Festival
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Ferry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman
public import OAI.NumberTheory.Langlands.DisplayAPI

/-!
# Day entry ports on an EP pair

Once a day angle is shown in full, halfway control along both EP edges
can be read off from the day rights and the closure laws. API for the final
step of issuing both tickets.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open _root_.CategoryTheory DG Emission Lab Probe
open PIT Supply Place Display Alps Coat
open Atlas
set_option backward.isDefEq.lazyProjDelta false

class OpenAir : Prop where
  halfway
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}] [JacketKit] [Horizon] [PlazaKit]
    {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
    {Fl : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Fleet B.rates x.p} {day : x.t.DayRights x.s x.l x.y Fl} {μ : Mist x.l x.y x.t}
    (sep : ∀ z, Display.Separable z x.t.pod) (snow : Snowman day μ)
    (z : Atlas.Cache k n T) {f : Face} (p : Program x.S f)
    {c : Cabin} (s : Show n f c) :
    z.Halfway p (c := c) (fun e w => (z.raw c).ferry day V f e w (x.finalPages c e))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
