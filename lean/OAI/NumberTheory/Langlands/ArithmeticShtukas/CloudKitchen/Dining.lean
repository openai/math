module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.CloudKitchen.Delivery
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Execute
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Strong
public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Galley
public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Yoke

import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Tall
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Variegated.GAppoint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current.BriefCurrent

/-! Receipt for G, using the same tour as `Seal.gRationed`. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.CloudKitchen

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply
open Costume Patchwork LatticeModifications.CloudKitchen Filter

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {g : Config F} [g.ValidBig]

variable {W : Hanger g} [W.Equipped] [W.T.ProductLaws]
  [HasDonors g W.T.K] [Dust.ChartKit] [SewLaw]

theorem dine (σ : W.Seal) (G : W.Ground) (gal : Galley W.toPalace) : Dine W := by
  intro L hL S s I U x p m ss hx val shp dim ok
  obtain ⟨J, V, b, e, k, y, exp, -, M, Z, c, w, z, far, -, land⟩ := hx.appoint W.T.K S
  have hd := fun m => exp.eligible.ok.prime (ss m)
  obtain ⟨cur,fit⟩ := land (W.scope e.d hd)
  have un := under_all val shp
  have hp := G.access.probe hd ss (exp.board c) un
  have eq : g.lagSites (W.Q e.d hd).scope (k ∘ c.base) (y.reindex c.base) =
      g.lagSites (W.scope e.d hd) k y ∘ c.base := rfl
  rw [eq] at hp
  have move := σ.probe _ hd (σ.drive ss exp) far
  obtain ⟨_,fest⟩ := gal _ (W.strong e.d hd) e.d.eval (W.scope e.d hd)
  suffices menu : Menu (chefs W S s I) (tickets W S s I) p.d ((W.G S s).gPatch x)
      p.all (tips W x p) from menu.banquet val ok hL
  rw [dim]
  exact fest.menu (fun _ => tall W.foundryReady ((W.gsilk S s).keyed _))
    un (W.gFuel U S s x) (((G.gCharter ss s).settled U).can hx un)
    move.entertains hp (far.lim.eventually (eventually_ge_atTop 1))
    (fun _ => id) fit.season cur.briefing (fit.seasonAfter ..)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.CloudKitchen
