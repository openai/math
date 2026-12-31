module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FerryTrip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sparse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Day

/-!
# Supply for a voyage, ahead of obtaining invoices

The rigging supplies production on both sides, whether or not any shelf
has yet been obtained. Thus the latter question can be answered knowing
production.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander
open Cart

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p}
variable {I : Type} {U : UFrame I} {x : Rise l y I}
  {f : Face} {r : x.Forms t} {d : Deck U}

variable {D ι : Type} [AddCommGroup D] {a : Arena x t s U f D ι}

namespace Arena.Trail

variable {k : a.Trail} {r : k.portage} {u : k.pier.yaw.Map k.platform.yaw}
variable {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}

structure Supply (k : a.Trail) (r : k.portage)
    (u : k.pier.yaw.Map k.platform.yaw) (L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι) : Prop where
  here : ∃ n, k.pier.full.Production L n
  basic : k.pier.hedge.Basic
  there : ∃ n, k.platform.full.Production L n
  launch : (k.cross r u).Seaworthy L → ∃ g, (k.cross r u).Travels L g

omit [VelocityKit] in
lemma Supply.depart [CanvasLaw] [CastLaw]
    (s : k.Supply r u L)
    (o : (k.cross r u).Open L) :
    (k.cross r u).Seaworthy L ∧ ∃ g, (k.cross r u).Travels L g :=
  have ⟨_,x⟩ := s.here
  have ⟨_,y⟩ := s.there
  have t : (k.cross r u).Seaworthy L := ⟨Cart.trim x,Cart.trim y,Lobby.dense x s.basic,o⟩
  ⟨t,s.launch t⟩

variable {σ : Type} [Fintype σ] {pat : Pattern σ D}
variable {d : Vault pat a.engine} {e : Vault pat k.engine}
variable {c : t.DayRights s l y Flt} {μ : Mist l y t}

lemma Rigging.supply [Module ℚ D] [JacketKit] [Forge.DialLaw] [SailLaw] [SundayKit]
    (j : k.Route) (run : Tale μ c a) (h : a.Porcelain) (rig : k.Rigging r u L d e) :
    k.Supply r u L := by
  obtain ⟨_,_,p,q⟩ := rig.paired.ready
  obtain ⟨_,x⟩ := p.polished
  obtain ⟨_,y⟩ := q.polished
  refine ⟨⟨_,x.toProduction⟩,?_,⟨_,y.toProduction⟩,fun m => launch j h m rig⟩
  exact ⟨x.basic.guard,(run.story.ground.ages c).year.scenery.regionSeed⟩

end Arena.Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
