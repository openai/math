module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.September

/-!
# Broadcast activation kit

A polished playbill already has the controls needed to use a valid
count as an Airplay. Lawn and Plot are playbills with a common testing
cone.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac
open _root_.CategoryTheory DG Emission Lab Probe
open PIT Supply Place Display Alps Coat


structure Plaza {I : Type} {M : Machine I} (f : Face) (P : Playbill M Idle f) : Prop where
  ready : (P.scene f.cone).Ready
  bench : Tested (P.scene f.cone)
  seated : Seated (P.scene f.cone)
  tiny : (P.scene f.cone).Tiny .direct
  plays {d : f → ℕ} (r : Abacus M Idle (Line ℚ d)) :
    r.Valid P (f.window f) 1 (.id _) →
    ∀ {G : Graph} (i : G.Map P.seeds),
    Airplay (S := P.scene f.cone) (f.window f) i _ ((r.roll P).pre i)

/-- A polished playbill on a face with that testing cone suffices for
issuing an Airplay. -/
class PlazaKit : Prop where
  plaza {I : Type} {M : Machine I} {f : Face} {P : Playbill M Idle f} {b} :
    P.Polished f.cone b → P.test.cone = f.cone → Plaza f P
  covers (f : Face) : (f.window f).Covers f.cone

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin}

namespace Cache

variable [PlazaKit] {z : Cache k n T} {f : Face}

lemma season (b : Tablet) (w : x.ways c) {i}
    (h : (z.lawn b.d.f w).Polished b.d.f.cone i)
    (valid : (folioD n b c).count.Valid (z.lawn b.d.f w) (window b) 1 (.id _))
    (safe : (z.left b.d.f w (folioD n b c)).Safe) :
    z.ClearDay b w ∧ (z.carriage b.d.f w).Small := by
  have p := PlazaKit.plaza h rfl
  exact ⟨⟨p.plays _ valid (.id _),p.seated,safe⟩,⟨⟨p.ready,p.bench⟩,p.tiny⟩⟩

end Cache

/-- Old year certificates erased from the choice of passenger. -/
structure Frost (x : Atlas F B U V) (b : Tablet) : Prop where
  polished : (x.plot b.d.f).Polished b.d.f.cone (b.d.f.light b.d.s)
  prepared : Wick.Prepared x.old b.d.f
  clear : x.clear
  gentle : Cache.Gentle b.d.f (x.folioO b)

namespace Frost

variable [PlazaKit] {b : Tablet} (h : Frost x b)
include h

lemma garden : Garden (x.east b.d.f) :=
  let v := PlazaKit.plaza h.polished rfl
  ⟨v.ready,v.bench⟩

lemma source : Source (S := x.east b.d.f) (x.gate b.d.f) :=
  ⟨h.garden.ready,h.prepared.dense⟩

lemma dawn {z : Cache k n T} (w : Bound z b) : Cache.Dawn (x := x) b where
  source := h.source
  clear := h.clear
  gentle := h.gentle
  cover := PlazaKit.covers b.d.f
  plays := (PlazaKit.plaza h.polished rfl).plays _ w.valid _

end Frost

end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
