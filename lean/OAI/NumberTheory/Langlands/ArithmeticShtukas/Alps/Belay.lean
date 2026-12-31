module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Cornice
public import OAI.NumberTheory.Langlands.LatticeModifications.Growing

/-! # Deck inclusion gives semantic clones in the D yard -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open LatticeModifications Place Supply PIT Cart
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}

open Dust

variable {Flt : Fleet B.rates p}
variable (c : t.DayRights s l y Flt)

namespace Rise.RawD

variable {d d' : Deck U} {r' : x.Forms t}
variable (rd : x.RawD s r) (rd' : x.RawD s r')

include c in
lemma kin_deck [JacketKit] [ChartKit]
    (h : x.Status t f d r) (h' : x.Status t f d' r')
    (sub : d ⊆ d') (agr : Theme.Agree d r r') :
    ∀ᶠ i in U.f, (rd.jD i).coat.Kin (rd'.jD i).coat (r.tray i).kit.tokens := by
  filter_upwards [h.ok.enlarges h'.ok sub agr] with i a
  exact ((t.charter _ c.mood.charter).key _).shiny.toReady.kin
    c.mood.charter.ready.on (h.sound i) (h'.sound i) a rfl rfl _ _

omit [VelocityKit] in
lemma kin_guard (v : t.Valid) (H) {i T}
    (k : (rd.jD i).coat.Kin (rd'.jD i).coat T) :
    (rd.guard v H).Inherits (M := x.engine s r) (R := (x.engine s r').R)
      (rd'.guard v H) i T := by
  intro g a _ _ f w
  exact (k.same a).legal (d := (rd.paper v H).ink i)
    (d' := (rd'.paper v H).ink i)
    (f.twin_clone (k.gear.obj a)) rfl w

end Rise.RawD

lemma belay [JacketKit] [ChartKit] : Belay c where
  incl rd rd' H h h' sub agr := by
    have k := rd.kin_deck c rd' h h' sub agr
    exact ⟨⟨rfl,h.rawRoster.kit_le h'.rawRoster sub,fun _ => id,
      .of_forall (fun _ _ => id), .of_forall (fun _ => le_rfl),
      k.mono fun _ hi => hi.gear,
      k.mono fun _ hi => rd.kin_guard rd' _ _ hi⟩,
      rfl,.of_forall (fun _ => le_rfl),
      k.mono fun _ hi => rd'.kin_guard rd _ _ hi.symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
