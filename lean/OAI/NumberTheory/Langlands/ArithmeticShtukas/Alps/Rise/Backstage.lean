module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.TyrolExcursion

/-!
# Backstage

At each endpoint the Actual geography around a D camp.
The repeated configuration on the burst years.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

open Travel Travel.Plot

namespace Alps.Rise

structure Backstage (x : Rise l y I) (m : Actual B p) (f : Face) (e : Bool)
    (d : Deck U) (u : x.Disk m) : Prop extends x.Snow f d where
  tight : (x.side m e).Tight d u

abbrev booth (x : Rise l y I) (hp : m.Polished) (s : g.Shop) (U : UFrame I)
    (f : Face) (u : x.Disk m) :=
  (x.years hp s).venue U .direct f u

abbrev lobby (x : Rise l y I) (f : Face) (U : UFrame I) (m : Actual B p) (e : Bool) :=
  (x.side m e).tightPlot (x.band U f) f

variable {x : Rise l y I} {e : Bool} {d d' : Deck U} {u u' : x.Disk m}

namespace Backstage

variable (ox : Tyrol.Oxygen t hp s l y f)

section
omit [Serre.Available] [Brew] [Blend] [QLinear B.N]

lemma seat (h : x.Backstage m f e d u) :
    (x.lobby f U m e).Station d u :=
  ⟨⟨h.valid,h.band,h.shape,h.nonempty⟩,h.tight⟩

lemma page (h : x.Backstage m f e d u) :
    x.PageOK m e d (x.leafPage u) :=
  h.leaf h.tight


lemma echoed (h : x.Backstage m f e d u) :
    (x.pre (Sigma.fst : x.Rows → I)).Backstage m f e (x.deck d) (x.leafPage u) where
  toArea := h.burst
  spans := (x.cabin.fstBurst U).tendsto.eventually h.spans
  tight := h.tight.pull (x.cabin.fstBurst U) h.sync

end

include ox

lemma age (h : x.Backstage m f e d u) :
    (x.years hp s).Age U (x.buttons hp s) (fun _ => S.clock.totalDim) d f u :=
  (ox.fire h.climate e).age h.over h.tight.ok h.face h.covers

lemma incl (h : x.Backstage m f e d u) (h' : x.Backstage m f e d' u')
    (le : d ⊆ d') (ag : Theme.Agree d u u') :
    (x.years hp s).Incl U (x.buttons hp s) (fun _ => S.clock.totalDim) f u u' 1 :=
  ⟨(h.age ox).grown,(h'.age ox).grown,
    h.tight.ok.augments h'.tight.ok h'.valid le_rfl rfl le ag one_pos
      (.of_factors ((ox.fire h.climate e).flux h.under h'.under le))⟩

end Backstage

omit [Serre.Available] [Brew] [Blend] [QLinear B.N] in
lemma Climate.backstage (h : x.Climate U f)
    (s : (x.lobby f U m e).Station d u) :
    x.Backstage m f e d u :=
  ⟨h.snow s.time s.valid s.nonempty s.shape,s.works⟩

lemma Climate.lobby (ox : Tyrol.Oxygen t hp s l y f) [Theme.GrowLaw]
    (h : x.Climate U f) (e : Bool) :
    (x.lobby f U m e).Valid :=
  Theme.Patch.TightFuel.valid fun _ a =>
    (ox.fire h e).can (h.snow a.time a.valid a.nonempty a.shape).over


omit [Serre.Available] [Brew] [Blend] [QLinear B.N] [VelocityKit] in
lemma Snow.agree_leaf (h : x.Snow f d) (ag : Theme.Agree d u u') :
    Theme.Agree (x.deck d) (x.leafPage u) (x.leafPage u') :=
  (Theme.agree_reindex (x.cabin.fstBurst U) h.sync).mp ag

section
omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit]

lemma deck_mono (x : Rise l y I) (h : d ⊆ d') :
    x.deck d ⊆ x.deck d' :=
  Deck.play_mono _ h

lemma deck_cofinal (x : Rise l y I) (h : Tyrol.Cofinal d d') :
    Tyrol.Cofinal (x.deck d) (x.deck d') := by
  obtain ⟨a,ha,l⟩ := h
  refine ⟨_,(Deck.mem_play _).mpr ⟨_,ha,rfl⟩,fun b hb => ?_⟩
  obtain ⟨_,hc,rfl⟩ := (Deck.mem_play _).mp hb
  exact Tempo.play_mono _ (l _ hc)

end
end Alps.Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas
