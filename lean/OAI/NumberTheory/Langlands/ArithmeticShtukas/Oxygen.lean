module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Climate
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Proud

/-!
# Scope for D

On any rise with a fixed parameter range (including face f),
we ask that:

* D and Actual tight plots have fuel at any station with the
  right climate.
* The latter have bare stations with deposit licenses, namely
  the sunrise appropriate to the band.
* A D station can be recored (natural specialization).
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

namespace Alps.Rise

variable (x : Rise l y I)

abbrev chart (U : UFrame I) (t : Timbral m) (f : Face) :=
  (x.patch t).tightPlot (x.band U f) f

abbrev side (m : Actual B p) (e : Bool) : ((m.script S).theme I).Patch :=
  fun i => m.ask (x.T e i)

abbrev buttons (hp : m.Polished) (s : g.Shop) : (x.years hp s).Buttons :=
  (m.plate hp s l).buttons x.raw

abbrev Fire (hp : m.Polished) (s : g.Shop) (U : UFrame I)
    (f : Face) (e : Bool) :=
  (x.years hp s).Ground (x.band U f) (x.buttons hp s) (fun _ => S.clock.totalDim)
    (x.side m e) f f

abbrev Fuel (t : Timbral m) (U : UFrame I) (f : Face) :=
  (x.patch t).TightFuel (x.band U f) f

end Alps.Rise

namespace Tyrol

open Alps Alps.Rise

structure Oxygen (t : Timbral m) (hp : m.Polished) (s : g.Shop)
    (l : S.Scope p) (y : ℕ → S.QuakeShape) (f : Face) : Prop where
  fuel {I : Type} {U : UFrame I} {x : Rise l y I} :
    x.Climate U f → x.Fuel t U f

  fire {I : Type} {U : UFrame I} {x : Rise l y I} :
    x.Climate U f → ∀ e, x.Fire hp s U f e

/-- The additional condition on the paint operation for motion. -/
structure Painter (M : Model t hp s l y) (f : Face) : Prop where
  port {I : Type} {U : UFrame I} {x : Rise l y I} {d : Deck U} {r} :
    x.Port t f d r →
    ∀ {k : Cabin} (ρ : k.Reindex x.cabin),
      (x.recore k).Port t f d (M.paint x ρ r)
  incl {I : Type} {U : UFrame I} {x : Rise l y I} {d d' : Deck U} {r r'} :
    x.Incl t f d r d' r' →
    ∀ {k : Cabin} (ρ : k.Reindex x.cabin),
      (x.recore k).Incl t f d (M.paint x ρ r) d' (M.paint x ρ r')

end Tyrol

namespace Alps.Rise

variable {x : Rise l y I} {d : Deck U}

section
omit [QLinear B.N]

lemma Snow.layout (h : x.Snow f d) (t : Timbral m) :
    (x.chart U t f).Layout d :=
  ⟨h.valid,h.band,h.shape,h.nonempty⟩

lemma Port.snow {r} (h : x.Port t f d r) : x.Snow f d :=
  ⟨h.toArea,h.spans⟩

lemma Port.tight {r} (h : x.Port t f d r) : (x.patch t).Tight d r :=
  ⟨h.ok,h.tray,h.sound⟩

lemma Port.station {r} (h : x.Port t f d r) : (x.chart U t f).Station d r :=
  ⟨h.snow.layout t,h.tight⟩


lemma Snow.port {r} (h : x.Snow f d) (g : (x.patch t).Tight d r) :
    x.Port t f d r :=
  ⟨⟨h.toArea,g.ok,g.tray,g.sound⟩,h.spans⟩

lemma Climate.of_layout (h : x.Climate U f) (g : (x.chart U t f).Layout d) :
    x.Snow f d :=
  h.snow g.time g.valid g.nonempty g.shape

lemma Climate.port {r} (h : x.Climate U f) (g : (x.chart U t f).Station d r) :
    x.Port t f d r :=
  (h.of_layout g.toLayout).port g.works

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
lemma Snow.over (h : x.Snow f d) : (x.band U f).Over d f :=
  ⟨h.under,h.band⟩

abbrev Disk (_x : Rise l y I) (m : Actual B p) := ((m.script S).theme I).Records

abbrev leafPage (x : Rise l y I) (u : x.Disk m) : x.Pages m :=
  u.pull Sigma.fst

omit [Serre.Available] [Brew] [Blend] in
lemma Snow.leaf {u : x.Disk m} {e} (h : x.Snow f d)
    (hu : (x.side m e).Tight d u) :
    x.PageOK m e d (x.leafPage u) :=
  have := hu.pull (x.cabin.fstBurst U) h.sync
  ⟨this.ok,this.tray,this.sound⟩

end


abbrev button (x : Rise l y I) (t : Timbral m) (d : Deck U) : x.Forms t :=
  (x.patch t).button d.tray

abbrev circle (x : Rise l y I) (m : Actual B p) (d : Deck U) (e : Bool) : x.Disk m :=
  (x.side m e).button d.tray

abbrev leafButton (x : Rise l y I) (m : Actual B p) (d : Deck U) (e : Bool) :=
  x.leafPage (x.circle m d e)

variable (ox : Tyrol.Oxygen t hp s l y f)
include ox

lemma Snow.button (h : x.Snow f d) :
    x.Port t f d (x.button t d) :=
  h.port (Theme.Patch.tight_button h.valid (ox.fuel h.climate d (h.layout t)))

lemma Snow.circle (h : x.Snow f d) (e : Bool) :
    (x.side m e).Tight d (x.circle m d e) :=
  Theme.Patch.tight_button h.valid ((ox.fire h.climate e).can h.over)

lemma Snow.leafButton (h : x.Snow f d) (e : Bool) :
    x.PageOK m e d (x.leafButton m d e) :=
  h.leaf (h.circle ox e)

lemma Snow.page_exists (h : x.Snow f d) (e : Bool) :
    ∃ n, x.PageOK m e d n :=
  ⟨_,h.leafButton ox e⟩

end Alps.Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas
