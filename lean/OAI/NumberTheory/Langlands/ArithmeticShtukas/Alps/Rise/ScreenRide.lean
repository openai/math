module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Backstage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw

/-! # Actual movement on a lobby tile -/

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

abbrev Seat (x : Rise l y I) (m : Actual B p) (U : UFrame I) :=
  Point U (x.Disk m)

abbrev roll (x : Rise l y I) (hp : m.Polished) (s : g.Shop) (f : Face) (e : Bool)
    (u v : x.Seat m U) :
    (x.booth hp s U f u.data).C ⟶ (x.booth hp s U f v.data).C :=
  (Tyrol.depot B).walk (x.years hp s) (x.side m e) f f (u.stop f) (v.stop f)

abbrev zone (x : Rise l y I) (m : Actual B p) (f : Face) (e : Bool) (U : UFrame I) :=
  ((x.side m e).sector U f f).zone (x.band U f)

variable {x : Rise l y I} {e : Bool} {u v : x.Seat m U}

section
omit [Serre.Available] [Brew] [Blend] [QLinear B.N]

private lemma reserved :
    (x.zone m f e U).pal f := ⟨le_rfl,le_rfl⟩

private lemma openSeat {d r} (p : (x.lobby f U m e).Station d r) :
    ((x.zone m f e U).plot f).Station d r :=
  ⟨⟨p.valid,p.time,p.shape,p.nonempty⟩,p.works.ok⟩


lemma fits (hu : (x.lobby f U m e).Apt u) :
    (x.side m e).Fits (x.band U f) f f (u.stop f) :=
  Realm.apt_plot reserved (openSeat hu)

private lemma openTile {r} (p : (x.lobby f U m e).Tile u v r) :
    ((x.zone m f e U).plot f).Tile u v r :=
  ⟨⟨openSeat p.src,openSeat p.tgt,p.step,p.ne⟩,openSeat p.station,p.agree₁,p.agree₂⟩

end

namespace Climate

variable [Theme.GrowLaw] [BareLaw]
variable (ox : Tyrol.Oxygen t hp s l y f) (h : x.Climate U f)
include ox h

lemma tracks (e) :
    (Tyrol.depot B).Tracks (x.years hp s) (x.band U f) (x.side m e) f f :=
  (ox.fire h e).tracks (bareLaw _ _).toBasicLaw

lemma comp {w} (hu : (x.lobby f U m e).Apt u) (hv : (x.lobby f U m e).Apt v)
    (hw : (x.lobby f U m e).Apt w)
    (s' : u.tempo ≤ v.tempo) (t' : v.tempo ≤ w.tempo) :
    x.roll hp s f e u v ≫ x.roll hp s f e v w = x.roll hp s f e u w :=
  (h.tracks ox e).comp (fits hu) (fits hv) (fits hw) s' t'

lemma tile {r} (p : (x.lobby f U m e).Tile u v r) :
    x.roll hp s f e u v ≫
      (Tyrol.depot B).incl U (x.years hp s) f v.data r =
      (Tyrol.depot B).incl U (x.years hp s) f u.data r := by
  have c := h.tracks ox e
  have k := openTile p
  have eq := (c.eq (fits p.src) (fits p.tgt) p.step.1).trans
    (c.valid.plot_run reserved k.src k.tgt p.step.1).symm
  exact (congrArg (· ≫ _) eq).trans
    ((c.valid.plot reserved).tile k)

end Climate
end Alps.Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas
