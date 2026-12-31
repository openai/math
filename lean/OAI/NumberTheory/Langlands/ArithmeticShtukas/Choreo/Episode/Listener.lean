module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.Spots
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Chamber

/-!
# Ground listeners

Pose and terminal fee parameters, tied to canonical years and forecaster.
These are definitional choices plus low playing conditions; no earning or
movement claimed here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Supply Rush Emission Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Lander Author Oasis

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {B : Vox R p C}

namespace Episode

variable (e : Episode l a V)

structure Ground (D : Daylight S) (g : Tune l a) (j : J) : Prop where
  wide : 1 ≤ e.W j
  valid : tempo.Valid
  fit : (e.T j).Fits e.f
  sub : g.pair.face ⊆ e.f
  pair : g.pair.Good
  outlook : g.Outlook D (e.T j)

variable {e} {D : Daylight S} {g : Tune l a}

omit [GenericKit] in
lemma OnAir.ground (h : e.OnAir D g) : ∀ᶠ j in V.f, e.Ground D g j := by
  filter_upwards [h.pos, h.sky.fits, h.sky.next] with j w fit o
  exact ⟨w, h.valid, fit, h.sky.sub, h.sky.pair, o⟩

variable (e) in
abbrev echo (P : Plate l E s) (j : J) : Well l a Rush.frame s :=
  ⟨{(e.pad P.film j).card}, fun _ => e.T j, e.T j, (e.pad P.film j).data⟩

namespace Ground
variable {j} (u : e.Ground D g j)
include u

omit [GenericKit] in
lemma pos : 0 < e.W j := one_pos.trans_le u.wide

omit [GenericKit] in
lemma nonempty : e.f.Nonempty := ⟨_, u.sub g.left_mem⟩

variable {x : Tape P B} {H : Fleet R p}

abbrev persona (sx : x.Slot H) :
    Persona (sx.booth u.wide) (fun _ => a) where
  site := g.site (e.T j)
  stay := u.outlook.good.stays
  d := {(e.pad P.film j).card}
  m := (e.pad P.film j).data

variable {q : Fuel}

omit [GenericKit] in
lemma site (w : P.Warm q) :
    P.film.Site ⊤ P.dials (fun _ => q.d) e.f (e.T j) (e.W j) :=
  w.site u.nonempty u.valid u.fit u.wide

omit [GenericKit] in
lemma here (w : P.Warm q) :
    Here ⊤ e.f g.pair.face (P.film.patch fun _ => e.T j)
      {(e.pad P.film j).card} (e.pad P.film j).data where
  toOver := TempoBand.singleton (a := (e.pad P.film j).card) (u.site w).time u.nonempty
  covers _ mem := by
    rw [Finset.mem_singleton.mp mem]
    exact u.sub
  ok := ((u.site w).pad u.sub).2

omit [GenericKit] in
lemma licensed (w : P.Warm q) {v} (pos : 0 < v) :
    (e.echo P j).Licensed D P.film.ask (g.dial v) := by
  have o := u.here w
  have f := u.fit.const Rush.frame
  exact ⟨⟨u.outlook.approval pos _, o.covers, _, o.toUnder, f.season, fun _ _ => f.seasonIn _⟩, o.ok⟩

omit [GenericKit] in
lemma spots (w : P.Warm q) :
    P.film.Spots (e.T j) g.pair.face {(e.pad P.film j).card} (e.pad P.film j).data :=
  ⟨⟨_, u.fit, (u.here w).toUnder⟩, (u.here w).covers, (u.here w).ok⟩

lemma playing (w : P.Warm q) (sx : x.Slot H) :
    (u.persona sx).Playing where
  good := u.outlook.good
  w := u.wide
  high := (boothHours u.wide).high
  deep := (boothHours u.wide).deep
  ok := (u.here w).ok
  covers := (u.here w).covers
  under := ⟨_, (u.here w).toUnder, u.fit⟩

end Ground

section
open Costume

variable {q : Fuel} [StageKit] [Vacuum.VacuumKit] [CableKit]
omit [GenericKit]

lemma OnAir.ready (h : e.OnAir D g) (w : P.Warm q) (c : P.Cafe q)
    {d m} (o : e.Open P.film g d m) :
    Cuisine.Tide.Ready (stage V) (P.buttons e.width) (fun _ => q.d) g.pair m :=
  .of_cafe w c h.good.season h.stage_pos o.toUnder
    (h.good.inside (o.all _ (o.valid.first_mem o.nonempty)).1) o.ok h.sky.pair o.covers

lemma Ground.ready {j} (u : e.Ground D g j) (w : P.Warm q) (c : P.Cafe q) :
    Cuisine.Tide.Ready frame (P.buttons fun _ => e.W j) (fun _ => q.d) g.pair
      (e.pad P.film j).data := by
  have o := u.here w
  have f := u.fit.const Rush.frame
  exact .of_cafe w c f.season (Eventually.of_forall fun _ => u.wide) o.toUnder
    (f.seasonIn _) o.ok u.pair o.covers

end
end Episode
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
