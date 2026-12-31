module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbormaster
public import OAI.NumberTheory.Langlands.LatticeModifications.Install
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Stratus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.TuneWeather
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Flair

/-!
# Port geometry from beacon reads
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    {g : Config F}

variable [VelocityKit.{0}] [Reamp.{0}]

namespace Cumulus

variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    (c : Cumulus W S h hs)

variable (e : Donor W.T.K) (he : e.p ∉ g.S₀) (ha : e.p ∉ S)

variable {I J K' : Type} {E : UFrame I} {R : UFrame J} {T : UFrame K'}

omit [VelocityKit] in
theorem tuned (B : Vice.Book (h.next hs) c.Ang e.p J) :
    c.d.Tuned (W.haven e he) (c.dispatch e he ha B).speaker (c.dispatch e he ha B).head.op := by
  let := c.can
  intro X a j t
  exact congrArg ((W.haven e he).ship.read t).app
    (RX.output_blank (W.act e he).toPodium t (W.bright e he).full (W.knob e he) c.radio
      (W.pickupV e he S ha (py h hs) (B.k j) (B.z j))
      (((W.gsys S (h.next hs)).toOp X.unop).symm a))

variable {c e he ha}

omit [VelocityKit] in
theorem ratio {B : Vice.Book (h.next hs) c.Ang e.p J} {b : E.Branch R}
    {u : I → Multiplier} {w : J → Multiplier}
    (ht : B.Time (px h hs) c.U b u w) (i) :
    Harbor.Ratio (b.over i) (u i) (realView w) (c.dispatch e he ha B).q := by
  unfold Harbor.Ratio
  filter_upwards [b.back i] with j hj
  change (Cloud.normalize (w j)).val = (B.t j).val * (u i).val
  rw [Cloud.normalize_pos (w j).property,← hj]
  exact ht.width j

variable (c e he ha)

/-- Active condition supplied by FFV. -/
def Beacon : Prop :=
  ∀ {J : Type} {R : UFrame J} {B : Vice.Book (h.next hs) c.Ang e.p J}
    (h : VTraj.AfterAngle R (px h hs) B.k (c.dispatch e he ha B).q B.z c.U B.ζ),
  ∃ (b : Bulb c.σ c.d.G (c.dispatch e he ha B).speaker (c.dispatch e he ha B).q
      (W.knob e he).ρ.region), ∃ emb, b.On h.tendsto c.d.sky emb

/-- Passive-crossing condition supplied by lag law. -/
def Audible : Prop :=
  ∀ {J : Type} {R : UFrame J} {B : Vice.Book (h.next hs) c.Ang e.p J},
    Nub.Sound R (py h hs) B.k B.z →
    ((c.dispatch e he ha B).cross R).Valid R

variable {c e he ha}

omit [VelocityKit]

theorem Audible.voice (voice : c.Audible e he ha)
    {B : Vice.Book (h.next hs) c.Ang e.p J} (hs : Nub.Sound R (py h hs) B.k B.z) :
    (c.dispatch e he ha B).Voice R :=
  letI := c.can
  ⟨voice hs, (W.mic e he S ha).r.tide_rel R _ B.k B.z⟩

theorem consul [W.Installed] (hr : c.d.Register W.shop)
    (key : (W.haven e he).ship.tailor.Key W.shop)
    (voice : c.Audible e he ha)
    (lit : c.Beacon e he ha) :
    c.Consul e he ha where
  register := hr
  key := key
  shore := ⟨(W.fit _ _).seed,(W.fit _ _).test⟩
  voice := voice.voice
  row := by
    intro I J E R B a u w ht i
    obtain ⟨b, k, on⟩ := lit (B := B) (ht.pace i)
    have ct : c.d.Current (W.haven e he) (a.over i) B.ζ
        (c.dispatch e he ha B).speaker (c.dispatch e he ha B).q :=
      ⟨⟨_, b,_, ⟨k, on⟩, fun _ => le_top⟩, fun _ _ => Store.bank_top _⟩
    have ht' := ratio (he := he) (ha := ha) ht i
    refine ⟨⟨⟨voice.voice (sound ht i), c.tuned e he ha B, ct⟩, ht'⟩, fun l hn => ?_⟩
    exact Bulb.flare_guards on ht' hr.ready.sky _ _
      (((W.fit e.p e.eval).serves.region l).trans_le inf_le_right)
      ((W.road e he).bank hn)

end Cumulus

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

/-!
# Flashes light the beacon
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Diagonal
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend] [Reamp.{0}]
    {g : Config F} {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N}
    {hs : h.size < g.d.N}
    (c : Cumulus W S h hs)

variable (e : Donor W.T.K) (he : e.p ∉ g.S₀) (ha : e.p ∉ S)

omit [Reamp] in
theorem unlace (w : SpanWidth) {X} (x : ((W.haven e he).ship.port w).sys.pred X) :
    (W.haven e he).ship.read w x = RX.unlace (W.act e he).toPodium w x :=
  letI := (W.act e he).minusQ
  steamer_read (W.act e he).A.op (W.act e he).emb.op w (X := X) x

variable [W.Installed]

abbrev lamp : Lantern W.M0 (W.rxAudio e he S ha).V :=
  (W.knob e he).lantern (W.rxAllOn e he) (W.fit e.p e.eval).firm

variable {c e he ha} {A : W.T.Atlas} (front : c.Front A)
    (good : (W.rxAudio e he S ha).Good A)

include front good

theorem Front.daylight : c.d.sky.Daylight :=
  front.winter.day _ good ⟨lamp e he ha⟩

theorem Front.forecast :
    letI := c.can
    W.Forecast e he S ha c.radio c.d.sky.w (px h hs) (py h hs) := by
  let := c.can
  intro I U k q z pos pace u hu X a b
  exact W.forecast_of_copper e he S ha c.radio (W.rxAllOn e he)
    (W.fit e.p e.eval).firm front.weight (py h hs) c.d.sky (px h hs)
    (fun pos pace => Sky.FFV.probe_copper front.winter.ffv good (lamp e he ha) pace pos)
    pos pace hu a b

theorem Front.beacon : c.Beacon e he ha := by
  intro J R B pace
  let := c.can
  let p := c.dispatch e he ha B
  have pos : ∀ i, 0 < p.q i := fun i => (B.t i).property
  let ray :=
    ((W.rxAudio e he S ha).probe (lamp e he ha) R (py h hs) B.k p.q pos B.z).ray
      c.radio front.weight
  let b : Bulb c.σ c.d.G p.speaker p.q (W.knob e he).ρ.region := {
    pos := pos
    rank i := (ray i).rank
    move i := (ray i).move
    live i := (ray i).live
    answer i {_} hd {X} x :=
      (unlace e he _ (c.answer e he ha (B.k i) (B.z i) _ x)).trans
        (W.answerV_live e he S ha c.radio (W.rxAllOn e he)
          (W.fit e.p e.eval).firm front.weight (py h hs) R B.k p.q pos B.z i hd x)
  }
  obtain ⟨emb, read⟩ :=
    Sky.FFV.probe_flash front.winter.ffv good (lamp e he ha) front.winter.sky pace pos
  refine ⟨b, emb, read.toRead,?_⟩
  intro d hd X a x he
  exact (read.back d (X := c.d.s.root X) a x he.symm).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
