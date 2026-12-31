module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Press
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Height.Reaches
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Cedar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz.Speaker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz.Warm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Shelf.Light
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Big
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Glider
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.ClaimThrifty.Savers
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.YearReady
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Viewport
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Flat

/-!
# Computing at a mixer: the pairing value on a pair of learners

To get `Press`, it remains to compute on the issued ration for a particular
broker appointment. More precisely we may specify *some* issued ration, and
may compute with *wider* apertures for both claimant and maker (`Negative`),
sufficient because `Parallax` will relate the pairing value for that ration
to the one requested at the appointment.

Use a ration for which the broker has specially endorsed vouchers (at the
flat mixer terrain). We get geometry supporting both the broker appointment
and `Speak` (the latter on wider apertures), so we can compute by `Speak`.

Companions:

* `Mixer`: geometry, stationing and the wages at the slot;
  stop at a fresh short spark for testing (`../YTravel/Mixer`).
* `Height`: on the widened aperture, the credentials
  to open at the geometric station.
* `../YTravel/Cedar`, `../Gozz/Warm`: reading loyalty.
* `../Gozz/Speaker`: interpretation of exchange.
* `Parallax`: trimming, repricing and portability.
* `Press`: choosing the calibration, reducing to computation at mixers.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Pair Illum DG Supply Emission Aero Anchor

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]

variable [Serre.Available.{0}] [HaveLocale]
open scoped Flume Shuttles
variable [Flume] [Shuttles] [Brew] [Blend] [Reamp.{0}]
variable [∀ R : Wall.Roster, Wall.WTProgram R] [Db.Law]

variable [g.ValidBig]

set_option backward.isDefEq.lazyProjDelta false

variable (W : Hanger g) (L : Daylight g.setup) (R : Wall.Reservoir) (c : Census)

/-- Annual premises for the mixer exchange. -/
public structure Expedition : Prop where
  year : W.YearReady
  serves : Glider.Serves W L
  height : Height.Reaches W L R
  shelf (d : Donor W.T.K) hd : ∃ s : Clearance.Shelf g (W.scope d hd), s.Illuminated R ∧
    s.salon.flare.Sparks
  cedar : YTravel.Travels W L R c
  mama : Gozz.Mama W L R c
  thrift : ClaimThrifty W
  speaker : Gozz.Speak W.toPalace L R

namespace Expedition
open Air _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Mixer

variable {W L R c} (u : Townhall W.toAgora c)

variable (h : Expedition W L R c)
include h

section printing
variable [CoreLaw] [GridAPI]
variable {u} {B : Basic F g.n g.b}
    {Y : Learner W u B.mate} {X : Learner W u B} {d : Multiplier}
    {s : Droit} {Ω : Plaque g.setup} (k : Correlation B s Ω)
    {m : Mixer g W.T.K} {br : W.windrose.Broker m.b m.a (Plaque g.setup)}
    (pass : br.Boarding (Y.feed d) (X.feed d) s Ω)
    {e : W.windrose.Spool} {i : W.windrose.Pad}
    {o : Outfit e (m.scope _ i) m.w}
include k pass

/-- Photograph the cabin on a slightly wider aperture:
Maker x (back) is on learner Y, claimant y (front) on learner X. -/
private lemma photograph (rack : o.Racket m.b m.a)
    {b} (stop : YTravel.Stop m.a m.b b m.w)
    {hq sd l α} {sheet : Clearance.Shelf g (W.scope m.v.clear hq)}
    (light : sheet.Illuminated R)
    (geo : Height.Geometry W L R (Height.locate W L m l hq sd sheet i α) m.b)
    (z) :
    m.Negative o α Ω (Y.feed d) (X.feed d) z
      (s.unit m.b * (m.p.orbit X.galaxy).row z) := by
  let H := Height.locate W L m l hq sd sheet i α
  let y : H.Y W.windrose.mode e := claimant rack
  let x : H.X W.windrose.mode e := maker rack
  let ψ := m.claim (X.feed d) i o.jx z
  let χ := m.make (Y.feed d) i o.jy
  let C := (m.p.orbit X.galaxy).row z
  -- Clearing credentials for these wages.
  have v := pass.valid
  have pos := geo.office.fair.harmonious.pos
  have safe := geo.office.fair.harmonious.lt
  have claimed : Gozz.Admits H L R W.windrose.mode (g.clock.totalDim / 2) y.O.root ψ B C := by
    obtain ⟨_, _, cross⟩ := pass.drift.sky
    have ok : (County.absolute m.v.plain).OK mainU := v.vista.plain
    have wind : W.Rgov.Crosswind W.street.D W.street.q m.v :=
      { cross v.vista with noon := X.sunny.rUp.noon ok }
    exact h.cedar u B X.e X.o X.near (stop.trip v.toOk) wind pass.full.right
      i o.jx rack.license.front sheet light.toPrepared H.K geo.coveY H.a pos safe d z
  have promise : Gozz.Promises H L R W.windrose.mode (g.clock.totalDim / 2) χ B :=
    h.mama u B Y.e Y.o Y.sunny Y.comfort Y.near Y.horizontal
      m v i o.jx o.jy rack.license hq sd sheet light.toPrepared light.lit.festival
      geo.office.viable geo.office.fitsX geo.basis H.K geo.coveX H.a pos safe d
  -- Put it on speaker.
  have thrift := h.thrift X.sunny _ _ d X.comfort X.near m v pass.full.right rack.license z
  obtain ⟨play, color⟩ := h.speaker H y x B C Ω geo.office trivial k.patch
    geo.degree (litX rack pass z) thrift.1 thrift.2 claimed promise
  refine from_receipt rack pass (fun w Δ => Anchor.area Δ * H.fee w) play (color.trans ?_)
  rw [Droit.unit, geo.kappa, k.cost]
  exact mul_right_comm _ _ _

end printing

variable [CoreLaw] [GridAPI]

public theorem press (power : W.Power)
    (tip : ∀ B (X : Learner W u B), W.Tip X.estate) :
    Press W u (fun b _ _ a => Glider.broker W L b a) where
  power := power
  tip := tip
  acc _ _ _ _ v := (h.serves _ _ _ _ v).1
  area _ _ _ _ := rfl
  prints _ Y X d m _ _ k := by
    intro pass e _ stop i o st rack
    obtain ⟨acc, service⟩ := h.serves _ _ _ _ st.valid
    -- The flat terrain is eligible.
    have hq := st.valid.vista.good
    have sd := g.strong _ hq
    have books := st.hot.flat_books h.year
      (Regional.flat (X := m.w.color) hq rfl fun _ => rfl)
    -- Issue for this appointment. For the photograph we get the geometry too.
    obtain ⟨α, issued, voucher⟩ := service _ _ st.ready hq _ books
    obtain ⟨sheet, light, sparks⟩ := h.shelf m.v.clear hq
    refine ⟨α, issued, photograph (l := st.land) (sd := sd) h k pass rack stop light ?_⟩
    exact h.height m st.land hq sd sheet i α st.valid st.copies st.mast
      light.toPrepared sparks books voucher (acc.clear issued).punch

end Expedition
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
