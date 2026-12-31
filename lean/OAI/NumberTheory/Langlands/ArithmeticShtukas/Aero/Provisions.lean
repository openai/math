module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Credentials
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Ration
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Wages
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Marine

/-!
# Yearly provisions

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Anchor Emission UV Cuisine Tide PIT Telemetry

set_option backward.isDefEq.lazyProjDelta false

open scoped Ac
open Hold

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [Brew] [Blend] [VelocityKit] [Reamp] in
/-- As in Staffed.exists_vol, now with the specified (profile-independent)
positive volume promised by the ration. -/
theorem at_portion
    {K : Ac.{0}} [Tensor K] {V : Type} {R : Gov g V K}
    {m : (R.script.theme I).Records} {Y : Face} {c : Col → g.clock.Color}
    (p : R.Portion U m Y c)
    (staffed : Staffed (R.years I) U m Y) :
    Worthy (m.station U Y) ((R.years I).lamp m)
      (fun t => Gov.raw g Y c (fun i => t i)) := by
  refine ⟨staffed.fits,fun h => ?_⟩
  have pay := h.crest rfl p.correct
  change len _ ((plank U _).totalObj (glow _ _)) = _
  rw [ULPlan.totalObj_eq _ _ (staffed.fits h)]
  obtain ⟨_,_,_,age⟩ := staffed
  apply tendsto_nhds_unique (U.ranked_transfers _ _)
  refine pay.congr (fun i => ?_)
  refine Eq.trans (one_mul _).symm ?_
  rw [← (age.lamp i).scale]
  exact (((R.years I).lamp m i).eye.len_eval _).symm

variable {α : Preamble W}
variable {area : Plaque g.setup → ℝ}
variable {e : Ephemeris α}

open Pair Illum

abbrev stations (e : Ephemeris α) :
    Dishes (booth (airmass W)) α.pole α.b α.Pose :=
  fun x i => ⟨(e.radio.listen x i).J,(e.radio.listen x i).u⟩

abbrev odometer (α : Preamble W) (area : Plaque g.setup → ℝ) :
    Odometer g.setup where
  len t := Gov.raw g α.b.twin.face α.b.colors (fun j => t j)
  fee := tariff α area

/-- Timetable obligations at the Pilot. Use a static R-hanger seat. -/
structure Ticket (e : Ephemeris α) (area : Plaque g.setup → ℝ)
    (d : ℕ) (x : α.Glow MainIdx) (i : W.Rgov.Pad mainU) : Prop where
  exposure : Spool W.regSky mainU → Exposure (f := W.regSky) (α.pair false) mainU i.data
  estate : Hold.Estate (W.regSky.years MainIdx) mainU i.data α.b.face α.b.twin.face α.b.union
  payload :
    let p := e.pilot x i
    let o := α.origin 1
    let σ := α.strait false 1
    let fee := tariff α area
    let site := i.data.station mainU
    Recipe.Good (site α.b.union) p.k σ.Wide fee ∧
    p.BaseAt o σ i.data p.k ∧
    (e.plan false 1).Quota o σ i.data fee p.toStripPair d ∧
    ∀ v, o.Valid v →
      (∃ cost, Recipe.Good (site α.b.face) (p.x v) σ.left.Wide cost) ∧
      (∃ cost, Recipe.Good (site α.b.twin.face) (p.y v) σ.right.Wide cost) ∧
      Bear.Bears (W.Rgov.years MainIdx) mainU .direct α.b.face i.data
        σ.left.Wide (p.x v) Set.univ (Arch.vertex _ _ _ _) ((e.radio.listen x i).u v)

lemma Ticket.airplay {d : ℕ} {x : α.Glow MainIdx} {i : W.Rgov.Pad mainU}
    (ticket : Ticket e area d x i) (ration : W.Rgov.Rationed)
    (good : x.Good mainU α.b) (apt : W.Rgov.RApt x.land (x.pal α.b) i) :
    Airplay (α.origin 1) (α.strait false 1) (e.plan false 1) (odometer α area)
      d (stations e x i) (e.pilot x i).k := by
  obtain ⟨fee,base,quota,gauge⟩ := ticket.payload
  refine ⟨ticket.estate,fee,(e.pilot x i).toStripPair,?_,fun v hv => (gauge v hv).2.2⟩
  have portion := ration.glow good apt α.b.twin.nonempty α.b.twin_sub_union
  exact {
    vol := at_portion portion ticket.estate.right
    left := unfrayed fun v hv => (gauge v hv).1
    right := unfrayed fun v hv => (gauge v hv).2.1
    base := base
    quota := quota
  }

/-- Timetable: covenants at the lit Pilot. -/
def Timetable (e : Ephemeris α) (area : Plaque g.setup → ℝ)
    (B : Brokers (airmass W) α.b) : Prop :=
  ∀ d, ∃ N, ∀ x (i : W.Rgov.Pad mainU), α.Lit N x (α.seat i) →
    Ticket e area d x i ∧
      ∀ p (a : Pilot α.pole p), a.Valid α.b → Listens x a α.b N →
        a.Pad α.b W.Rgov i →
        let b := B α.pole p a
        b.area = area ∧ α.Adequate b.pr ∧
          b.seal (Windrose.base α.b a) (profile a x i) (e.pilot x i).k

theorem Timetable.post {B} (t : Timetable e area B) (res : e.Reserves)
    (ration : W.Rgov.Rationed) :
    Post (b := α.b) (α.origin 1) (α.strait false 1) (odometer α area)
      (passport B α.card.g (tariff α area)) (stations e) := by
  refine ⟨α.strait_sound false one_pos,e.plan false 1,res _ _ one_pos,fun d => ?_⟩
  obtain ⟨N,h⟩ := t d
  refine ⟨N, fun p a valid x l i pad => ?_⟩
  obtain ⟨ticket,cabin⟩ := h x i (listens_lit l pad)
  obtain ⟨fee,pay,seal'⟩ := cabin _ _ valid l pad
  refine ⟨ticket.exposure,(e.pilot x i).k,
    stamped fee pay valid l pad seal',ticket.airplay ration l.good ?_⟩
  rw [l.land,l.pal]
  exact pad.apt

theorem Timetable.awards [DG.Db.Law]
    [Stock.StepLaw] [Rollout.Tools] [Theme.GrowLaw]
    [TransmitterAPI.{1,1}] [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]
    (esc : EstateEscrow W.street) (sun : W.street.Sunny)
    {B} (t : Timetable e area B) (res : e.Reserves) (ration : W.Rgov.Rationed)
    {x y : Estate W.street} (cx : x.Comfort) (cy : y.Comfort)
    {ox oy} (ax : x.NearAccounts ox) (ay : y.NearAccounts oy)
    (opp : Opposite y.galaxy x.galaxy) {c}
    (route : SeaRoute α.b B (wage y oy c) (wage x ox c)) :
    Awards (channels (α.origin 1) (stations e)) x c := by
  obtain ⟨_,_,pos,test,lic⟩ := covenant (t.post res ration) (route.forecast _ _)
  exact Aero.awards α.short pos (esc sun cy cx ay ax opp) test lic

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
