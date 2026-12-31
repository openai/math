module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Double

/-!
# Postal and mixer inputs

The arithmetic activation input a sender publishes at the Era seating
is called the Stamp here. We isolate what the wind+mixer side needs to see.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission Pair Illum
open PIT Cuisine Tide Anchor
open UV Origin _root_.Filter

set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {f : Starlight}
variable {q p : Pole g K} {b : Spark g}
variable {v : BoothEra g K f}
variable {l : g.setup.Scope q.d.p} {k : g.setup.QuakeShape}

local notation "P" => Plaque g.setup
local notation "τ" => pairOf b

abbrev BoothEra.Recipe (v : BoothEra g K f) (i : v.Seat) :=
  Cuisine.Recipe mainU ((f.years MainIdx).lamp i.data) P

/-- A stamp is a predicate on recipes at booked stations.
One does not expose the arithmetic timeline in order to obtain tuning bounds. -/
abbrev Stamp (v : BoothEra g K f) (q : Pole g K) :=
  ∀ (p : Pole g K) (_ : Pilot q p) (_ : Flash q)
    (i : v.Seat), v.Recipe i → Prop

abbrev Dishes (v : BoothEra g K f) (q : Pole g K) (b : Spark g) (J : Type) :=
  Flash q → ∀ i, Dish v b i J

abbrev channels (o : Origin l k) (u : Dishes v q b (Pose l)) :
    Band v.D v.R q b :=
  uvBand o fun r i => (u r i).mic

/-- Postal service: sensor authority, arithmetic timetable and thermo legitimacy.
At any station (possibly requiring a later appointment on the same schedule,
by the deadline argument), if paired on a valid itinerary,
there is an approved recipe. -/
def Post (o : Origin l k) (σ : Strait τ) (m : Odometer g.setup) (stamp : Stamp v q)
    (u : Dishes v q b (Pose l)) : Prop :=
  σ.Sound ∧ ∃ B : Blueprint l, B.Good o σ ∧
    ∀ depth, ∃ deadline,
      ∀ (p : Pole g K) (a : Pilot q p), a.Valid b →
        ∀ r, Listens r a b deadline →
        ∀ i, a.Pad b v.R i →
          (Spool f mainU → Exposure τ mainU i.data) ∧
          ∃ R, stamp p a r i R ∧ Airplay o σ B m depth (u r i) R

variable [DG.Db.Law]

/-- Wind forecast: a dial passing the requisite test-form bounds, then
uniform tuning at every sufficiently wide frequency. -/
def Forecast (b : Spark g) (stamp : Stamp v q)
    (fee : Qty → P → ℝ) (y x : Wage v.D v.R) : Prop :=
  ∃ (d : ℕ) (blade : Plate d 0) (Ω : P) (h : ℚ) (t : Dial),
    0 < h ∧ Test (y.dues h) (x.dues h) b t ∧
      ∀ᶠ n in atTop, ∀ M, 0 < M → ∃ L c, 0 < L ∧ 0 < c ∧
        ∀ p (a : Pilot q p) r i R, stamp p a r i R →
          ∀ χ, Wage.Mandate y x b t h n M a i χ →
            Bid v b (rail blade (pairOf b) n) Ω h n L c fee i R χ

theorem covenant
    [Stock.StepLaw] [Rollout.Tools]
    [TransmitterAPI.{1,1}] [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]
    {o : Origin l k} {σ : Strait τ} {m : Odometer g.setup} {stamp : Stamp v q}
    {u : Dishes v q b (Pose l)} {y x : Wage v.D v.R}
    (post : Post o σ m stamp u)
    (cast : Forecast b stamp m.fee y x) :
    ∃ (h : ℚ) (t : Dial), 0 < h ∧ Test (y.dues h) (x.dues h) b t ∧
      ∀ᶠ n in atTop, Licence (channels o u) y x t h n := by
  let e : Echo mainU f.W := ⟨f.scale, Stock.step _ _ _⟩
  have : AllLengths (f.A mainU) := e.lengths_step
  obtain ⟨d,blade,Ω,h,t,hpos,test,cast⟩ := cast
  obtain ⟨sound,B,good,post⟩ := post
  refine ⟨h,t,hpos,test,?_⟩
  filter_upwards [cast,rail_wide blade sound] with n bid wide
  refine Broadcasts.licence (Ω := Ω) (m := m) ?_ good wide
  intro M hM
  obtain ⟨L,c,hL,hc,tune⟩ := bid M hM
  refine ⟨L,c,hL,hc,fun depth => ?_⟩
  obtain ⟨deadline,deliver⟩ := post depth
  refine ⟨deadline, ?_⟩
  intro p a r listens i pad χ mandate
  have va : a.Valid b := by obtain ⟨_,_,_,g,_⟩ := mandate; exact g.valid
  obtain ⟨ex,R,marked,air⟩ := deliver p a va r listens i pad
  exact air.cue wide ex (tune p a r i R marked _ mandate)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
