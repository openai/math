module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Fair
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Books
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Panel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass.Reach
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Season
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Sheen

/-!
# Weather at regional booking offices

Run an arrival, a remote mission or a straight probe with sky credentials.
The booking output is calm: the credentials continue to apply on the
movie's traced climate. We only need the **same limit**, obtained here
through the `Traces` identities. For the remote mission we may use a new
climate; the funding comparison will care only about the mood credential.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections

open LatticeModifications Supply Gig Latitude Clearance
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)
variable {I J : Type} {V : UFrame J}

namespace Pass

variable (p : Pass g W.T.K I)
variable (hq : p.v.d.p ∉ g.S₀)
variable (U : UFrame I)
variable (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (t : AlleyTerrain (W.scope p.v.d hq))
variable (L : Daylight g.setup) (c : County g W.T.K I)
variable (s : Sign) (fc : Col → g.clock.Color)
variable {W p hq U x t L c s fc}
variable (h : p.Books W hq U x t L c s fc)

section

variable (e : p.Hot (slotPrice g L W.scope) U c x s fc)
variable {T : J → AlleyTerrain (W.scope p.v.d hq)} {b : U.Branch V}
variable (z : Alley p.v x b.base T)
variable (cl : Terrain.Climate V x.shape T t)
include e z cl

lemma Hot.sky
    (spin : Sheen g)
    (fit : Terrain.Fitting V x.shape T)
    (fits : Terrain.Fits x.shape t) :
    ((p.signal W hq t).tune s fc).Sky L V x.shape T t := by
  have hub := z.hub e b.reindex.tendsto cl
  exact {
    panels := panels g
    dim := dim_pos g
    ordinary := g.slot_ordinary _
    spun := (spin _).spun
    pair := e.pair
    sub := e.subset
    fit := fits
    climate := cl
    fits := fit.fits
    sync := (z.match_hubs e b.reindex.tendsto).mono fun j n => ⟨n, z.tags ..⟩
    mild := z.mild e b.reindex.tendsto cl
    strict := by rw [g.slot_order]; exact e.strict
    velocity := Choreo.Tune.kinetic
      (by rw [g.slot_order]; exact e.strict)
      (z.mild e b.reindex.tendsto cl)
      (congrArg g.clock.speed hub.symm)
    order := e.ordered
    le := e.lo
    day := e.day _
  }

lemma Hot.fair
    (spin : Sheen g)
    (fit : Terrain.Fitting V x.shape T)
    (fits : Terrain.Fits x.shape t) (d : Deck U) :
    (p.signal W hq t).Fair L d x.shape (settlementSchedule c.r x) s fc b T where
  pos := g.clock.vol_pos _
  cordial := z.cordial e fit d
  sky := e.sky z cl spin fit fits
  paints := z.limit e b.reindex.tendsto cl

lemma Hot.ruddy
    {X : s.pair.fx → ℚ} {Y : s.pair.fy → ℚ}
    (r : p.Red U x s fc X Y) :
    ((p.signal W hq t).tune s fc).Red V T t X Y := by
  obtain ⟨u, v⟩ := z.lush e b.reindex.tendsto cl r
  exact ⟨u, v, z.copies b.reindex.tendsto r, e.shot.rational.speed⟩

end

include h

lemma Books.red
    {X : s.pair.fx → ℚ} {Y : s.pair.fy → ℚ}
    (r : p.Red U x s fc X Y) :
    ((p.signal W hq t).tune s fc).Red U (p.v.hover x (W.scope p.v.d hq)).base t X Y :=
  h.hot.ruddy (b := .id U) (alley_near ..) h.climate r

variable [VelocityKit.{0}]
variable (Y : W.YearReady) (spin : Sheen g)
include Y spin

lemma Books.fair (d : Deck U) :
    (p.signal W hq t).Fair L d x.shape (settlementSchedule c.r x) s fc
      (.id U) (p.v.hover x (W.scope p.v.d hq)).base :=
  h.hot.fair (alley_near ..) h.climate spin (h.fitting Y) h.fits d

lemma Books.calm (d : Deck U) :
    (p.book W hq U x t).toMood.Calm L d x.shape (settlementSchedule c.r x) s fc := by
  let z := p.book W hq U x t
  let f := UFrame.Branch.left U fun i => (z.run i).U
  have k := Traces.extend (.id U) f
  rw [UFrame.Branch.id_trans] at k
  exact (h.fair Y spin d).trace k

omit h Y [VelocityKit] in
lemma Hot.reach_calm
    (e : p.Hot (slotPrice g L W.scope) U c x s fc)
    (hq : p.v.d.p ∉ g.S₀) (N : W.FarFleet) :
    ∃ t, ∀ d : Deck U, (p.reach W hq x t N).Calm L d x.shape (settlementSchedule c.r x) s fc := by
  have fit := e.reach_fitting (hq := hq) N
  obtain ⟨t, u, v⟩ := fit.limit
  exact ⟨t, fun d => e.fair (reach_alley N) v spin fit u d⟩

end Pass

namespace Glade

variable {U : UFrame I}

variable (a : Glade g W.T.K)
variable (S : Finset Nat.Primes) (r : Stage g.d.N)

variable (hq : a.d.p ∉ g.S₀)
variable (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (b : U.Branch V) (k : J → r.Packet → ℤ)
variable (t : AlleyTerrain (W.scope a.d hq))
variable (L : Daylight g.setup)
variable (s : Sign) (fc : Col → g.clock.Color)
variable {W a S r hq x b k t L s fc}
variable (h : a.Books W S r hq x b k t L s fc)

section

variable (e : a.Hot (slotPrice g L W.scope) S r U x s fc)
variable {T : J → AlleyTerrain (W.scope a.d hq)}
variable (z : Yard x b T)
variable (cl : Terrain.Climate V x.shape T t)
include e z cl

lemma Hot.sky
    (spin : Sheen g)
    (fit : Terrain.Fitting V x.shape T)
    (fits : Terrain.Fits x.shape t) :
    ((a.signal W hq t).tune s fc).Sky L V x.shape T t := by
  have hub := z.hub e cl
  exact {
    panels := panels g
    dim := dim_pos g
    ordinary := g.slot_ordinary _
    spun := (spin _).spun
    pair := e.pair
    sub := e.subset
    fit := fits
    climate := cl
    fits := fit.fits
    sync := (z.match_hubs e).mono fun j n => ⟨n, z.tags ..⟩
    mild := z.mild e cl
    strict := by rw [g.slot_order]; exact e.strict
    velocity := Choreo.Tune.kinetic
      (by rw [g.slot_order]; exact e.strict)
      (z.mild e cl)
      (by
        change g.clock.speed (g.clock.shift 0 (fc s.left)) = g.clock.speed (t.colors s.left)
        rw [ClockData.shift_zero, hub])
    order := e.ordered
    le := e.lo
    day := by
      have cost := e.cost
      unfold slotPrice at cost
      rw [dite_eq_left hq] at cost
      exact cost
  }

lemma Hot.fair
    (spin : Sheen g)
    (fit : Terrain.Fitting V x.shape T)
    (fits : Terrain.Fits x.shape t) (d : Deck U) :
    (a.signal W hq t).Fair L d x.shape (settlementSchedule 0 x) s fc b T where
  pos := g.clock.vol_pos _
  cordial := z.cordial fit d
  sky := e.sky z cl spin fit fits
  paints := by
    intro i hi
    change t.colors i = g.clock.shift 0 (fc i)
    rw [ClockData.shift_zero]
    exact z.limit e cl i hi

lemma Hot.ruddy
    {X : s.pair.fx → ℚ} {Y : s.pair.fy → ℚ}
    (red : a.Red U x s fc X Y) :
    ((a.signal W hq t).tune s fc).Red V T t X Y := by
  obtain ⟨u, v⟩ := z.lush e cl red
  refine ⟨u, v, z.copies red, ?_⟩
  intro i
  change ∃ q : ℚ, (q : ℝ) = g.clock.speed (g.clock.shift 0 (fc s.left)) i
  rw [ClockData.shift_zero]
  exact e.rational.speed i

end

include h

lemma Books.red
    {X : s.pair.fx → ℚ} {Y : s.pair.fy → ℚ}
    (red : a.Red U x s fc X Y) :
    ((a.signal W hq t).tune s fc).Red V (probeTerrain (W.scope a.d hq) x b k) t X Y :=
  h.hot.ruddy (probe_yard ..) h.climate red

variable (spin : Sheen g)
include spin

lemma Books.fair (d : Deck U) :
    (a.signal W hq t).Fair L d x.shape (settlementSchedule 0 x) s fc b
      (probeTerrain (W.scope a.d hq) x b k) :=
  h.hot.fair (probe_yard ..) h.climate spin h.fitting h.fits d

lemma Books.calm (τ : Hall.Fold W.T r.Axis) (d : Deck U) :
    (a.book W S r τ hq x b k t).toMood.Calm L d x.shape (settlementSchedule 0 x) s fc :=
  (h.fair spin d).trace (Traces.sigma b)

end Glade

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
