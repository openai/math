module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Parcel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCoat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Lobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Invite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Award
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice

/-!
# The correction planner: board

Here we set up the full and reduced layouts in which we can invoke the era solver.
Even though the frequency costs (and currency for pricing the truncation) depend on
the layout, the stamps accounting for the packets themselves do not depend on it.
Thus we can compare coefficients on dropping a packet.

* `Parcel.Horizon`: geometry qualifications, including Terrain;
* `Parcel.Sound`: candidate bed;
* `Parcel.Stocked`: entrance coat ink, before a run of the planner.
* `Venue.OK`: all scenery through a pass (one rank), including
  badge allocations;
* `Board`: runs, including `Venue.standing` (actual configuration,
  using long mileage) and `Venue.trial` (isolated pen using
  short mileage).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section
section
namespace Credit

open ZoomCalc Pen Counter Crown

variable [Request] [Design] [Forecast] [Zoom]

/-- Stamps of a pair of interlocked years. -/
inductive Stamp (p : Parcel) where
  | ahead (c : Year.Cell) (k : Coin (Print.size p.z.menu))
  | guest (j : Fin p.guest.colors)
  | now (c : Year.Cell) (k : Coin (Print.size p.y.menu))
  | soft (i : Fin p.y.steps)
  deriving DecidableEq, Fintype

namespace Stamp
variable {p : Parcel}

theorem now_inj (c : Year.Cell) : Function.Injective (now (p := p) c) :=
  fun _ _ h => (now.inj h).2

theorem ahead_inj (c : Year.Cell) : Function.Injective (ahead (p := p) c) :=
  fun _ _ h => (ahead.inj h).2

def rate : Stamp p → Rate p.y
  | .now c k =>
    if k.Wave then 0 else batchRate p.y c k.batch k.neg
  | _ => 0

end Stamp

namespace Parcel

abbrev tail : Crown.Tail := ⟨1, fun _ => 5⟩

variable (p : Parcel)

abbrev Index := MI (Stamp p)

abbrev mileage : Mileage := ⟨p.y, p.z⟩

def charge (n : p.Index) : Rate p.y := ∑ k : Stamp p, n k • k.rate

theorem charge_zero : p.charge 0 = 0 := by simp [charge]

theorem charge_add (n n' : p.Index) : p.charge (n+n') = p.charge n + p.charge n' := by
  simp only [charge, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  exact fun k _ => add_smul _ _ _

theorem charge_basis (k : Stamp p) : p.charge (MI.basis k) = k.rate := by
  classical
  simp [charge, MI.basis]

end Parcel

/--
* Long: ahead packets (possibly none), guest, current packets, tone.
* Short: just current packets and tone.
-/
inductive Board (p : Parcel) where
  | long (now ahead : Finset Year.Cell)
  | short (now : Finset Year.Cell)

abbrev Parcel.full (p : Parcel) : Board p := .long p.now p.ahead

namespace Venue
variable (e : Venue)

abbrev standing : Board e.toParcel := .long (e.through e.j) e.ahead
abbrev trial (c : Year.Cell) : Board e.toParcel := .short {c}

end Venue

namespace Board
variable {p : Parcel}

abbrev plan (b : Board p) : Plan where
  ahead := match b with | .long _ a => a | .short _ => ∅
  guest := match b with | .long .. => some p.guest | .short .. => none
  now := match b with | .long n _ => n | .short n => n
  tail := some Parcel.tail

variable (b : Board p)

abbrev mileage : Mileage := ⟨p.y, match b with | .long .. => p.z | .short .. => p.y⟩

abbrev meter (l : Lease) : Meter :=
  ⟨b.mileage, p.toll, l.u, match b with | .long .. => false | .short .. => true⟩

theorem rings : b.plan.rings := rfl

abbrev seat : b.plan.tune.Seat .tone := b.plan.toneSeat b.rings
abbrev note : b.plan.tune.Note := b.plan.toneNote b.rings (0 : Fin 1)

structure OK : Prop where
  now : b.plan.now ⊆ p.now
  ahead : b.plan.ahead ⊆ p.ahead

structure Plays (j : Year.Rank) : Prop where
  now : b.plan.now ⊆ p.through j
  ahead : b.plan.ahead ⊆ p.ahead

theorem standing (e : Venue) : e.standing.Plays e.j := ⟨fun _ h => h, fun _ h => h⟩

theorem trial (e : Venue) {c : Year.Cell} (hc : c ∈ e.through e.j) :
    (e.trial c).Plays e.j :=
  ⟨Finset.singleton_subset_iff.mpr hc, Finset.empty_subset _⟩

theorem Plays.ok {b : Board p} {j} (h : b.Plays j) : b.OK :=
  ⟨fun _ hc => (Parcel.mem_through.mp (h.now hc)).1, h.ahead⟩

def color : Fin b.plan.cameo.colors → Fin p.guest.colors :=
  match b with
  | .long .. => id
  | .short .. => Fin.elim0

def aheadStamp (c : Year.Cell) (h : c ∈ b.plan.ahead) :
    Coin (Print.size b.mileage.z.menu) → Stamp p :=
  match b with
  | .long .. => Stamp.ahead c
  | .short .. => (Finset.notMem_empty _ h).elim

def stamps : Stamps b.plan (b.plan.menus b.mileage) (Stamp p) where
  pen
    | ⟨.now,c,_⟩ => Stamp.now c
    | ⟨.ahead,c,h⟩ => b.aheadStamp c h
  guest j := .guest (b.color j)

theorem color_inj : Function.Injective b.color := by
  cases b with
  | long => exact fun _ _ h => h
  | short => exact fun j => Fin.elim0 j

theorem stamps_good : b.stamps.Good where
  guest := fun _ _ h => b.color_inj (Stamp.guest.inj h)
  pen
    | ⟨.now,c,_⟩ => Stamp.now_inj c
    | ⟨.ahead,c,h⟩ => by
      cases b with
      | long => exact Stamp.ahead_inj c
      | short => exact (Finset.notMem_empty _ h).elim
  ne := by
    rintro ⟨_ | _, c, h⟩ k j
    · cases b
      · intro e; cases e
      · exact (Finset.notMem_empty _ h).elim
    · intro e; cases e
  sep := by
    cases b with
    | long => rintro ⟨_|_, c, h⟩ ⟨_|_, c', h'⟩ k j e <;> cases e <;> rfl
    | short =>
      rintro ⟨_|_, c, h⟩ i
      · exact (Finset.notMem_empty _ h).elim
      rcases i with ⟨_|_, c', h'⟩
      · exact (Finset.notMem_empty _ h').elim
      intro k j e; cases e; rfl

end Board

namespace Parcel

/-- Cases run over the spectator coordinate `v`. Also duplicate each
case over an auxiliary discrete index (to be used by the broker for
pricing stamps). -/
abbrev Case := ℕ × (Unit → K)

abbrev point (v : K) : Case := (0,fun _ => v)

abbrev drop (u : Case) : Unit × (Unit → K) := ((), u.2)

def scenes (p : Parcel) (s : Stand) : Crown.Scene ℕ Unit where
  leaflet := (p.scene s).leaflet
  lobby b := (p.scene s).lobby (drop b)
  aux c :=
    let a := (p.scene s).aux c
    ⟨a.port, a.tiled, a.mast ∘ drop⟩

/-- Basic class of fields which are allowed without any stamps. -/
def air (p : Parcel) (f : DSL.Ground ℕ Unit) : Prop :=
  (∀ i j, f i = f j) ∧ ∀ i, UniformZ (1000*p.toll.charge) (f i)

end Parcel

namespace Board

variable {p : Parcel} (b : Board p)

def terrain : Terrain b.plan ℕ Unit where
  scene := p.scenes
  guest j _ v := p.ruling (b.color j) (v ())

/-! Restricting terrain. -/
namespace OK
variable {b} (h : b.OK)

abbrev leaf (i : b.plan.Leaf) : p.full.plan.Leaf :=
  ⟨i.stand, i.cell, by
    rcases i with ⟨_|_,_,hi⟩
    · exact h.ahead hi
    · exact h.now hi⟩

theorem year (i : b.plan.Leaf) : i.year b.mileage = (h.leaf i).year p.mileage := by
  cases b
  · rfl
  rcases i with ⟨_|_, _, hi⟩
  · exact (Finset.notMem_empty _ hi).elim
  · rfl

include h

theorem firm (hf : p.full.terrain.Firm p.mileage p.toll p.air) :
    b.terrain.Firm b.mileage p.toll p.air where
  leaflet i := by rw [h.year]; exact hf.leaflet (h.leaf i)
  soil i := by rw [h.year]; exact hf.soil (h.leaf i)
  guest j := hf.guest (b.color j)
  against i c := by
    rw [h.year]
    induction c using b.plan.colorCases with
    | pen i' w =>
      intro hlo
      rw [Terrain.palette_pen]
      have := hf.against (h.leaf i) ((h.leaf i').seat.wing w) hlo
      rw [Terrain.palette_pen] at this
      exact this
    | guest j =>
      intro hlo
      rw [Terrain.palette_guest]
      have := hf.against (h.leaf i) (p.full.plan.guestColor (b.color j)) hlo
      rw [Terrain.palette_guest] at this
      exact this

theorem aura (hf : p.full.terrain.Aura p.toll) : b.terrain.Aura p.toll where
  soil i := hf.soil (h.leaf i)
  guest j := hf.guest (b.color j)

end OK

/-- The palettes ignore the auxiliary index. -/
theorem palette_fixed (r : Bool) (c : b.plan.tune.Color) (i j : ℕ) :
    let f := ((b.terrain.relax r).palette p.toll c).rule
    f i = f j := by
  induction c using b.plan.colorCases with
  | pen => rw [Terrain.palette_pen]; rfl
  | guest => rw [Terrain.palette_guest]; rfl

end Board

namespace Parcel

open Silo
variable (p : Parcel)

abbrev dawn : ℝ := Coat.width p.y

/-- Ordinary pen programs with batch reserves. -/
structure Stocked (coat : Stock) : Prop where
  ready (c) : c ∈ p.now →
    Coat.Ready (Print.staff p.y.menu) p.y (p.gear c).tiled (fun v => coat v c)
  moves (c) : c ∈ p.now → ∀ ⦃v v' t z⦄, p.group.Jump v v' t z →
    Coat.Moves (Print.staff p.y.menu) (coat v c) (coat v' c) (Rotate.Iso.az t z).pos
  reserve (c) : c ∈ p.now → ∀ v, Reserve p.y (coat v c)

end Parcel

namespace Venue
variable {e : Venue} {coat : Stock} {l : Lease}

theorem stocked_fresh (h : e.Stocked coat) (g : Film) :
    e.Fresh (baseSheet e.y g coat) 0 true :=
  e.fresh_base g coat (fun c hc => h.reserve c (Parcel.mem_active.mp hc).1)

theorem stocked_paying (h : e.Stocked coat) (hl : l.Good e.y e.j) (g : Film) :
    e.Paying l (baseSheet e.y g coat) where
  soft _ := Soft.zero
  mirror c hc lane wing := by
    have hm := (Parcel.mem_through.mp hc).1
    exact ⟨fun neg _ _ _ _ hj _ z x => h.moves c hm hj lane wing neg z x,
      fun neg v _ z => (h.ready c hm).conj v lane wing neg z⟩
  ink c hc lane wing neg := by
    have hm := (Parcel.mem_through.mp hc).1
    by_cases hb : reserved e.y (laneBatch e.y lane)
    · convert Sticker.zero using 1
      funext v X
      exact h.reserve c hm v lane hb wing neg
    rw [batchRate_zero hb]
    have hi := h.ready c hm
    refine ⟨fun v _ => hi.price v lane wing neg, fun _ _ _ _ _ => rfl,
      fun v _ x z r hr => hi.periodic v lane wing neg z (z+r) x
        (by simpa using cartInt_k.mp hr),
      fun hh v _ z x => hi.flat hh v lane wing neg 0 z x, ?_, ?_,
      fun _ _ _ => Tuning.Song.const _⟩
    · have a : Lifts (id : Site → Site) := LiftsOn.id
      exact (hi.lifts lane wing neg).comp
        (a.snd.snd.fst.pair (a.fst.pair a.snd.snd.snd)) (Set.mapsTo_univ ..)
    · intro γ hγ
      have hd : e.dawn ≤ l.S := le_trans (by yearprice []) hl.S_lo
      exact hi.hol lane wing neg ((γ 0).2.2.1, (γ 0).1, (γ 0).2.2.2)
        (hγ.arc.snd.snd.fst.pair (hγ.arc.fst.pair hγ.arc.snd.snd.snd)) (by
          intro t ht; exact ⟨(hγ.z ht).mono hl.u_lo, ((hγ.v ht).pair (hγ.x ht)).mono hd⟩)
end Venue

end Credit
end

section
namespace DSL

open ZoomCalc
variable [Zoom]

/-- Restriction used because the same layout and palette are replayed
over an auxiliary dial. -/
theorem GroundTheory.with_fixed {β ρ σ C : Type}
    [LinearOrder C] [Finite ρ] {N : ℕ} {D : Set (MI σ)}
    {p : C → Palette β ρ} {G : Ticket C N → GroundGrammar σ β ρ}
    (h : GroundTheory D p G) (hp : ∀ c a b, (p c).rule a = (p c).rule b) :
    GroundTheory D p (fun t d f => G t d f ∧ ∀ a b, f a = f b) where
  dx hd hf i :=
    ⟨h.dx hd hf.1 i, fun a b => by unfold Ground.dx; rw [hf.2 a b]⟩
  mono l hd hf := ⟨h.mono l hd hf.1, hf.2⟩
  edge ht hm hd hf :=
    ⟨h.edge ht hm hd hf.1, fun a b => by unfold Palette.act; rw [hp _ a b, hf.2 a b]⟩
  alg t := {
    down := (h.alg t).down
    one := ⟨(h.alg t).one, fun _ _ => rfl⟩
    mul hd hf hg :=
      ⟨(h.alg t).mul hd hf.1 hg.1,
        fun a b => congrArg₂ (· * ·) (hf.2 a b) (hg.2 a b)⟩
    stable hd :=
      let s := (h.alg t).stable hd
      { good hf := s.good hf.1
        zero := ⟨s.zero, fun _ _ => rfl⟩
        add hf hg := ⟨s.add hf.1 hg.1, fun a b => congrArg₂ (· + ·) (hf.2 a b) (hg.2 a b)⟩
        smul z hf := ⟨s.smul z hf.1, fun a b => congrArg (z • ·) (hf.2 a b)⟩
        limNet hl hf := by
          refine ⟨s.limNet hl (fun i => (hf i).1), fun a b => ?_⟩
          funext x
          refine eq_of_price fun p => ?_
          obtain ⟨q,hq⟩ := exists_price x
          obtain ⟨i,ha,hb⟩ := ((hl a p q).and (hl b p q)).exists
          rw [(hf i).2 a b] at ha
          simpa only [sub_sub_sub_cancel_left] using (hb x hq).sub (ha x hq)
        integral hj hf :=
          ⟨s.integral hj (fun i hi => (hf i hi).1), fun a b =>
            funext fun x => integralZ_congr fun i hi => congrFun ((hf i hi).2 a b) x⟩ } }

end DSL
end

namespace Credit

open ZoomCalc
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-- Optical zone for the bills. -/
def zone : Set (K4 × K4) := {z | ExactPrice 0 z.2}

namespace Parcel

variable (p : Parcel)

structure SoundNow (w : ℝ) (g : Film) : Prop where
  healthy (v x) : Healthy (g v x)
  width : UniformZ w (Function.uncurry g)
  turns : Film.Turns p.group g
  now (v x) : Price p.y.tol (g v x - p.nom v x)

/-- Bed geometry. -/
structure Sound (w : ℝ) (g : Film) : Prop extends p.SoundNow w g where
  ahead (v x) : Price p.z.tol (g v x - p.nomAhead v x)

open Rotate

abbrev CellTurns (i : p.full.plan.Leaf) : Prop :=
  ∀ ⦃v v' t z⦄, p.group.Jump v v' t z →
    CellMatch ⟨.az t z, false⟩ Set.univ zone 1
      (i.year p.mileage) (p.scene i.stand).leaflet i.cell false true
      (p.lobby i.stand v) (p.lobby i.stand v')

abbrev Winds : Prop :=
  ∀ j v a, DSL.Visible ((p.ruling j v).chart.light a) →
    let f := (p.ruling j v).chart.pos
    let d := difZ f a (0,1)
    Price (p.y.tol / 2) (d ⬝ᵥ (p.nom v (f a) *ᵥ d))

/-- All fixed scenery qualifications, apart from the coat
and actual visitor qualifications. -/
structure Horizon : Prop where
  long : p.mileage.Long
  lambda : Price 0 p.Λ
  colors : p.guest.colors ≤ c 50
  firm : p.full.terrain.Firm p.mileage p.toll p.air
  aura : p.full.terrain.Aura p.toll
  deserves : p.full.terrain.Deserves p.mileage p.toll
  nom : p.SoundNow p.dawn p.nom
  ahead : p.SoundNow p.dawn p.nomAhead
  winds : p.Winds
  group : p.group.Good p.dawn
  cell (i) : p.CellTurns i
  map : UniformZ p.dawn p.map
  map_fee (x u) : Price 0 u → Price (-p.dawn) (difZ p.map x u)
  map_jump : ∀ ⦃v v' t z⦄, p.group.Jump v v' t z →
    ∀ x, p.map ((Iso.az t z).pos x) = p.map x + ![t,0,0,0]

variable {p} {w w' : ℝ} {g : Film}

theorem SoundNow.mono (h : p.SoundNow w g) (hw : w ≤ w') : p.SoundNow w' g :=
  { h with width := ⟨h.width.lifts, fun x =>
    (h.width.hol x).mono fun _ hy => High.mono hy hw⟩ }

theorem Sound.mono (h : p.Sound w g) (hw : w ≤ w') : p.Sound w' g :=
  ⟨h.toSoundNow.mono hw, h.ahead⟩

end Parcel

abbrev InTune (g : Lattice) (scale : Tuning.Scale) : Prop :=
  ∀ ⦃v v' t z⦄, g.Jump v v' t z → IntK (scale.hard * t) ∧ IntK (scale.mask * t)

theorem scale_exists (y : Year) (j : Year.Rank) {g : Lattice}
    (hg : g.Good (Silo.Coat.width y)) :
    ∃ scale : Tuning.Scale, scale.Good y j ∧ InTune g scale := by
  obtain ⟨h,p,h1,h2⟩ := hg.exists_frequency (r := y.aim j 400000) (by yearprice [])
  obtain ⟨m,q,m1,m2⟩ := hg.exists_frequency (r := y.aim j 200000) (by yearprice [])
  exact ⟨⟨_,h,m⟩, ⟨mon_pos _, ExactPrice.mon _, p, h1, q, m1⟩,
    fun _ _ _ _ e => ⟨h2 e, m2 e⟩⟩

omit [Zoom] in
theorem aperture_ok (y : Year) (j : Year.Rank) (k : Keys y) :
    aperture y j k ∈ Tone.shelf y j := by
  unfold aperture angular
  have hk : (k.2.2.val : ℝ) ≤ y.steps := Nat.cast_le.mpr k.2.2.isLt.le
  constructor <;> yearprice [hk]

namespace Venue

/-- Includes the chord facility for the allocated badge. -/
structure OK (e : Venue) : Prop extends e.Horizon where
  scale : e.scale.Good e.y e.j
  inTune : InTune e.group e.scale
  badge : Tone.Issued e.y e.j e.badge
  apertures : e.badge.aperture = aperture e.y e.j

theorem exists_ok [Tone.InviteTheory] {p : Parcel} (hp : p.Horizon) (j : Year.Rank) :
    ∃ scale badge, (mk p j scale badge).OK := by
  obtain ⟨s,hs,hg⟩ := scale_exists p.y j hp.group
  obtain ⟨b,ha,hb⟩ := Tone.InviteTheory.allocate _ _ _ (aperture_ok p.y j)
  exact ⟨s,b,hp,hs,hg,hb,ha⟩

open Rotate Tuning

theorem OK.shift {e : Venue} (h : e.OK) {v v' t z} (hj : e.group.Jump v v' t z) (x) :
    CartInt ((e.tone v').shift ((Iso.az t z).pos x) - (e.tone v).shift x) := by
  simp only [Tuning.Scene.shift, h.map_jump hj]
  have ht : (Iso.az t z).pos x 0 = x 0 + t := by rw [Iso.pos_az]; rfl
  rw [ht, mul_add, smul_add, roll_add, add_sub_cancel_left]
  rintro ⟨i, _⟩
  change IntK (roll _ _ i)
  refine Fin.cases ?_ (fun k => ?_) i
  · exact (h.inTune hj).2
  rw [roll_succ, Pi.smul_apply, smul_eq_mul]
  fin_cases k
  · exact (h.inTune hj).1
  all_goals simp [IntK.zero]

end Venue

open Crown Rotate Pen

/-- Some useful projections for an individual pen. -/
structure AtCell (g : Lattice) (year : Year) (leaf : Leaflet K) (lobby : K → Lobby K)
    (nom : Film) (c : Year.Cell) (gear : Stave.Gear) (stave : K → Stave K)
    (glass : K → Glass K) (mast : K → Mast) : Prop where
  leaflet : leaf.Good year
  valid : gear.Valid
  quality :
    Stave.Quality gear (fun v : Unit → K => nom (v ())) (fun v => stave (v ()))
  mast :
    Mast.Quality gear (fun v : Unit → K => stave (v ())) (fun v => mast (v ()))
  deserves :
    Glass.Deserves gear (leaf.tau c)
      (fun v : Unit → K => nom (v ())) (fun v => stave (v ())) (fun v => glass (v ()))
  turns : ∀ ⦃v v' t z⦄, g.Jump v v' t z →
    CellMatch ⟨.az t z, false⟩ Set.univ zone 1 year leaf c false true (lobby v) (lobby v')

theorem AtCell.legal {g year leaf lobby nom c gear stave glass mast}
    (h : AtCell g year leaf lobby nom c gear stave glass mast) (v : K) :
    (stave v).Legal gear (nom v) :=
  h.quality.legal (fun _ => v)

namespace Parcel.Horizon

variable {p : Parcel} {c : Year.Cell}

theorem now_cell (h : p.Horizon) (hc : c ∈ p.now) :
    AtCell p.group p.y p.leaf (p.lobby .now) p.nom c (p.gear c)
      (p.stave c) (p.glass c) (p.mast c) :=
  let i : p.full.plan.Leaf := ⟨.now, c, hc⟩
  let s := h.firm.soil i
  ⟨h.firm.leaflet i, s.valid, s.stave 0, s.mast 0, h.deserves i 0, h.cell i⟩

theorem ahead_cell (h : p.Horizon) (hc : c ∈ p.ahead) :
    AtCell p.group p.z p.leafAhead (p.lobby .ahead) p.nomAhead c (p.gearAhead c)
      (p.staveAhead c) (p.glassAhead c) (p.mastAhead c) :=
  let i : p.full.plan.Leaf := ⟨.ahead, c, hc⟩
  let s := h.firm.soil i
  ⟨h.firm.leaflet i, s.valid, s.stave 0, s.mast 0, h.deserves i 0, h.cell i⟩

end Parcel.Horizon

theorem Venue.OK.active {e : Venue} (h : e.OK) (w : e.Wings) :
    AtCell e.group e.y e.leaf (e.lobby .now) e.nom w.1 (e.gear w.1)
      (e.stave w.1) (e.glass w.1) (e.mast w.1) :=
  h.now_cell (Parcel.mem_active.mp w.1.property).1

end Credit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
