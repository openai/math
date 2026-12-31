module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BCreditBoard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Conditions
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice

/-!
# The correction planner: scales and angular bandwidth
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section
noncomputable section
section
namespace Credit

open ZoomCalc Counter Crown

variable [Request] [Design] [Forecast] [Zoom]

variable {p : Parcel} {l : Lease} {j : Year.Rank} {y : Year}

/-! ### Mileage -/

theorem Lease.Good.toll (h : l.Good y j) : (Toll.base y).Valid y l.u where
  charge_min := by dsimp only [Toll.base]; yearprice []
  charge_max := le_rfl
  η := rfl
  fee_nonneg := by dsimp only [Toll.base]; yearprice []
  fee_max := le_rfl
  cap := by dsimp only [Toll.base]; yearprice []
  start := le_trans (by dsimp only [Toll.base]; yearprice []) h.u_lo
  finish := by dsimp only [Toll.base]; yearprice [h.u_hi]

theorem Board.good (b : Board p) (hp : p.Horizon) (hl : l.Good p.y j) :
    b.plan.Good (b.meter l) := by
  cases b with
  | long => exact ⟨⟨Or.inr hp.long, hl.toll⟩, fun _ _ => hp.long, hp.colors⟩
  | short =>
    exact ⟨⟨Or.inl rfl, hl.toll⟩, fun ⟨_,h⟩ => (Finset.notMem_empty _ h).elim,
      Nat.zero_le _⟩

theorem Parcel.Horizon.x (h : p.Horizon) : p.z.x = p.y.f := h.long.2

theorem Board.min_meter (b : Board p) (hp : p.Horizon) (l : Lease) :
    p.y.x * c 154 ≤ (b.meter l).w := by
  cases b with
  | short => exact le_rfl
  | long =>
    change _ ≤ p.z.x * c 190
    yearprice [hp.x]

theorem Board.meter_w (b : Board p) (hp : p.Horizon) (l : Lease) (j : Year.Rank) (n) :
    p.y.aim j n ≤ (b.meter l).w :=
  le_trans (by yearprice []) (b.min_meter hp l)

theorem Board.meter_ow (b : Board p) (l : Lease) : (b.meter l).w ≤ (b.meter l).ow := by
  unfold Meter.w Meter.ow
  split <;> yearprice []

omit [Zoom] in
theorem aim_pen (y : Year) {c : Year.Cell} (h : c.rank ≤ j) (m n) :
    y.aim j m < y.pen c n := by
  refine y.page_lt ?_ _ _
  rcases lt_or_eq_of_le h with h | h
  · exact lt_trans (Year.aim_lt_guard _) ((Year.guard_lt_aim h).trans (Year.aim_lt_pen _))
  · rw [← h]
    exact Year.aim_lt_pen _

namespace Board.Plays

variable {b : Board p} (h : b.Plays j)
include h

theorem entry (hp : p.Horizon) (i : b.plan.Leaf) (n) :
    p.y.aim j n ≤ (i.key b.mileage).w 0 := by
  rcases i with ⟨_|_,c,hc⟩
  · cases b with
    | long =>
      change _ ≤ p.z.pen c 0
      yearprice [hp.x]
    | short => exact (Finset.notMem_empty _ hc).elim
  · exact (aim_pen _ (Parcel.mem_through.mp (h.now hc)).2 _ _).le

end Board.Plays

variable {e : Venue}

theorem Parcel.toll_small (p : Parcel) (j : Year.Rank) (n) :
    1000 * p.toll.charge ≤ p.y.aim j n := by
  change 1000 * p.y.charge ≤ _
  yearprice []

omit [Zoom] in
theorem tiny_pos (y : Year) : 0 < tiny y := by unfold tiny; yearprice []

namespace Lease

/-- Terminal spatial width. -/
abbrev width (y : Year) (l : Lease) : ℝ := l.S + tiny y

theorem le_width (y : Year) (l : Lease) : l.S ≤ l.width y :=
  le_add_of_nonneg_right (tiny_pos y).le

theorem Good.width_hi (hl : l.Good y j) : l.width y ≤ y.aim j 160000 := by
  unfold width tiny
  yearprice [hl.S_hi]

theorem Good.alpha_hi (hl : l.Good y j) : angular y j l.h ≤ y.aim j 10001 := by
  have hn : (l.h : ℝ) ≤ y.steps := Nat.cast_le.mpr hl.h
  unfold angular
  yearprice [hn]

end Lease

omit [Zoom] in
theorem angular_lo (y : Year) (j : Year.Rank) (n) : y.aim j 10000 ≤ angular y j n := by
  unfold angular
  yearprice []

theorem Venue.OK.aperture (h : e.OK) (l : Lease) (k : Keys e.y) (hk : k ∈ l.keys e.y) :
    e.badge.aperture k < angular e.y e.j l.h := by
  have hn : ((k.2.2.val + 1 : ℕ) : ℝ) ≤ l.h := Nat.cast_le.mpr hk
  rw [h.apertures]
  unfold Credit.aperture angular
  yearprice [hn]

/-! ### Spectator and tone geometry -/

section
omit [Request] [Design] [Forecast]

variable {A B R S : Type} [Sub A] [Prices A] [Arcs A] [Arcs B] [Reps A R] [Reps B S]
variable {r w : ℝ}

theorem wider {f : A → B} (h : UniformZ r f) (hle : r ≤ w) : UniformZ w f :=
  ⟨h.lifts, fun x => (h.hol x).mono fun _ hy => High.mono hy hle⟩

theorem spec {f : K × A → B} (h : UniformZ r f) :
    UniformZ r (fun z : (Unit → K) × A => f (z.1 (), z.2)) where
  lifts := h.lifts.comp ((LiftsOn.id.fst.apply ()).pair LiftsOn.id.snd) (Set.mapsTo_univ ..)
  hol z := (h.hol (z.1 (), z.2)).comp ((Hol.id.fst.apply ()).pair Hol.id.snd)
    fun _ hy => ((High.fst hy).apply ()).pair (High.snd hy)

theorem unspec {f : (Unit → K) × A → B} (h : UniformZ r f) :
    UniformZ r (fun z : K × A => f (fun _ => z.1,z.2)) where
  lifts := h.lifts.comp ((LiftsOn.pi fun _ => LiftsOn.id.fst).pair LiftsOn.id.snd)
    (Set.mapsTo_univ ..)
  hol z := (h.hol (fun _ => z.1,z.2)).comp ((hol_pi_iff.mpr fun _ => Hol.id.fst).pair Hol.id.snd)
    fun _ hy => (high_pi_iff.mpr fun _ => High.fst hy).pair (High.snd hy)

end

abbrev Venue.sceneUnit (e : Venue) : (Unit → K) → Tuning.Scene :=
  fun v => e.tone (v ())

theorem Venue.OK.suit (h : e.OK) : Tuning.Suit ⟨e.y,e.j⟩ e.sceneUnit :=
  let hle : e.dawn ≤ e.y.aim e.j 20 := by yearprice []
  { fixed := fun _ _ => rfl
    scale := fun _ => h.scale
    healthy := fun _ => h.nom.healthy _
    nom := wider (spec h.nom.width) hle
    map :=
      ⟨h.map.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..),
       fun z => (h.map.hol z.2).comp Hol.id.snd fun _ hy => (High.snd hy).mono hle⟩
    fee := fun z v hv => (h.map_fee _ _ hv.snd).mono (neg_le_neg hle) }

theorem Board.near_nom (b : Board e.toParcel) (he : e.OK)
    (i : b.plan.Leaf) (k : ℕ) (v x) :
    Price (e.y.aim e.j 20000)
      ((e.sceneUnit v).nom x - (b.terrain.soil i).base (k,v) x) := by
  rcases i with ⟨_|_,c,hc⟩
  · have h := (he.ahead.now (v ()) x).neg
    rw [neg_sub] at h
    exact h.mono (by yearprice [])
  · change Price _ (e.nom (v ()) x - e.nom (v ()) x)
    rw [sub_self]
    exact Price.zero

theorem Board.guest_glide (b : Board e.toParcel) (he : e.OK) (k i v) :
    Tuning.Glide ⟨e.y,e.j⟩ (e.sceneUnit v) (b.terrain.guest k i v).chart :=
  fun a ha => (he.winds _ _ _ ha).mono (by yearprice [])

theorem Board.OK.deserves {b : Board p} (hb : b.OK) (hp : p.Horizon) :
    b.terrain.Deserves b.mileage p.toll := by
  intro i k
  unfold Terrain.gear
  rw [hb.year]
  exact hp.deserves (hb.leaf i) k

/-! ### Angular qualification

We need to test on arcs whose momentum shifts are larger than the
allowed spacetime shifts. In return, momenta stay near the nominal
cone. This class of tests is stable under small perturbation, so
qualifying the generators also qualifies closure under differentiation.
-/

open Filter
open scoped Matrix
variable {w r : ℝ}

omit [Request] [Design] [Forecast] in
theorem wide_zone (hw : 0 ≤ w) : Avg.Wide w zone := by
  intro z hz z' h
  have hp : High 0 (z'.2-z.2) := (High.snd h).mono hw
  simpa only [add_sub_cancel] using! (ExactPrice.add hz hp)

theorem Parcel.ports (p : Parcel) {β ρ : Type} (hw : 0 ≤ w) :
    Ports (fun _ : Lucid.Panel β ρ => zone) p.toll.charge w :=
  have hc : 0 ≤ p.toll.charge := by change 0 ≤ p.y.charge; yearprice []
  ⟨fun _ _ hz => (ExactPrice.price hz).mono (neg_nonpos.mpr hc),
    fun _ _ hz => (ExactPrice.low hz).mono hc, fun _ => wide_zone hw⟩

namespace Venue

abbrev cone (e : Venue) (v : K) (z : K4 × K4) : K :=
  (e.tone v).quad z.1 z.2

theorem OK.cone_bound (h : e.OK) (v) {z} (hz : z ∈ zone) : Price 0 (e.cone v z) := by
  have hp := ExactPrice.price hz
  simpa only [add_zero] using! hp.dotZ ((h.nom.healthy v z.1).inv_price.mulVec hp)

theorem OK.cone_hol [ArcTheory] (h : e.OK) (v z) :
    Hol (e.cone v) (disc e.dawn z) :=
  have g : Hol (fun z => e.nom v z.1) (disc e.dawn z) :=
    (h.nom.width.hol (v,z.1)).comp ((Hol.const _).pair Hol.id.fst)
      fun _ hy => High.pair mem_disc_self (High.fst hy)
  have hd (x) : ExactPrice 0 (e.nom v x).det :=
    let hg := h.nom.healthy v x
    ⟨by simpa using hg.price.detZ, hg.det_low⟩
  Hol.id.snd.dotZ ((g.matrix_invZ (fun _ _ => hd _)).mulVecZ Hol.id.snd)

def Glint (e : Venue) (v : K) (z : K4 × K4) : Prop :=
  z ∈ zone ∧ Price (e.y.aim e.j 18000) (e.cone v z)

theorem OK.glint_shift [ArcTheory] (h : e.OK) {v z k} (hz : e.Glint v z)
    (hk : High (e.y.aim e.j 130000) k) : e.Glint v (z + k) := by
  have hz' := wide_zone (w := e.dawn) (by yearprice []) z hz.1
  have hs : High (e.y.aim e.j 130000) (z+k-z) := by rwa [add_sub_cancel_left]
  have hd : z+k ∈ disc e.dawn z := hs.mono (by yearprice [])
  have hp := (h.cone_hol v z).price_sub_disc (fun u hu => h.cone_bound _ (hz' hu))
    hd mem_disc_self hs.price
  exact ⟨hz' hd, by
    simpa using (hp.mono (show e.y.aim e.j 18000 ≤ _ from by yearprice [])).add hz.2⟩

/-- Sharp angular probe. -/
structure Probe (e : Venue) (w r : ℝ) (γ : K → K × (K4 × K4)) : Prop where
  arc : Arc γ
  v {t} : t ∈ delta → (γ t).1 ∈ disc w (γ 0).1
  x {t} : t ∈ delta → (γ t).2.1 ∈ disc w (γ 0).2.1
  mom {t} : t ∈ delta → (γ t).2.2 ∈ disc r (γ 0).2.2
  glint {t} : t ∈ delta → e.Glint (γ t).1 (γ t).2

variable {γ : K → K × (K4 × K4)}

theorem Probe.mono (h : e.Probe w r γ) {w' r'} (hw : w' ≤ w) (hr : r' ≤ r) :
    e.Probe w' r' γ :=
  ⟨h.arc, fun ht => High.mono (h.v ht) hw, fun ht => High.mono (h.x ht) hw,
    fun ht => High.mono (h.mom ht) hr, h.glint⟩

theorem Probe.shift [ArcTheory] (h : e.Probe w r γ) (he : e.OK)
    {k} (hk : High (e.y.aim e.j 130000) k) :
    e.Probe w r (fun t => ((γ t).1,(γ t).2 + k)) :=
  ⟨h.arc.fst.pair (h.arc.snd.add (Arc.const k)), h.v, fun ht => by
    change High _ (_ + k.1 - (_ + k.1)); rw [add_sub_add_right_eq_sub]; exact h.x ht,
    fun ht => by
      change High _ (_ + k.2 - (_ + k.2)); rw [add_sub_add_right_eq_sub]; exact h.mom ht,
    fun ht => he.glint_shift (h.glint ht) hk⟩

abbrev angularEntry (e : Venue) : ℝ := e.y.aim e.j 130000
abbrev angularTip (e : Venue) (l : Lease) : ℝ := angular e.y e.j l.h

abbrev Test (e : Venue) (l : Lease) := e.Probe e.angularEntry (e.angularTip l)

open Lucid

/-- The tone engine can use factors satisfying the broad and
sharp tests, jointly in all variables. -/
abbrev Flare (e : Venue) (l : Lease) : (Screen Unit → KC) → Prop :=
  Tuning.KeyLight ⟨e.y,e.j⟩ e.sceneUnit (e.angularTip l)

def flares (e : Venue) (l : Lease) : Factors ℕ Unit :=
  (fun f (v : Parcel.Case) z => f (v.2,z)) '' {f | e.Flare l f}

/-- We use all lens factors, and the tone factors. Visitor
factors are allowed via the latter: inexpensive factors.
We use even the lens factors from the larger layout throughout. -/
def factors (e : Venue) (l : Lease) : Factors ℕ Unit :=
  e.full.terrain.offers ∪ e.flares l

abbrev ether (e : Venue) (l : Lease) : Ether ℕ Unit :=
  Pool.ether (e.factors l)

theorem factor {f} (hf : e.Flare l f) : e.ether l (fun _ => f) :=
  Pool.seed (show _ ∈ e.factors l from Or.inr ⟨f,hf,rfl⟩)

theorem vapor {f} (hf : UniformZ (1000 * e.toll.charge) f) :
    e.ether l (fun _ => f) := by
  refine factor ⟨wider hf (e.toll_small ..), ?_⟩
  intro γ h hv hx hm _ _
  refine hf.hol (γ 0) h fun t ht =>
    High.pair (High.mono (hv t ht) (e.toll_small ..))
      (High.pair (High.mono (hx t ht) (e.toll_small ..)) (High.mono (hm t ht) ?_))
  exact (e.toll_small ..).trans (angular_lo ..)

abbrev zones : Lucid.Panel ℕ Unit → Avg.Port := fun _ => zone

theorem OK.offers (h : e.OK) (n) :
    Qualified zones (e.y.aim e.j n) e.full.terrain.offers :=
  h.deserves.qualified (e.ports (by yearprice [])) (e.toll_small ..)

theorem OK.qualified (h : e.OK) (l : Lease) :
    Qualified zones e.angularEntry (e.factors l) := by
  refine (h.offers _).union ⟨⟨e.angularEntry, ?_⟩, ?_⟩
  · rintro _ ⟨f,hf,rfl⟩ _
    exact (show e.Flare l f from hf).global_width
  · rintro _ ⟨f,hf,rfl⟩ v z _
    exact (show e.Flare l f from hf).global_width.hol _

theorem ether_fixed {f} (hf : e.ether l f) (i j : ℕ) : f i = f j := by
  funext z
  have h := Pool.agree hf (a := (i,z.1)) (b := (j,z.1)) (z := z.2) (by
    rintro _ ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,_,rfl⟩) <;> exact EventuallyEq.rfl)
  obtain ⟨_,ha⟩ := h
  exact ha mem_disc_self

abbrev screen (z : K × (K4 × K4)) : Screen Unit := (fun _ => z.1,z.2)

theorem Test.factors (h : e.Test l γ) (he : e.OK) {f} (hf : f ∈ e.factors l) :
    Arc (fun t => f (Parcel.point (γ t).1) (γ t).2) := by
  have hs : Arc (fun t => screen (γ t)) :=
    Arc.pair (fun _ => h.arc.fst) h.arc.snd
  rcases hf with hf|⟨g,hg,rfl⟩
  · exact (he.offers 10000).broad f hf (Parcel.point (γ 0).1) (γ 0).2
      (h.glint zero_mem_delta).1 hs fun _ ht =>
        have hle : e.y.aim e.j 10000 ≤ e.angularEntry := by yearprice []
        High.pair (high_pi_iff.mpr fun _ => High.mono (h.v ht) hle)
          (High.pair (High.mono (h.x ht) hle) (High.mono (h.mom ht) (angular_lo ..)))
  · exact (show e.Flare l g from hg).along _ hs
      (fun _ ht => high_pi_iff.mpr fun _ => h.v ht) (fun _ => h.x) (fun _ => h.mom)
      (fun _ ht => (h.glint ht).1) (fun _ ht => (h.glint ht).2)

theorem Test.ether [ArcTheory] (h : e.Test l γ) (he : e.OK) {f} (hf : e.ether l f) :
    Arc (fun t => f 0 (screen (γ t))) := by
  refine Pool.arc hf (b := fun t => Parcel.point (γ t).1) (z := fun t => (γ t).2)
    h.arc.snd.snd ?_ ?_
  · intro g hg v z
    obtain ⟨w,hw⟩ := (he.qualified l).width
    exact ⟨w,
      ((hw g hg v.1).hol (v.2,z)).comp ((Hol.const _).pair Hol.id)
        fun _ hy => High.pair mem_disc_self hy⟩
  · intro g hg
    refine ⟨e.angularEntry, fun k hk => Test.factors (h.shift he ?_) he hg⟩
    change High _ (k-0) at hk
    rwa [sub_zero] at hk

end Venue

theorem Board.OK.offers {b : Board p} (hb : b.OK) :
    b.terrain.offers ⊆ p.full.terrain.offers := by
  rintro _ (⟨⟨i,j⟩,rfl⟩ | ⟨⟨i,j⟩,rfl⟩)
  · exact .inl ⟨⟨hb.leaf i,j⟩,rfl⟩
  · exact .inr ⟨⟨hb.leaf i,j⟩,rfl⟩

theorem Board.Plays.aperture [ArcTheory] [TransferTheory] [FilterTheory]
    {b : Board e.toParcel} (hb : b.Plays e.j) (he : e.OK) (l : Lease) :
    Aperture b.terrain (b.meter l) Venue.zones e.angularEntry (e.ether l) where
  deserves := hb.ok.deserves he.toHorizon
  charge := e.toll_small ..
  budget := b.meter_w he.toHorizon ..
  entry i := hb.entry he.toHorizon i _
  ports := e.ports (by yearprice [])
  bandwidth := (he.qualified l).bandwidth
  takes _ hf := Pool.seed (Or.inl (hb.ok.offers hf))

end Credit
end

/-! ### Through the last pen: tone-charge selection and wages

Transfer lemmas for the thermal grammar just before tile averaging,
when this pen is immediately followed by the tone. This is used with
the short trial layout. -/

section
namespace Tuning.Song

open ZoomCalc

variable [Zoom]

/-- The song criterion is determined by homogeneous two-point laws.
In particular one can transfer it through a scalar grammar (or angular
tensor) controlled by tests of the form “value here equals this scalar
times value there”. -/
theorem transfer {ι : Type} {b : Badge ι} (hd : b.Disjoint) {s keys air tone x} {F : Clock Key → KC}
    (h : ∀ X Y k, (∀ g, Song s b keys air tone x g → g X = k * g Y) → F X = k * F Y) :
    Song s b keys air tone x F where
  morph t := by
    by_cases e : ∃ j, Paid s b keys tone x t j
    · obtain ⟨j,hj⟩ := e
      refine Or.inr ⟨j,hj,fun y => h _ _ _ fun g hg => ?_⟩
      rcases hg.morph t with z | ⟨j',hj',h'⟩
      · have hz r : g (roll t r) = 0 := congrFun z r
        rw [hz,hz,mul_zero]
      · rw [hj.unique hd hj']
        exact h' y
    · refine Or.inl (funext fun y => ?_)
      simpa using h (roll t y) 0 0 (fun g hg => by
        rcases hg.morph t with z | ⟨j,hj,_⟩
        · rw [zero_mul]; exact congrFun z y
        · exact (e ⟨j,hj⟩).elim)
  mute hx X := by simpa using h X 0 1 (fun g hg => by rw [one_mul]; exact hg.mute hx X)

end Tuning.Song
end

namespace Tuning.Film

open ZoomCalc DSL

variable [Zoom] {t : Tune} {β ρ : Type} {P : Sheet β t.key ρ → Prop}

section
variable [Finite ρ] [HullTheory]
open Hull

private theorem through_hull {Y} (h : Hull P Y)
    (b : β) (z z' : Site t.key ρ) (k : KC)
    (hp : ∀ C, P C → C b z = k * C b z') :
    Y b z = k * Y b z' := by
  let atSite (x) (f : Sheet β t.key ρ) : Unit → K → KC := fun _ _ => f b x
  have n (x) : IsNormal (atSite x) :=
    normal_pull (fun _ => b) (fun _ => LiftsOn.const x)
  have g : Good (fun _ : Unit => fun _ : K => k) := fun _ => LiftsOn.const _
  have a := h.elim (stable_good.comap_eq (n z) ((n z').then (normal_mul g)))
    fun C hC hgood => ⟨hgood, funext fun _ => funext fun _ => hp C hC⟩
  exact congrFun (congrFun a.2 ()) 0

theorem thermal_pair {S : Tile.Scene β ρ} {p : t.Seat .pen} {L Y}
    (h : S.thermal p L P Y)
    (b : β) (z : Stage ρ) (k : KC) {θ θ' : Clocks t.key}
    (ht : θ p.tile = θ' p.tile)
    (hp : ∀ C, P C → C b (θ,z) = k * C b (θ',z)) :
    Y b (θ,z) = k * Y b (θ',z) := by
  refine through_hull h b (θ,z) (θ',z) k ?_
  rintro _ (h | ⟨j,C,_,hC,_,rfl⟩)
  · exact hp _ h
  · simp only [Pi.mul_apply, Tile.Scene.carrier, ht]
    rw [hp C hC, mul_assoc]

end

variable [Request] [Design] [Forecast] {σ ι : Type}
variable {c : Film t σ β ρ ι} {n : MI σ}
variable {S : Tile.Scene β ρ} {p : t.Seat .pen} {L : ℝ} {Y : Sheet β t.key ρ}
variable {G : Ground β ρ → Prop}

theorem tile_ne_note (p : t.Seat .pen) (c : Film t σ β ρ ι) : p.tile ≠ c.note :=
  fun h =>
    have hh : Voice.pen = Voice.tone := congrArg (fun n => n.packet.voice) h
    by cases hh

/-- A thermal field still obeys the tone selection law at each point. -/
theorem thermal_song [Finite ρ] [HullTheory] (h : S.thermal p L P Y)
    (hd : c.badge.Disjoint)
    (hp : ∀ C, P C → c.Mood n G C)
    (b : β) (z : Stage ρ) (θ : Clock Key → Clocks t.key)
    (ht : ∀ X X', θ X p.tile = θ X' p.tile)
    (hx : ∀ X, θ X c.note + c.shift z = X) :
    Song (c.scene z.1) c.badge c.keys (c.air (b,z.1)) (c.charge n) z.2
      (fun X => Y b (θ X,z)) := by
  refine Song.transfer hd fun X X' k hk => thermal_pair h b z k (ht X X') ?_
  intro C hC
  have hm := hp C hC
  rw [hm.pair, hm.pair b (θ X'), hx, hx]
  exact hk _ (hm.play b z).song

theorem thermal_congr [Finite ρ] [HullTheory] (h : S.thermal p L P Y)
    (hp : ∀ C, P C → c.Mood n G C)
    (b : β) (z : Stage ρ) {θ θ' : Clocks t.key}
    (ht : θ p.tile = θ' p.tile) (hx : θ c.note = θ' c.note) :
    Y b (θ,z) = Y b (θ',z) := by
  simpa using thermal_pair h b z 1 ht (fun C hC => by
    have hm := hp C hC
    rw [one_mul, hm.pair, hm.pair b θ', hx])

theorem Mood.arc [ArcTheory] (h : c.Mood n G Y) {b : β} {w : ℝ}
    (hg : ∀ g, G g → UniformZ w (g b))
    (γ : K → Site t.key ρ)
    (ha : Arc (fun t => (γ t).2)) (hx : Arc (c.total ∘ γ))
    (hw : ∀ t ∈ delta, (γ t).2 ∈ disc w (γ 0).2)
    (hd : ∀ t ∈ delta, c.total (γ t) ∈ disc (c.page.s 135000) (c.total (γ 0))) :
    Arc (fun t => Y b (γ t)) := by
  simp_rw [h.value b]
  have hh := h.hol b (fun _ hh => (hg _ hh).hol (γ 0).2) (c.total (γ 0))
  have A := hh (hx.pair ha) fun t ht => ⟨hd t ht, hw t ht⟩
  exact A

/-- Probe from a pen pose through tile and tone.
The spatial width is `w`, the (cheaper) pose-offset width is `u`.
The tone-clock hypothesis is in demodulated coordinates. We do not
need to assume arc properties on arbitrary irrelevant clocks. -/
structure PoseArc (c : Film t σ β ρ ι)
    (p : t.Seat .pen) (light : (ρ → K) → Coord K → K)
    (hitPos : (ρ → K) → K → Coord K → K4)
    (tileDial : (ρ → K) → K → Coord K → K)
    (w u r : ℝ)
    (γ : K → Site t.key ρ) (z : K → K) (a : K → Coord K) : Prop where
  pos : Arc (fun t => (γ t).2)
  fee : ∀ t ∈ delta, (γ t).2 ∈ disc w (γ 0).2
  tone : Arc (c.total ∘ γ)
  tone_fee : ∀ t ∈ delta,
    c.total (γ t) ∈ disc (c.page.s 135000) (c.total (γ 0))
  pose : Arc a
  offset : Arc z
  pose_fee : ∀ t ∈ delta, a t ∈ disc r (a 0)
  offset_fee : ∀ t ∈ delta, z t ∈ disc u (z 0)
  bright : ∀ t ∈ delta, Stave.Bright (light (γ t).2.1 (a t))
  hit (t : K) : (γ t).2.2 = hitPos (γ t).2.1 (z t) (a t)
  tile (t : K) : (γ t).1 p.tile =
    (fun _ => tileDial (γ t).2.1 (z t) (a t))

abbrev Pose (c : Film t σ β ρ ι) (p : t.Seat .pen) (family : (ρ → K) → Stave K)
    (side : Bool) :=
  c.PoseArc p (fun v => ((family v).wing side).chart.light)
    (fun v => ((family v).wing side).hit)
    (fun v z a => Wing.sign side * (z - ((family v).wing side).theta a.1))

theorem thermal_arc [Finite ρ] [ArcTheory] [HullTheory]
    {entry w u r : ℝ} {b : β} (hf : S.Frame p entry L P)
    (h : S.thermal p L P Y)
    (hp : ∀ C, P C → c.Mood n G C)
    (hg : ∀ g, G g → UniformZ w (g b))
    (hs : UniformZ w c.shift)
    (hu : L + S.gear.offset ≤ u) (hr : 4 * S.gear.b ≤ r) (hw : r ≤ w)
    {γ z a side}
    (hq : c.Pose p (S.stave b) side w u r γ z a) :
    Arc (fun t => Y b (γ t)) := by
  let θ : K → Clocks t.key := fun t => Pi.single c.note ((γ t).1 c.note)
  have hx : Arc (fun t => (γ t).1 c.note) := by
    simpa only [Function.comp_apply, total, add_sub_cancel_right] using
      hq.tone.sub (hs.hol _ hq.pos hq.fee)
  have hθ : Arc θ := by
    intro k
    by_cases hk : k = c.note
    · subst k
      simpa only [θ, Pi.single_eq_same] using hx
    · simpa only [θ, Pi.single_eq_of_ne hk] using Arc.const _
  let lift t := S.place p side b (θ t) (γ t).2.1 (z t) (a t)
  have hl t : (lift t).2 = (γ t).2 := Prod.ext rfl (hq.hit t).symm
  have ha t : (lift t).1 c.note = (γ t).1 c.note := by
    simp only [lift, Tile.Scene.place, Function.update_of_ne (tile_ne_note p c).symm,
      θ, Pi.single_eq_same]
  have ht t : (lift t).1 p.tile = (γ t).1 p.tile := by
    simp only [lift, Tile.Scene.place, Function.update_self]
    exact (hq.tile t).symm
  have base (C) (hC : P C) : Arc (fun t => C b (lift t)) := by
    have hm := hp C hC
    refine (hm.arc hg γ hq.pos hq.tone hq.fee hq.tone_fee).congr fun t _ => ?_
    change C b (γ t) = _
    rw [hm.value b (γ t), hm.value b (lift t)]
    unfold total
    rw [ha, hl]
  have target : Arc (fun t => Y b (lift t)) :=
    hf.lease hq.pos.fst hθ hq.offset hq.pose hq.bright
      (fun t ht => High.mono (hq.offset_fee t ht) hu)
      (fun t ht => High.pair ((High.fst (hq.fee t ht)).mono (hr.trans hw))
        (High.mono (hq.pose_fee t ht) hr))
      base Y h
  refine target.congr fun t _ => ?_
  change Y b ((lift t).1,(lift t).2) = Y b ((γ t).1,(γ t).2)
  rw [hl]
  exact thermal_congr h hp b _ (ht t) (ha t)

end Tuning.Film

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
