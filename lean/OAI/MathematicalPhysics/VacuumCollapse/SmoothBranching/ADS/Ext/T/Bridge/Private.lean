module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Schedules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Silver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Gear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BeltGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Cargo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma.PatchPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.SolverBelt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# The private campaign

First application of the engine setting (ADS `tglide`).
All four private gliders are in **one** feedback problem,
equipped with the common torus solver and private collars.
We make the deck, prove its geometry, and extract conclusions from
successful bridging (the application itself is in a later file,
for the requisite nominal-cap estimate).

* `Rings.Yard`: the geometry, including provision for hiding
  disk sources inside a terminal region
* `Rings.deck`, `Rings.qualified`
* `Rings.Ledger`: success; we have the two exact solutions, one
  yielding the hidden disk source, one for actual activity
* `Turn`: connecting ring calculations to actual coordinates
* `Rings.fire`, `Rings.gear`: actual activity
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
section

open ZoomCalc Ell J.Anchor Glide Stage Ultra

lemma empty_support {α β : Type} [Zero β] (s : Set α) :
    Function.support (0 : α → β) ⊆ s :=
  fun _ h => (h rfl).elim

lemma div_zero [Zoom] [Cal.ZoomTheory] (g : KFieldM) :
    EE.Spot.divDen g 0 = 0 := funext (EE.Spot.divDen_linear g).zero

lemma terminal_empty : Terminal ∅ := by
  constructor
  · constructor <;> simp [Set.MapsTo]
  · simp
  · simp

variable [Request] [Design] [Forecast] [Block]

/-! ## From pitch to depth

The engine uses necks around the junction pitch, regardless of
whether it agrees exactly with the naked annulus center.
Here we quantify localization relative to the annulus (clipped) level.
-/

/-- Effective separation after feedback. -/
def fence : Lane → ℝ
  | .main => s 579.6
  | .disk _ => s 472

section
variable [Ridge] [Loop] {l : Lane} {n : Naked} (g : n.Good l)
include g

lemma level (x) : n.ann.level x = n.spine.a * phase n x := by
  unfold Ann.level Ann.x
  rw [g.pdag]

lemma across {t : K} (p : Price (fence l) t) {x : KV 4} :
    (mon (endpoint l) ≤ n.spine.pitch x - n.spot.pJ → t < n.ann.level x) ∧
    (n.spine.pitch x - n.spot.pJ ≤ -mon (endpoint l) → n.ann.level x < t) := by
  have a := g.regular.a
  have h : High (endpoint l) (t/n.spine.a - (n.spot.pJ - n.spine.p₀)) :=
    ((p.div (pos_low a)).high (by cases l <;> unfold endpoint fence <;> bridge_budget [])).sub
      (g.pJ_price.high (by cases l <;> unfold endpoint <;> bridge_budget []))
  obtain ⟨lo, hi⟩ := abs_lt.mp h.abs_lt_mon
  rw [level g, phase, mul_comm]
  exact ⟨fun u => (div_lt_iff₀ a.pos).mp (by karith [hi, u]),
    fun u => (lt_div_iff₀ a.pos).mp (by karith [lo, u])⟩

end

omit [Forecast] in
lemma fence_price :
    Price (s 472) (1.05 * edge) := by
  have a : Price 0 (1.05:K) := by
    convert Price.real 1.05 using 1; norm_num [map_ofNat]
  exact (a.mul (Price.mon _)).mono (zero_add _).ge

namespace Rings

variable [Ridge] [Loop] [DiskBase] [BareDisk]

abbrev berth (i) := room (.disk i) (BareDisk.naked i)
abbrev wall : Set (KV 4) := RawVac.shore ∪ RawVac.rings

/-- The gliders are separate; there is a good pit to hide in. -/
class Yard where
  D : Hy (Set (V 4))
  pit : Pit D
  sep {i j} : i ≠ j → Disjoint (berth i) (berth j)
  fort (i) : Disjoint (berth i) wall
  belt : wall ⊆ kBelt
  capture : RawVac.rings ⊆ hull D

variable [Gold] [Tuned] [Radii.Spec] [RawFamily]

def flock (X : Shot) : RawVac.Flock :=
  RawFamily.solve Tuned.θ X.S X.H

variable [Bell]

def deck : Deck Center where
  b := budget (.disk 0)
  tax := s 476
  lam := 0
  rack i := rack (.disk i) (BareDisk.naked i)
  pit := ∅
  fort := wall
  sd := 0
  veil := 0
  core X := (flock X).core
  frame X i := Round.cog i ((flock X).detune i)

open EE.Spot
variable {w p : ℝ} {X Y : Shot}

lemma void {x} : x ∉ hull deck.pit :=
  fun ⟨_, _, e⟩ => e.exists.choose_spec

lemma zero_d (x : deck.Valid w X) : X.D = 0 :=
  funext fun _ => not_ne_iff.mp fun h => void (x.pit_sub h)

lemma zero_lam (x : deck.Valid w X) : X.lam = 0 :=
  x.lam.elim id id

lemma gauge (X) : deck.gauge X = X.H :=
  zero_add _

lemma total (x : deck.Valid w X) : deck.total X = (flock X).core + X.S := by
  rw [Deck.total, zero_d x, add_zero]
  rfl

section
variable [KRespond]

lemma frozen (x : deck.Valid w X) (f : RawVac.Flock) :
    deck.frozen f.core X = f.soft X.S X.H := by
  rw [Deck.frozen, zero_d x, add_zero, zero_lam x, gauge]
  rfl

lemma field (x : deck.Valid w X) : deck.field X = (flock X).soft X.S X.H :=
  frozen x _

end

lemma ice_eq [KRespond] (x : deck.Valid w X) (e : X.H = 0) :
    deck.field X = ice (deck.total X) 0 := by
  rw [Deck.field, Deck.frozen, gauge, e, zero_lam x]
  rfl

lemma fee : deck.b.fee = (s 471 : ℝ) := rfl

lemma end_room : deck.endWidth ≤ s 473 := by
  change endpoint (.disk 0) ≤ _
  unfold endpoint; bridge_budget []

lemma finish : deck.Allows deck.endWidth := by
  refine ⟨?_, le_rfl⟩
  change (s 471 : ℝ) ≤ endpoint (.disk 0)
  unfold endpoint; bridge_budget []

lemma not_neck [Yard] {x} (hx : x ∈ wall) : x ∉ deck.neck := by
  rintro ⟨i, h⟩
  exact Set.disjoint_left.mp (Yard.fort i)
    ((Price.of_mon h).high (show (s 471 : ℝ)/10 < (s 471 : ℝ) by price [])) hx

lemma start_valid : deck.Valid deck.b.fee deck.start :=
  ⟨⟨le_rfl, finish.1⟩, .zero, .zero, .zero, .inl rfl, empty_support _, empty_support _, empty_support _,
    .zero, show Price _ (deck.sd-deck.sd) by rw [sub_self]; exact .zero, .zero⟩

lemma start_field [KRespond] : deck.field deck.start = Round.naked Tuned.θ :=
  field start_valid

lemma navigable : deck.Navigable :=
  deck.navigable (fun i => ⟨_, _, BareDisk.good i, rfl⟩)

/-- The retained private pair. -/
class Ledger [KRespond] [Oracle] where
  quiet : Shot
  active : Shot
  reached : deck.Bridged quiet active

class Checkpoint [KRespond] [Oracle] [Ledger] [Hidden] : Prop where
  sd0 : Hidden.Sd0 = deck.total deck.start
  sd1 : Hidden.Sd1 = deck.total Ledger.quiet
  zero : Hidden.H = 0

lemma pos_pit [Yard] : deck.shell .pos deck.endWidth ⊆ hull Yard.D := by
  rintro x ⟨i, -, m, h⟩
  rw [abs_of_nonneg h] at m
  exact Yard.pit.inner i ((across (BareDisk.good i) fence_price).1 m).le

variable [Forecast.Ready]

lemma shockwave : (s 550 : ℝ) ≤ 0.001*deck.E := by
  change _ ≤ 0.001*(budget (.disk 0)).E
  bridge_budget []

variable [Yard]

lemma valid (x : deck.Valid w X) :
    RawVac.Valid w Tuned.θ X.S X.H :=
  have hi : (s 510 : ℝ) ≤ 1.77*deck.E := by price [shockwave]
  ⟨x.width.1,
    x.width.2.trans (end_room.trans (by price [])), by
      simpa using mem_disc.mp Tuned.tuned,
    x.seam, x.gauge,
    (x.seam_price.mono hi).apply, (x.gauge_price.mono hi).apply,
    fun _ h => not_ne_iff.mp fun z => not_neck (.inl h) (x.seam_sub z),
    fun _ h => not_ne_iff.mp fun z => not_neck (.inl h) (x.gauge_sub z)⟩

variable [KRespond] [RawVac.Theory]

lemma quality (x : deck.Valid w X) : RawVac.Quality (flock X) w Tuned.θ X.S X.H :=
  RawVac.Theory.quality (valid x)

lemma save (x : deck.Done w X) : RawVac.Recovery (flock X) X.S X.H :=
  RawVac.Theory.recovery (valid x.toValid) (by
    unfold RawVac.Conserving
    change Set.EqOn (divDen ((flock X).soft X.S X.H) X.S) 0 kBelt
    rw [← field x.toValid, x.seam_div]; exact fun _ _ => rfl)

lemma core (x : deck.Done w X) : Set.EqOn (divDen (deck.field X) (deck.core X)) 0 kBelt := by
  rw [field x.toValid]; exact (save x).core

lemma edit (x : deck.Valid w X) (y : deck.Valid w Y)
    (e : Set.EqOn (deck.frozen (deck.core X) Y) (deck.field X) deck.fort) :
    flock Y = flock X :=
  RawVac.Theory.edit (valid x) (valid y)
    ((frozen y (flock X)) ▸ (field x) ▸ e.mono Set.subset_union_left)

lemma close (x : deck.Valid w X) (y : deck.Valid w Y)
    (t : KY hZ p (X.S-Y.S)) (h : Price p (X.H-Y.H)) :
    RawVac.Close (p-deck.tax) (flock X) (flock Y) := by
  have hs := y_price t (x.seam.sub y.seam).support
  have v : Price (p - 0.45*hVal) (X.H-Y.H) := h.mono (by karith [hVal_pos])
  have c := RawVac.Theory.lip (valid x) (valid y) hs.apply v.apply
  have b : p-deck.tax ≤ p - 0.45*hVal - s 475 := by
    change p - s 476 ≤ _
    price []
  exact ⟨fun _ => (c.core _).mono b, fun _ _ _ => (c.hard _ _ _).mono b,
    fun _ => (c.detune _).mono b⟩

variable [AxK.Theory]

lemma close_start (x : deck.Valid w X) :
    RawVac.Close (1.77*deck.E - deck.tax) (flock X) (flock deck.start) :=
  close x (start_valid.weaken x.width.1 x.width.2)
    (show KY hZ _ (X.S-0) by rw [sub_zero]; exact price_y x.seam_price)
    (show Price _ (X.H-0) by rw [sub_zero]; exact x.gauge_price)

lemma jump (x : deck.Valid w X) :
    Price diskBill (deck.total X - deck.total deck.start) := by
  rw [total x, total start_valid]
  have h : diskBill = 1.722*deck.E := budget_charge ..
  have c : Price diskBill ((flock X).core - (flock deck.start).core) :=
    (price_pi_iff.mpr (close_start x).core).mono
      (by
        change diskBill ≤ 1.77*deck.E-s 476
        price [h, shockwave])

  rw [add_sub_add_comm]
  exact c.add (show Price _ (X.S-0) by
    rw [sub_zero]; exact x.seam_price.mono (by karith [h, deck.b.E_pos]))

variable [Cal.ZoomTheory] [Round.Lock] [Ridge.Valid]

lemma qualified : deck.Qualified where
  budget := budget_good _
  tax := show 0 ≤ (s 476 : ℝ) by price []
  cheap := (show (s 476 : ℝ) ≤ s 550 by price []).trans shockwave
  lam := .zero
  par _ := rfl
  valid i := rack_valid _ (BareDisk.good i)
  fee _ := rack_fee _ _
  zero _ := rfl
  ann i := room_ann (l := .disk i) (BareDisk.good i)
  tube i := room_tube (l := .disk i) (BareDisk.good i)
  pitch_sep := Yard.sep
  pit_sep _ := Set.disjoint_left.mpr fun _ _ => void
  fort_sep := Yard.fort
  wall := Yard.belt
  start := ⟨start_valid, div_zero _, div_zero _⟩
  terminal := Filter.Eventually.of_forall fun _ => terminal_empty
  initial := .zero
  veil := .zero
  hidden := empty_support _
  gauge := .zero
  aligned i := by
    have h : deck.view deck.start i = (BareDisk.naked i).ann.gCart := by
      rw [Deck.view, start_field, BareDisk.gCart, Round.Lock.disk]; rfl
    exact fun _ _ => congrFun h _
  mild i := Round.cog_mild i ((quality start_valid).detune i)
  source x := Deck.widen_m (quality x).source
    ((show rVal + 2 * τVal ≤ (s 471 : ℝ) by price []).trans x.width.1)
  inside x := (quality x).support.trans Set.subset_union_right
  size x := (quality x).core.mono (by price [])
  recovers := core
  lip x y t _ h _ :=
    have c := close x y t h
    ⟨price_y (price_pi_iff.mpr c.core), fun i =>
      (Round.cog_lip i ((quality x).detune i) ((quality y).detune i) (c.detune i)).mono
        (by karith [hVal_pos])⟩
  edit x y e :=
    have c := edit x y e
    ⟨congrArg RawVac.Flock.core c,
      congrArg (fun z : RawVac.Flock => fun i => Round.cog i (z.detune i)) c⟩

lemma gem {r} (x : deck.Done w X) (e : X.H = 0)
    (t : 3*hVal ≤ r) (seam : KSourceM r X.S)
    (pit : Function.support X.S ⊆ hull Yard.D) :
    Gem Yard.D r (deck.total X) 0 := by
  have q := quality x.toValid
  have c := Deck.widen_m q.source ((show rVal + 2*τVal ≤ 3*hVal by price []).trans t)
  have b := beam ((show hVal ≤ 3*hVal by price []).trans t)
  have src : KSourceM r (deck.total X) := (total x.toValid).symm ▸ c.add seam
  have y : KY hZ (0.45*hVal - s 340) (deck.total X) := by
    rw [total x.toValid]
    exact (q.core.mono (by price [])).add
      (price_y (x.seam_price.mono (by price [shockwave])))
  have p : 0 < 0.45*hVal - s 340 := by price []
  refine ⟨⟨b, src, .zero, .zero, ⟨_, p, y⟩, _, p, .zero⟩, ?_, ?_, empty_support _,
    (y_price y src.support).mono (by karith), .zero, y⟩
  · rw [← ice_eq x.toValid e]
    exact Deck.global_div src (qualified.conserves x)
  · rw [total x.toValid]
    exact (Function.support_add ..).trans
      (Set.union_subset (q.support.trans Yard.capture) pit)

lemma gem0 : Gem Yard.D (3*hVal) (deck.total deck.start) 0 :=
  gem qualified.start rfl le_rfl .zero (empty_support _)

variable [Oracle] [Ledger]

lemma gem1 : Gem Yard.D (s 473) (deck.total Ledger.quiet) 0 :=
  have x := Ledger.reached.neg
  gem x Ledger.reached.empty (by price []) (Deck.widen_m x.seam end_room)
    (Ledger.reached.pos_support.trans pos_pit)

variable [Round.Concord]

@[instance_reducible]
def putHidden : Hidden where
  D := Yard.D
  Sd0 := deck.total deck.start
  Sd1 := deck.total Ledger.quiet
  H := 0
  pit := Yard.pit
  gem0 := gem0
  gem1 := gem1
  jump_s := jump Ledger.reached.neg.toValid
  jump_h := .zero
  zero := by
    rw [← ice_eq start_valid rfl, start_field, Round.Concord.gold]
    exact fun _ _ => rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Rings.putHidden
attribute [local instance] putHidden

theorem savePoint : Checkpoint := ⟨rfl, rfl, rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Rings.savePoint

end Rings
end

/-!
## Stations are separate; disk cover for the rings

We locate collars relative to the travel of the bridge and coarser
geometric regions. In particular the private gliders are
horizontally separated; collars stay out of the tiny ring cores.
-/

section

open ZoomCalc Ell J.Anchor Glide Stage
open ZoomCalc.Cart Ultra

private lemma terminal_terminus {S} (g : Region S) : Terminal (Canals.terminus S) := by
  have fill (x) (hx : x ∈ Canals.terminus S) (y) (e : Ax.srad y = Ax.srad x)
      (h : |y 3| ≤ |x 3|) : y ∈ Canals.terminus S :=
    ⟨h.trans hx.1, fun _ r l => hx.2 _ (r.trans e) (l.trans h)⟩
  exact ⟨⟨fun _ h => g.radial _ (h.2 _ rfl le_rfl),
    fun _ _ h => fill _ h _ (Ax.srad_shiftT ..) le_rfl,
    fun _ _ h => fill _ h _ (Ax.srad_rot ..) le_rfl,
    fun _ h => fill _ h _ (Ax.srad_rev _) (abs_neg _).le⟩, fun _ h => h.1, fill⟩

section
variable [Zoom]

lemma length_sq (z : KV 2) : length2 z ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [length2, dotProduct, Fin.sum_univ_two, ← sq, ← sq]
  exact K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

variable [GenericTheory]

lemma size_length (z : KV 2) : size z ≤ length2 z := by
  apply BigZ.size_vector_le_iff.mpr
  intro i
  refine le_of_sq_le_sq ?_ (K.sqrt_nonneg _)
  rw [sq_abs, length_sq]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

lemma length_small {z : KV 2} (h : size z ≤ 1/4) : length2 z ≤ 0.9 := by
  have a i : z i ^ 2 ≤ (1/4)^2 := sq_le_sq.mpr
    ((BigZ.size_vector_le_iff.mp h i).trans (le_abs_self _))
  exact le_of_sq_le_sq (by rw [length_sq]; karith [a 0, a 1]) (by karith)

omit [GenericTheory] in
private lemma quarter : Shadows (1/4 : K) (1/4) :=
  Shadows.one.div (.ofNat 4) (by norm_num)

lemma size_small {z : KV 2} (h : High 0 z) : size z ≤ 1/4 :=
  ((high_size.mpr h).shadows.lt quarter (by norm_num)).le

end

variable [Request] [Design] [Block] [Ridge] [Loop]

section

variable [Zoom]

/-- A two-unit halo about a lane's center. -/
structure Halo (b : Belt) (x : KV 4) : Prop where
  box : size (b.find x) ≤ 2
  send : ∃ t z, b.send t z (b.find x) = x

variable {b : Belt} {w : ℝ} {x : KV 4}

lemma halo_send (r : b.Regular w) (t z) {Z} (h : size Z ≤ 2) :
    Halo b (b.send t z Z) := by
  constructor <;> rw [r.find_send _ _ (h.trans (by karith))]
  · exact h
  · exact ⟨t, z, rfl⟩

lemma halo_area (r : b.Regular w) (h : x ∈ b.area) : Halo b x := by
  obtain ⟨_, a, t, z, rfl⟩ := h
  exact halo_send r _ _ (r.box_small a).le

lemma find_area (r : b.Regular w) (h : x ∈ b.area) : b.find x ∈ b.box := by
  obtain ⟨_, a, t, z, rfl⟩ := h
  rwa [r.find_send _ _ ((r.box_small a).le.trans (by karith))]

lemma Halo.fits (h : Halo b x) : size (b.find x) ≤ 20 :=
  h.box.trans (by karith)

lemma Halo.close (h : Halo b x) (r : b.Regular w) :
    |AxK.srad x - 3| ≤ 0.000001 ∧ |x 3| ≤ 0.000001 := by
  obtain ⟨t, z, e⟩ := h.send
  have a := r.send_near t z h.fits
  rw [e] at a
  exact ⟨a.1, a.2.2⟩

lemma Halo.room (h : Halo b x) (r : b.Regular w) : x ∈ Belt.room := by
  obtain ⟨t, z, e⟩ := h.send
  exact e ▸ r.send_mem t z h.fits

lemma Halo.rad (h : Halo b x) (r : b.Regular w) :
    AxK.srad x ∈ Set.Ioo (11/4) 4 := by
  obtain ⟨lo, hi⟩ := abs_le.mp (h.close r).1
  exact ⟨by karith [lo], by karith [hi]⟩

lemma Halo.belt (h : Halo b x) (r : b.Regular w) : x ∈ kBelt :=
  kSourceAnn_subset ⟨(show _ ≤ (11:K)/4 by karith).trans (h.rad r).1.le, (h.rad r).2.le⟩

lemma room_send (r : b.Regular w) (h : x ∈ Belt.room) :
    ∃ t z, b.send t z (b.find x) = x :=
  r.send_find h.1 (zero_lt_two.trans_le h.2)

variable [GenericTheory]

omit [Request] [Design] [Block] [Ridge] in
lemma box_big {z} (h : z ∈ b.box) : 1/4 < size z := by
  obtain ⟨a, ha, k⟩ := h
  apply lt_of_not_ge
  intro h
  exact ha.1.not_ge ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i =>
    (k.apply i).abs.le quarter (BigZ.size_vector_le_iff.mp h i))

lemma Halo.apart (h : Halo b x) (k) :
    |b.find x k| ≤ 10 :=
  (BigZ.size_vector_le_iff.mp h.box _).trans (by karith)

variable [Loop.Layout] {m : Magnitude} {i j : Center}

structure MapKit (m : Magnitude) (w : ℝ) : Prop where
  pos : 0 < m.D
  reg (l) : (Belt.mk m l).Regular w

namespace Halo
variable (k : MapKit m w)
include k

lemma unique (h : Halo ⟨m, .disk i⟩ x) (e : Halo ⟨m, .disk j⟩ x) : i = j :=
  of_not_not fun ne => (Belt.disk_apart k.pos ne (h.apart 0)).not_ge (e.apart 0)

local notation "findM" => Belt.find (Belt.mk m Lane.main)

lemma core (h : Halo ⟨m, .disk 1⟩ x) :
    size (findM x) ≤ 1/4 :=
  BigZ.size_vector_le_iff.mpr (fun _ => (Belt.core_small k.pos (h.apart _)).le)

lemma satellite (h : Halo ⟨m, .disk i⟩ x) (i1 : i ≠ 1) :
    findM x 0 ≤ K.real Loop.padLeft ∨
    K.real Loop.padRight ≤ findM x 0 :=
  Belt.satellite_far k.pos i1 (h.apart _)

lemma not_main_box (h : Halo ⟨m, .disk i⟩ x) :
    findM x ∉ (Belt.mk m .main).box := by
  intro e
  by_cases i1 : i = 1
  · subst i
    exact (box_big e).not_ge (core k h)
  obtain ⟨a, b, t⟩ := e
  obtain ⟨l, r⟩ := b.2.2 rfl
  rcases h.satellite k i1 with le|ge
  · exact (Loop.padLeft_lt.trans l).not_ge ((t.apply 0).le (.real _) le)
  · exact (r.trans Loop.lt_padRight).not_ge ((Shadows.real _).le (t.apply 0) ge)

variable {s : Spine K} (p : s.Position ⟨m, .main⟩)
include p

lemma core_pitch (h : Halo ⟨m, .disk 1⟩ x) :
    s.pitch x - s.p₀ ≤ -(1.25 * s.wide) := by
  obtain ⟨t, z, e⟩ := room_send (k.reg .main) (h.room (k.reg _))
  have c := p.center t z (length_small (core k h))
  rw [e, p.orient, ite_eq_left rfl] at c
  karith [c]

lemma satellite_pitch (h : Halo ⟨m, .disk i⟩ x) (i1 : i ≠ 1) :
    1.25 * s.wide < s.pitch x - s.p₀ := by
  refine lt_of_not_ge (fun e => ?_)
  obtain ⟨l, r⟩ := (p.exterior (X := x) (by rw [p.orient, ite_eq_left rfl]; karith [e])).2.2 rfl
  rcases h.satellite k i1 with le|ge
  · exact ((K.real_strictMono Loop.padLeft_lt).trans l).not_ge le
  · exact (r.trans (K.real_strictMono Loop.lt_padRight)).not_ge ge

end Halo

omit [Loop.Layout] in
lemma halo_exterior {s : Spine K} (p : s.Position b)
    (h : -(1.25*s.wide) ≤ s.orient * (s.pitch x - s.p₀)) :
    Halo b x :=
  ⟨(size_length _).trans ((p.exterior h).1.le.trans (by karith)), (p.exterior h).2.1⟩

end

/-! ## Locating the actual rings -/

abbrev diskB (i) := Belt.base (.disk i)

lemma map_base [Belt.Geometry] : MapKit .base DVal :=
  ⟨mon_pos _, Belt.Geometry.base⟩

lemma disk_reg [Belt.Geometry] (i) : (diskB i).Regular DVal :=
  map_base.reg _

structure Home (i) (x : KV 4) : Prop extends Halo (diskB i) x where
  tiny : High 0 ((diskB i).find x)

section
variable [Loop.Layout] (i : Center)

lemma coord_high {Z} (h : Price 0 Z) : High 0 (Gear.coord i Z) :=
  (((Price.mon εVal).div (ExactPrice.real (Loop.Layout.L_pos _).ne').low).smul h).high
    (by karith [εVal_pos])

lemma coord_x (Z) : (diskB i).x (Gear.coord i Z) = place i Z := by
  have l := (Loop.real_L_pos (.disk i)).ne'
  rw [place_eq_site, Belt.x, Gear.coord, smul_smul, T.site, smul_smul]
  change loc i + ((DZ * _) * _) • Z = _
  rw [mul_assoc, mul_div_cancel₀ _ l]

lemma point_place (Z) : Mer.point (place i Z) = (diskB i).send 0 0 (Gear.coord i Z) := by
  rw [Mer.point, Atlas.chart, Atlas.polar, Mer.atX, top2_stack2, bot2_stack2, Matrix.mulVec_zero,
    Belt.send, Belt.polar, Belt.toPolar, coord_x]
  rfl

variable [Belt.Geometry]

lemma find_pinpoint (x) :
    (diskB i).find x = Gear.coord i (pinpoint i (Mer.project x)) := by
  change (diskB i).z (Mer.project x) = _
  conv_lhs => rw [← place_pinpoint i (Mer.project x), ← coord_x]
  rw [Belt.z, Belt.x, add_sub_cancel_left, inv_smul_smul₀ (disk_reg i).len_pos.ne']

omit [Loop.Layout] in
lemma room_tube_disk {x} (h : x ∈ Mer.tube) : x ∈ Belt.room := by
  have f : Shadows (1/20 : K) (1/20) := Shadows.one.div (.ofNat 20) (by norm_num)
  have a := (h.1.sub (.ofNat 3)).abs.lt f (by norm_num)
  have b := h.2.abs.lt f (by norm_num)
  exact (disk_reg 0).room_of_near (by karith [a]) (by karith [b])

variable [GenericTheory]

lemma home_place {Z} (h : Price 0 Z) : Home i (Mer.point (place i Z)) := by
  have d := coord_high i h
  have z := size_small d
  rw [point_place]
  exact ⟨halo_send (disk_reg _) _ _ (z.trans (by karith)), by
    rwa [(disk_reg i).find_send _ _ (z.trans (by karith))]⟩

lemma home_pin {x} (h : x ∈ Mer.tube) (p : Price 0 (pinpoint i (Mer.project x))) :
    Home i x := by
  have a : High 0 ((diskB i).find x) := by rw [find_pinpoint]; exact coord_high i p
  exact ⟨⟨(size_small a).trans (by karith), room_send (disk_reg _) (room_tube_disk h)⟩, a⟩

lemma home_wall {x} (h : x ∈ Rings.wall) : ∃ i, Home i x := by
  rcases h with h|⟨h, i, q⟩
  · obtain ⟨i, Z, z, rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨i, home_place _ (fun j => (Price.ofNat 5).of_abs_le
      ((z j).trans (le_abs_self _)))⟩
  · exact ⟨i, home_pin _ h q.price⟩

lemma Home.not_area {i x} (h : Home i x) (j) : x ∉ (diskB j).area := by
  intro k
  obtain rfl := h.toHalo.unique map_base (halo_area (disk_reg _) k)
  exact (box_big (find_area (disk_reg _) k)).not_ge (size_small h.tiny)

end

/-! ## Disk-shaped pit and private room -/

variable [Forecast] {i : Center} {x : KV 4}

abbrev depth (n : Naked) := n.ann.level

section

variable {n : Naked} (g : n.Good (.disk i))
include g

lemma disk_orient : n.spine.orient = 1 :=
  g.position.orient.trans (ite_eq_right (by intro e; cases e))

lemma disk_depth : depth n x = phase n x := by
  rw [depth, level g, g.position.depth, ite_eq_right (by intro e; cases e), one_mul]

lemma vertical {y} (h : y ∈ Canals.stack x) :
    depth n x ≤ depth n y := by
  rw [disk_depth g, disk_depth g]
  exact sub_le_sub
    (g.position.vertical (by intro e; cases e) h.1.symm h.2) le_rfl

variable [GenericTheory]

lemma halo_depth (h : -(1.25*n.spine.wide) ≤ depth n x) :
    Halo (diskB i) x :=
  halo_exterior g.position (by rw [disk_orient g, one_mul]; rw [disk_depth g] at h; exact h)

lemma halo_deep (h : 0 ≤ depth n x) : Halo (diskB i) x :=
  halo_depth g ((show -(1.25*n.spine.wide) ≤ 0 by karith [g.regular.wide.pos]).trans h)

lemma home_deep (h : Home i x) :
    1.25*n.spine.wide ≤ depth n x := by
  obtain ⟨t, z, e⟩ := h.send
  have a := g.position.center t z (length_small (size_small h.tiny))
  rw [disk_depth g]
  rwa [e, disk_orient g, one_mul] at a

end

namespace Rings

variable [DiskBase] [BareDisk] [GenericTheory] [Belt.Geometry]
variable [AxK.Theory]

private lemma levels (r : K) (p : 0 ≤ r) :
    ∃ S : Hy (Set (V 4)), Ev (Region S) ∧
      (∀ {x}, x ∈ hull S → ∃ i, r ≤ depth (BareDisk.naked i) x) ∧
      ∀ {x i}, r < depth (BareDisk.naked i) x → x ∈ Canals.kernel S := by
  have s (i) : Score (depth (BareDisk.naked i)) := by
    have e : depth (BareDisk.naked i) = phase (BareDisk.naked i) :=
      funext fun _ => disk_depth (BareDisk.good i)
    exact e.symm ▸ phase_score (BareDisk.good i)

  obtain ⟨S, g, out, inn⟩ := Score.level (fun i => (s i).sub (.const r))
  refine ⟨S, g, fun h => (out h).imp fun _ m => sub_nonneg.mp m, fun {_ i} h => ?_⟩
  exact inn ((halo_deep (BareDisk.good _) (p.trans h.le)).rad (disk_reg _)) ⟨i, sub_pos.mpr h⟩

-- Clip a raw level set of the pitches; take its vertically filled
-- portion. Stacks stay in the desired region in the K field; this
-- also certifies that an inner disk survives the vertical test.

lemma pit_exists [Canals.Theory] : ∃ D : Hy (Set (V 4)), Pit D := by
  have e : 0 < edge := mon_pos _
  obtain ⟨S, g, out, inn⟩ := levels edge e.le
  obtain ⟨I, f, left, right⟩ := levels (1.02*edge) (by karith [e])
  have m : Ev (I ⊆ Canals.terminus S) := Canals.at_terminus f
    (g.mono fun h => ⟨h.time, h.axial, h.rev⟩) (by
      intro x hx
      obtain ⟨i, h⟩ := left hx
      have k := BareDisk.good i
      exact ⟨((halo_deep k (by karith [e, h])).close (disk_reg i)).2.trans_lt (by karith),
        fun _ hy => inn ((show edge < _ by karith [h, e]).trans_le (vertical k hy))⟩)

  have sub : Ev (Canals.terminus S ⊆ S) := .of_forall (fun h => h.2 _ rfl le_rfl)
  refine ⟨_, g.mono terminal_terminus, fun hx => out (Canals.hull_mono sub hx), ?_⟩
  intro i x hx
  change 1.05 * edge ≤ depth (BareDisk.naked i) x at hx
  exact Canals.hull_mono m (Canals.kernel_subset_hull (right (i := i) (by karith [e, hx])))

variable [Loop.Layout] [Canals.Theory]

@[instance_reducible]
def yard : Yard where
  D := pit_exists.choose
  pit := pit_exists.choose_spec
  sep {i j} ne := Set.disjoint_left.mpr fun _ hi hj =>
    have area {a x} (h : x ∈ berth a) :=
      halo_area (disk_reg _) (tube_area (BareDisk.good _) (room_tube (BareDisk.good a) h))
    ne ((area hi).unique map_base (area hj))
  fort i := Set.disjoint_left.mpr fun x h k =>
    let ⟨_, u⟩ := home_wall k
    u.not_area i (tube_area (BareDisk.good _) (room_tube (BareDisk.good _) h))
  belt := fun _ h =>
    let ⟨_, u⟩ := home_wall h
    u.belt (disk_reg _)
  capture := by
    intro x h
    obtain ⟨i, u⟩ := home_wall (Or.inr h)
    have k := BareDisk.good i
    have p := (le_abs_self _).trans_lt (high_lt k.regular.wide
      (fence_price.high (by price [])))
    exact pit_exists.choose_spec.inner i
      (le_trans (by karith [k.regular.wide.pos, p]) (home_deep k u))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Rings.yard

end Rings

end

/-!
## Turning the lamp

The fixed lamp, the phase key and the moving computational frame in
terms of the detuning. We can encode a hard page in computational
coordinates.
-/

section

open Gear Glide ZoomCalc T.Round RawVac
open scoped Matrix

variable [Request] [Design] [Block] [Radii.Spec] [Ridge]

namespace Turn

abbrev speed : ℝ := 2 * hVal + s 310

variable (j : Center)

omit [Radii.Spec] in
lemma sh {Z} (h : Z ∈ broad) : Shadows (place j Z) 0 := by
  rw [place_eq_site]
  apply High.shadows
  zprice [site_price j h]

lemma coord_send [Loop] [Loop.Layout] (Z t z) :
    (lamp j).X Z t z = (Belt.base (.disk j)).send t z (coord j Z) := by
  rw [Belt.send, Belt.polar, Belt.toPolar, coord_x]
  rfl

lemma strobe : Ward.Strobe (lamp j) mzZ where
  int := mz_int
  ne := mz_pos.ne'
  high := mz_exact.inv.price.high (neg_pos.mpr mzVal_neg)
  phase {t z} h := by
    apply cartInt_pi.mpr
    intro i
    apply cartInt_k.mpr
    change IntK (t * (target j i / (2 * K.pi)) + z * (axial j i / (2 * K.pi)))
    convert (h.1.mul (target_int j i)).add (h.2.mul (axial_grid j i)) using 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm mzZ, mul_assoc z mzZ,
      mul_div_cancel₀ _ mz_pos.ne', mul_div_assoc, mul_div_assoc]

omit [Radii.Spec] [Ridge] in
private lemma tau_price : ExactPrice 0 ((2 : K) * K.pi) := by zprice []

variable [Ridge.Valid]

private lemma num (i) : ExactPrice nVal ((lamp j).num i) := by
  simpa [lamp] using (axial_exact j i).div tau_price

private lemma cog0 (i) :
    (lamp j).freq i = ((cog j 0).a * rate 0 i + (cog j 0).b) * (lamp j).num i := by
  simp only [lamp, ← cog_freq j (δ := 0) Price.zero, Screw.freq]
  karith

private lemma freq_price (i) : Price nVal ((lamp j).freq i) := by
  have h := cog_mild j (δ := 0) Price.zero
  rw [cog0]
  zprice [h.a, h.b, rate_price (δ := 0) Price.zero i, num j i]

lemma key : Ward.Key (lamp j) (Gear.key j) := by
  let A := Matrix.of fun i => vec2 ((lamp j).freq i) ((lamp j).num i)
  have p : Price nVal A := fun i k => by
    fin_cases k
    · exact freq_price j i
    · exact (num j i).price
  have d : Low (nVal + nVal) A.det := by
    rw [Matrix.det_fin_two]
    change Low _ ((lamp j).freq 0 * _ - _ * (lamp j).freq 1)
    rw [cog0, cog0]
    have f := (cog_mild j (δ := 0) Price.zero).a.low.mul
      (gap_low (δ := 0) Price.zero)
    have g := f.mul ((num j 0).low.mul (num j 1).low)
    rw [add_zero, zero_add] at g
    convert g using 1
    simp only [A, Matrix.of_apply, vec2_one]
    karith
  constructor
  · apply (p.matrix_invZ d).mono
    norm_num; unfold nVal; price []
  · intro φ
    have mv (v : KV 2) : (lamp j).phase (v 0) (v 1) = A *ᵥ v := by
      ext
      simp [A, Lamp.phase, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    change (lamp j).phase ((A⁻¹ *ᵥ φ) 0) ((A⁻¹ *ᵥ φ) 1) = φ
    rw [mv, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d.ne_zero), Matrix.one_mulVec]

lemma ready {w : ℝ} (hw : speed ≤ w) : (lamp j).Ready broad w where
  size := rfl
  mer h := sh j h
  integral := cartInt_pi.mpr (fun i => cartInt_k.mpr (wind_int i))
  width := by unfold speed at hw; price [hw]
  wide := by
    intro Z h Y hy
    show Price 0 (εZ • Y)
    nth_rw 1 [← sub_add_cancel Y Z, smul_add]
    apply Price.add _ h
    unfold speed at hw
    zprice [hw, hy]
  wind i := (wind_exact i).price.mono (by unfold speed at hw; price [hw])
  freq i := (freq_price j i).mono (by unfold speed at hw; unfold nVal; price [hw])
  num i := (num j i).price.mono (by unfold speed at hw; unfold nVal; price [hw])

lemma fits [Screw.Theory] {δ} (hd : Price 0 δ) (D) :
    Ward.Fits (lamp j) (RawVac.space j δ D) (Ward.spin (cog j δ)) where
  center := rfl
  size := rfl
  wind := rfl
  frame := Ward.frame_spin (cog_mild j hd)
  phase t z := by
    let d := cog j δ
    let v := (Ward.spin d)⁻¹ *ᵥ vec2 t z
    have a := (cog_mild j hd).a.ne_zero
    change d.a ≠ 0 at a
    have e : Ward.spin d *ᵥ v = vec2 t z := (Ward.frame_spin (cog_mild j hd)).right _
    rw [Ward.spin, ← Matrix.mulVec_mulVec, Ward.dial_mv] at e
    have t0 : d.a⁻¹ * (Atlas.frame *ᵥ v) 0 = t := congrFun e 0
    have z0 : (Atlas.frame *ᵥ v) 1 + -(d.b * d.a⁻¹) * (Atlas.frame *ᵥ v) 0 = z := congrFun e 1
    rw [neg_mul, mul_assoc, t0] at z0
    ext i
    have k : (d.a * freq j δ i + d.b * axial j i) = target j i := cog_freq j hd i
    change RawVac.phase j δ v i = t * (target j i / _) + z * (axial j i / _)
    rw [phase_eq, ← k]
    rw [inv_mul_eq_iff_eq_mul₀ a] at t0
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add] at z0
    rw [t0, z0]
    karith

end Turn

open Ell

variable [RawFamily]

namespace Fire

variable (a : Fire) (j : Center)

abbrev twist : Screw K := cog j (a.δ j)
abbrev glass : KMat 2 2 := Ward.spin (a.twist j)

/-- Hard term in computational coordinates. -/
def spark : KFieldM := Ward.encode (a.space j Set.univ) (a.glass j) (a.x.hard j)

/-- Physical version. -/
def hard : KFieldM := (a.twist j).unwind.pull (a.spark j)

variable [KRespond]

/-- Soft term in computational coordinates, before blending
to Minkowski. -/
def hearth : KFieldM := (a.twist j).pull (a.x.soft a.S a.H)

structure Lit : Prop where
  quality : Quality a.x (s 473) a.θ a.S a.H

variable {a j} [Ridge.Valid] [Screw.Theory]

namespace Lit

variable (g : a.Lit) (j)
include g

lemma fits (D) : Ward.Fits (lamp j) (a.space j D) (a.glass j) :=
  Turn.fits j (g.quality.detune j) D

lemma encodable :
    Ward.Encodable (a.space j Set.univ) (a.glass j) Turn.speed (a.x.hard j) where
  all := rfl
  frame := (g.fits j Set.univ).frame
  nonneg := by unfold Turn.speed; price []
  slope := (g.fits j Set.univ).price_slope (Turn.ready j le_rfl)
  loop := (g.fits j Set.univ).loop (Turn.strobe j)
  page := (g.quality.hard j).mono (by unfold Turn.speed; price [])
  small := by
    refine ⟨0, .zero, DVal, by price [], fun Z ψ bad => ?_⟩
    rw [sub_zero] at bad
    rw [g.quality.vanishes j (fun e => bad (place_price j e.price))]
    rfl

variable [Atlas.Geometry]

lemma uniform [AxK.Theory] [ArcTheory] [FourierTheory] :
    UniformZ Turn.speed (a.spark j) :=
  (g.encodable j).uniform_encode

lemma symm (x) : (a.spark j x).IsSymm :=
  (g.encodable j).symm (fun Z _ ψ => g.quality.symm j Z ψ) _ _

lemma price (x) : Price (2 * hVal + 2 * τVal) (a.spark j x) :=
  (g.encodable j).cost (fun Z _ ψ => g.quality.peak j Z ψ) _ _

lemma runs : Ward.Runs mzZ (a.spark j) :=
  (g.encodable j).runs (g.fits j _) (Turn.strobe j) _

lemma spark_support {x} (h : a.spark j x ≠ 0) :
    x ∈ Mer.tube ∧ Luma.Ring (pinpoint j (Mer.project x)) := by
  have m : x ∈ Mer.tube := by
    by_contra k; exact h (Ward.pack_zero _ _ _ _ k)
  refine ⟨m, ?_⟩
  obtain ⟨p, hp, rfl⟩ := (g.encodable j).frame.cart_surj m
  rw [Ward.project_cart _ hp]
  by_contra bad
  apply h
  have e : (a.space j Set.univ).view (a.x.hard j) 0 p = 0 :=
    congrFun (g.quality.vanishes j bad) _
  rw [spark, Ward.encode, (g.encodable j).formula hp, e, mul_zero, zero_mul]

lemma cargo : Hard a j (a.hard j) where
  support {x} h := by
    let d := (a.twist j).unwind
    have hs : a.spark j (d.map x) ≠ 0 := by
      intro e; exact h (by rw [hard, Screw.pull, e, mul_zero, zero_mul])
    obtain ⟨h₁, h₂⟩ := g.spark_support j hs
    have hm : x ∈ Mer.tube := by
      simpa only [Mer.tube, Set.mem_ofPred_eq, Screw.Theory.zoom.radius,
        Screw.Theory.zoom.height] using h₁
    rw [Screw.Theory.zoom.move, Atlas.Geometry.project_rot (Atlas.Geometry.tube_shiftT _ hm),
      Atlas.Geometry.project_shiftT hm] at h₂
    exact ⟨hm, h₂⟩
  atlas {p} hp := by
    rw [hard, ← Ward.pull_spin]
    exact ((g.encodable j).encode_cart hp).symm

omit g [Screw.Theory] [Ridge.Valid] [KRespond] [RawFamily] [Radii.Spec] [Ridge] in
private lemma chart [Mer.PatchTheory] {G} (hg : Mer.ToricM G) {p} (hp : p ∈ Atlas.domain) :
    Mer.pullG G (bot2 p) = (Atlas.chartJac p)ᵀ * G (Atlas.chart p) * Atlas.chartJac p := by
  have hx := Atlas.Geometry.chart_maps hp
  have e := Mer.PatchTheory.codecG.back hg hx
  rw [Mer.injectG, Set.indicator_of_mem hx, Atlas.Geometry.project_chart hp,
     Atlas.Geometry.jacAt_chart hp] at e
  have frame : Ward.Frame (Atlas.chartJac p) :=
    ⟨(Atlas.Geometry.chartJac_limited hp).price, Atlas.Geometry.chartJac_det_exact hp⟩
  exact frame.conjugate.mpr e.symm

lemma realizes [Mer.PatchTheory] [LightTheory] {G : KFieldM}
    (h : Set.EqOn G (a.hearth j + a.spark j) Mer.tube) :
    Ward.Realizes (a.space j broad) (a.glass j) (a.active j) G := by
  intro p hp
  have hd := (g.fits j broad).dom (fun _ => Turn.sh j) hp
  rw [h (Ward.cart_maps _ hd), Pi.add_apply, mul_add, add_mul]
  let s := a.x.soft a.S a.H
  change Mer.pullG s (place j (pinpoint j (bot2 p))) + _ = _
  apply congrArg₂ (· + ·)
  · have tor : Mer.ToricM s := fun x hx =>
      (LightTheory.sol g.quality.light).toric x (Mer.PatchTheory.tube_belt hx)
    have ne : (a.twist j).a ≠ 0 := (cog_mild j (g.quality.detune j)).a.ne_zero
    rw [place_pinpoint, chart tor hd, hearth,
      Ward.pull_spin, Screw.Theory.zoom.unwind_pull ne]
  · exact (g.encodable j).encode_cart hd

end Lit
end Fire

end

/-!
## Active disks

Ready after the private campaign. In particular Ward eligibility
holds on pupils near the private gliders according to a depth criterion.
-/

open ZoomCalc Ell J.Anchor Glide Stage
open Gear RawVac

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]

section
variable [Radii.Spec] [Fleet] [Loop.Layout] [Belt.Geometry] {j : Center} {c : Soft.Cup}

lemma Gear.Roomy.halo (h : Roomy j c) {Z} (p : Z ∈ disk c) :
    Halo (diskB j) (Mer.point (place j Z)) := by
  rw [point_place]
  exact halo_send (disk_reg _) _ _ (h.2 _ p).1

lemma Gear.Roomy.fits [GenericTheory] (h : Roomy j c) : Fits j c :=
  ⟨h.1, fun Z p i ne e =>
    have a := home_place i e.price
    have b : Home i (Mer.point (place j Z)) := by rwa [place_pinpoint] at a
    ne (b.unique map_base (h.halo p))⟩

end

namespace Rings

variable [DiskBase] [BareDisk] [Gold] [Tuned] [Radii.Spec] [RawFamily] [Bell] [KRespond]
variable [Oracle] [Ledger]

def fire : Fire := ⟨Tuned.θ, Ledger.active.S, Ledger.active.H⟩

lemma hot : deck.Done deck.endWidth Ledger.active := Ledger.reached.pos

lemma hearth (j) : fire.hearth j = deck.view Ledger.active j := by
  rw [Deck.view, field hot.toValid]
  rfl

variable [Forecast.Ready] [Yard]

lemma validFire : Valid (s 473) fire.θ fire.S fire.H :=
  let v := valid hot.toValid
  { v with
    lower := by price []
    upper := by price []
    sourceS := Deck.widen_m v.sourceS end_room
    sourceH := Deck.widen_v v.sourceH end_room }

variable [RawVac.Theory]

lemma lit : fire.Lit := ⟨Theory.quality validFire⟩

lemma recovery : Recovery fire.x fire.S fire.H := save hot

variable [AxK.Theory] [Cal.ZoomTheory] [Ridge.Valid] [Round.Lock]
variable [GenericTheory] [Belt.Geometry] [Loop.Layout]

lemma negative {i x} (n : fire.S x ≠ 0) (p : Halo (diskB i) x) {t}
    (y : Price (s 472) t) :
    depth (BareDisk.naked i) x < t := by
  obtain ⟨j, h, a, b⟩ := Ledger.reached.neg_support n
  have m : x ∈ berth j := qualified.pitch_berth ((le_add_of_nonneg_right (mon_pos _).le).trans h)
  have g := BareDisk.good j
  obtain rfl := p.unique map_base
    (halo_area (disk_reg _) (tube_area g (room_tube g m)))
  rw [abs_of_nonpos b] at a
  exact (across g y).2 (le_neg.mpr a)

variable [Fleet] (coh : ∀ j, Fleet.naked (.disk j) = BareDisk.naked j)
include coh

lemma ward (j c) (h : Roomy j c) :
    Ward.Ready (fire.space j (disk c)) (s 477) (fire.active j) := by
  apply recovery.ward j c h.fits
  rintro _ ⟨Z, p, rfl⟩
  by_contra n
  have hi := (h.2 Z p).2
  rw [coh, Turn.coord_send, ← point_place] at hi
  exact hi.not_gt (negative n (h.halo p) ((Price.mon (s 475)).neg.mono (by price [])))

variable [Silo.Vista] [Fill.Table]

structure Lighthouse : Prop where
  screw (j) : Gear.screw j = fire.twist j
  metric (j) : Set.EqOn (venue (.disk j)) (fire.hearth j + fire.spark j) Mer.tube

variable [Screw.Theory] [Atlas.Geometry] [Mer.PatchTheory] [LightTheory]

/-- At the final private solution. -/
@[instance_reducible]
def gear (h : Lighthouse) : Gear where
  fire := fire
  valid := validFire
  quality := lit.quality
  recovery := recovery
  lock := h.screw
  fits j _ := by rw [frame, h.screw]; exact lit.fits j _
  right j := Turn.key j
  ready j := Turn.ready j (by unfold Turn.speed; price [])
  strobe := Turn.strobe
  pos j := by
    rw [frame, h.screw, Ward.spin_det]
    exact mul_pos (inv_pos.mpr
      ((Round.cog_sh j (lit.quality.detune j)).1.pos zero_lt_one)) Atlas.frame_det_pos
  X j := Turn.coord_send j
  realizes j := by rw [frame, h.screw]; exact lit.realizes j (h.metric j)
  ward := ward coh

end Rings

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
