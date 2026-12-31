module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.CampaignJoinString
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade.Exchange
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Therapy prices and demands

Terms for transactions in the G arena in one compact stage.
Cartesian terms; angular and depth conditions refer to actual
pictures and albums.

For prices, see end of `Exchange`:
* `buffer`, loss allowance in physical work;
* `media`, larger allowance for optics;
* `step`, minimum gain we request (optics);
* `floorPrice`, minimum price of demands;
* `premium`, minimum price of edits.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open Play Geo ZoomCalc Set E T.Glide

variable [Request] [Design] [Forecast] [Zoom]

namespace Therapy

variable [Camera]

/-! ## Vocabulary -/

section Prices

/- One era, with the following era also in view. -/

variable (y z : Slip)

/-- Width required of demands. -/
abbrev whisper := 2.12 * y.nextDialPrices.δ

/-- Maximum price. -/
abbrev ceiling : ℝ := 9.71 * z.year.P 2

/-- Fee through which we ask that the reference be vacuum. -/
abbrev vacuumFee : ℝ := y.f * y.page.v 210

/-- Price vs venue. -/
abbrev distance : ℝ := z.x * z.page.v 225

end Prices

section Sites

variable (i : Issue)

/-- Region covered by scans -/
abbrev hall := scan i.y i.ann

def bay : Set Pt := {x | Fuzzy |i.h.level x| (2*i.y.nextDial.Hdiam)}

/-- Points in the hall from a depth on. -/
def floor (d : K) := {x ∈ hall i | Fuzzy d (i.h.level x)}

variable (R : Reel i.y)

abbrev below (r) (j) (x) :=
  ∃ z, Sight i.ann x z ∧ R.down r j z (i.h.level x)

abbrev lit (r) (j) :=
  i.ann.pocketChart '' (Wx.activeScope i.y (R.down r) j).zone

abbrev admits (a : ℝ) := i.y.nextDial.Admit i.ann (K.real a)

/-- Support condition for activity. -/
def hot (r a : ℝ) : Set Pt :=
  {x ∈ bay i | admits i a x ∧ below i R r 0 x ∧ Fuzzy (-(R.p 0).diam) (i.h.level x)}

/-- Support condition for demands. -/
structure Sleeve (t r a j k x) : Prop where
  site : x ∈ hall i
  admit : admits i a x
  seat : R.SeatAt r j k x
  lit : x ∈ lit i R t j
  below : below i R r j x

/-- Second G band diameter. -/
abbrev second := (R.p (Studio.second i.y.page)).diam

def Floors (lo hi : K) : Prop :=
  (lo = K.real 0.15 * (R.p 0).diam ∧ hi = K.real 0.2 * (R.p 0).diam) ∨
    ∃ v w : ℝ, 3 ≤ v ∧ v < w ∧ w ≤ 4 ∧
      lo = K.real v * second i R ∧ hi = K.real w * second i R

end Sites

section Demands

/-- Settings for a request. -/
structure Dose where
  /-- Earlier roof (demand regularity). -/
  t : ℝ
  /-- Current roof, also for realizing the transaction. -/
  r : ℝ
  /-- Aperture. -/
  a : ℝ
  /-- Seat within requested band. -/
  k : Seat
  /-- Base target price. -/
  q : ℝ

variable (i : Issue) (z : Slip) (R : Reel i.y)

structure Settings (d : Dose) : Prop where
  t : d.t ∈ Icc 1 1.2
  r : d.r ∈ Icc 1 1.2
  lt : d.t < d.r
  a : d.a ∈ Icc 920 960
  min : floorPrice i.y ≤ d.q
  max : d.q ≤ ceiling z

abbrev Active (r) {X : Type} [Arcs X] (f : Sky → Pt → X) :=
  Wx.Test i.ann (Wx.active i.y (R.down r)) f

/-- Common terms for requests. -/
structure Demand {X Y : Type} [Reps X Y] [Zero X] [Arcs X] [Prices X]
    (d : Dose) (j : Band i.y.page) (f : Sky → Pt → X) : Prop extends Settings i z d where
  support {w x} : f w x ≠ 0 → Sleeve i R d.t d.r d.a j d.k x
  active : Active i R d.t f
  width : UniformZ (whisper i.y) (Function.uncurry f)
  price : Price d.q f

/-- Common symmetry requirements (covariant and contravariant). -/
structure Surface (g : Field) : Prop where
  symm (w x) : (g w x).IsSymm
  real (w x j l) : star (g w x j l) = g w x j l
  deck {w c φ} : Campaign.Dance i w c φ → g w = φ.pull (g c)

/-- Soft metric requirements. -/
structure Fit (r) (g : Field) : Prop extends Surface i g where
  active : Active i R r g
  width : UniformZ (Campaign.width i.y) (Function.uncurry g)

/-- Soft metric requirements including price. -/
structure Gauge (venue : Field) (r) (g : Field) : Prop extends Fit i R r g where
  close : Price (distance z) (g-venue)

/-- Metric edit requirements. -/
structure Edit (r a) (g : Field) : Prop extends Fit i R r g where
  price : Price (premium i.y) g
  support {w x} : g w x ≠ 0 → x ∈ hot i R r a

/-- Physical request. Only the first chord band. -/
structure Shield (venue : Field) (d : Dose) (lo hi : K) (Q : ℝ) (f : Field) : Prop
    extends Demand i z R d 0 f, Surface i f where
  floor {w x} : f w x ≠ 0 → Fuzzy (3 * second i R) (i.h.level x)
  floors : Floors i R lo hi
  goal : Q ∈ Icc (d.q + 10*buffer i.y) (d.q + 1000*buffer i.y)
  div (w x) : Fuzzy lo (i.h.level x) → Price Q (Raw.div (venue w) (f w) x)
  vacuum : Paid (Therapy.floor i lo) (vacuumFee i.y) (fun w => Raw.E i.h.lam (venue w))

abbrev Spots (y : Slip) := Ark.Spot (Ark.length y)
abbrev Row (y : Slip) := Sky → Pt → Spots y → K

/-- Optical request. -/
structure Scroll (d : Dose) (j) (f : Row i.y) : Prop extends Demand i z R d j f where
  deck {w c φ} : Campaign.Dance i w c φ → ∀ x, f w x = f c (φ.pos x)

end Demands

section Coverage

variable (i : Issue)

def PlainPaid (q : ℝ) (H : Sky → OH) : Prop :=
  ∀ w, ∀ x ∈ hall i, ∀ p, Ark.Plain i.y p → Price q (H w (x, p))

def shot (H : Sky → OH) (w : Sky) (u : Pt) : Spots i.y → KC :=
  Ark.straight i.y i.ann u (fun p => H w (i.ann.pocketChart u, p))

/-- Required changes for a physical transaction. -/
structure Covers (d : Dose) (hi) (Q : ℝ) (f : Field) (E : Field) (H : Sky → OH) : Prop where
  goal : Paid (floor i hi) (Q - buffer i.y) (E-f)
  price : Paid (hall i) (d.q - 2*buffer i.y) E
  light : PlainPaid i (d.q - 2*media i.y) H

/-- Required changes for an optical transaction. -/
structure Addresses (d : Dose) (f : Row i.y) (E : Field) (H : Sky → OH) : Prop where
  goal (w u) : u ∈ i.ann.pocketBand → i.ann.pocketChart u ∈ hall i →
    ∀ m, Price (d.q + step i.y) (shot i H w u m - f w (i.ann.pocketChart u) m)
  price : Paid (hall i) (d.q + 100*media i.y) E
  light : PlainPaid i (d.q - 2*media i.y) H

end Coverage

/-! ## Clinic

Soft metric changes may be accompanied by a change in markers.
An actor supplies a metric and the cumulative extra markers.
The transaction availability criterion applies regardless of
how the marker was produced, subject only to its legality and
price. A change is made by adding to this pair.
-/

variable [E.Size]

abbrev Keys (y : Slip) := Fin (dim y.page)

abbrev Seed (y : Slip) := Sky → MP (Keys y)

abbrev File (y : Slip) := Field × Seed y

end Therapy

open Therapy

variable [E.Size]

/-- Clinic. The base seed is understood and the response takes it
into account. -/
structure Clinic (i : Issue) where
  venue : Field
  mark : ℝ → Seed i.y → Prop
  out : File i.y → Engine.Output (Keys i.y)

namespace Clinic

variable {i : Issue} (o : Clinic i) (z : Slip) (R : Reel i.y)

structure Patient (r) (v : File i.y) : Prop where
  gauge : Gauge i z R o.venue r v.1
  mark : o.mark r v.2
  price : Price (premium i.y) v.2

structure Change (r a) (v : File i.y) : Prop where
  edit : Edit i R r a v.1
  mark : o.mark r v.2
  price : Price (premium i.y) v.2
  support {w θ x} : v.2 w (θ, x) ≠ 0 → x ∈ hot i R r a

end Clinic

/-- Transaction criterion for G. -/
structure Therapy [Camera] {i : Issue} (o : Clinic i) (z : Slip) (R : Reel i.y) : Prop where
  shield {d lo hi Q f} :
    Shield i z R o.venue d lo hi Q f →
    ∀ v, o.Patient z R d.r v → ∃ u, o.Change R d.r d.a u ∧
      Covers i d hi Q f
        ((o.out (v+u)).eff - (o.out v).eff)
        ((o.out (v+u)).J - (o.out v).J)
  scroll {d j f} :
    Scroll i z R d j f →
    ∀ v, o.Patient z R d.r v → ∃ u, o.Change R d.r d.a u ∧
      Addresses i d f
        ((o.out (v+u)).eff - (o.out v).eff)
        ((o.out (v+u)).J - (o.out v).J)

end

/-!
## Counter terms from therapy

The remaining ingredients to play the correction are:

* Setup checks (including widths and identity of the venue
  in the hall, and price-scale relations).
* Credit to all live actors. In particular the recovery and
  the cold-region estimates.
* Lip (response to a small metric change), and lens (price
  accuracy of reading optics by straight samples).

We state these conditions on a given clinic, entry metric and
target jet. Thus for instance the vacuum fee on the venue is
effectively an *entrance* condition.

We bridge by giving the support and regularity of bids, invoking
the remedies and bringing full outcomes back to the counter.
-/

open scoped XPay

open Play Geo ZoomCalc Set E T.Glide Therapy Play.Game

variable [Request] [Design] [Forecast] [Zoom]

abbrev pace (i : Issue) := Campaign.Dance i

abbrev arena (i : Issue) (R : Reel i.y) := R.still i.ann (pace i)
abbrev seats [Camera] (i : Issue) (R : Reel i.y) := R.occupied i.ann

abbrev openSet (i : Issue) (R : Reel i.y) (u : Play.Beat) :=
  hot i R (number u) (Studio.alpha u)

section
variable (i : Issue) (R : Reel i.y)

structure Layout [Camera] (w : ℝ) : Prop extends (arena i R).Ready (pace i) w where
  cover : (arena i R).Coverage (seats i R)
  hotter {u v} : u ≤ v → openSet i R u ⊆ openSet i R v
  mono {u v} {g : Field} :
    u ≤ v → Active i R (number u) g → Active i R (number v) g
  hot {p u} : p ∈ (arena i R).zone → p ∈ (arena i R).hot u →
    i.ann.pocketChart p ∈ openSet i R u

  sleeve {u v j k p} : (arena i R).Slot (seats i R) u v j k p →
    Sleeve i R (number u) (number v) (Studio.alpha v) j k (i.ann.pocketChart p)
  grown {u} {B : Type} [Zero B] [Arcs B] {X : Sky → Pt → B} :
    Active i R (number u) X → (∀ a x, x ∉ hall i → X a x = 0) →
    ∀ x, Hol (Function.uncurry X) (disc (whisper i.y) x)
  outside {x} : x ∉ hall i → (hall i)ᶜ ∈ Cal.hood x

structure RangeOK (y z : Slip) : Prop extends Tabs y z.year where
  distance : Therapy.distance z ≤ premium y

theorem rangeOK (y z : Slip) (pages : y.page.Next z.page) (rate : z.x = y.f) :
    RangeOK y z where
  toTabs := tabs y z.year pages rate
  distance := by xpay y.pos [pages, rate]

abbrev stake (z : Slip) := stakes i.y z.year

end

namespace Clinic

variable [E.Size] {i : Issue} (o : Clinic i) (z : Slip) (R : Reel i.y)

/-- Entry and target. -/
structure Mission (i : Issue) where
  g : Field
  aim : Row i.y

/-! Price counter -/

structure Live (m : Mission i) (u : Play.Beat) (x : File i.y) : Prop
    extends o.Patient z R (number u) x where
  close : Price (premium i.y) (x.1-m.g)
  edit {a p} : x.1 a p ≠ m.g a p → p ∈ openSet i R u
  support {a θ p} : x.2 a (θ, p) ≠ 0 → p ∈ openSet i R u

variable (m : Mission i)

/-- Optical reading, in pocket coordinates. -/
def measure (x : File i.y) (w : Sky) (p : Pt) : Spots i.y → KC :=
  Ark.note i.y i.ann p (fun q => (o.out x).J w (i.ann.pocketChart p, q))

def report (x : File i.y) : Row i.y :=
  fun a p k => (o.measure x a p k).re - m.aim a p k

@[reducible]
def counter : Counter (Spots i.y) (File i.y) where
  live := o.Live z R m
  g := Prod.fst
  E x := (o.out x).eff
  jet := o.report m
  venue := o.venue
  Λ := i.h.lam

/-- Lens estimate between actors, through all scans in the arena. -/
structure Lens (q : ℝ) (x y : File i.y) : Prop where
  price : Paid (arena i R).zone (q-media i.y) (o.report m x - o.report m y)
  linear : ∀ a, ∀ p ∈ (arena i R).zone, ∀ k, Price (q + 100*media i.y)
    ((((o.report m x - o.report m y) a p k) : KC) -
      shot i ((o.out x).J - (o.out y).J) a p k)

structure Permits : Prop where
  zero u : o.mark (number u) 0
  mono {u v s} : u ≤ v → o.mark (number u) s → o.mark (number v) s
  add {u s t} : o.mark (number u) s → o.mark (number u) t → o.mark (number u) (s+t)

open Grade.Studio

/-- Funding for the counter. -/
structure Funded [Camera] {w} (h : Layout i R w) : Prop extends o.Permits where
  fee_paid : Paid (hall i) (vacuumFee i.y) (fun a => Raw.E i.h.lam (o.venue a))
  lambda : Price (-(fee i.y)) ((arena i R).cosm i.h.lam)
  nominal : ∀ a, ∀ x ∈ hall i, o.venue a x = reference i.ann a x
  venue : (arena i R).Status o.venue
  credit {u x} : o.Live z R m u x →
    (o.counter z R m).Credit h.toReady (stake i z) u x
  lip {u x y q} : o.Live z R m u x → o.Live z R m u y → x.2 = y.2 →
    q ≤ ceiling z → Price q (x.1-y.1) →
      Paid (hall i) (q + 5000*buffer i.y)
        ((o.out x).eff - (o.out y).eff - (vacuum i.h.lam x.1 - vacuum i.h.lam y.1)) ∧
      PlainPaid i (q - buffer i.y) ((o.out x).J - (o.out y).J)
  lens {u x y q} : o.Live z R m u x → o.Live z R m u y →
    PlainPaid i q ((o.out x).J - (o.out y).J) → o.Lens R m q x y
end Clinic

/-! ### Adding changes -/

variable {i : Issue} {z : Slip} {R : Reel i.y} {w : ℝ}
variable {u v : Play.Beat}

theorem Therapy.Fit.add [RawTheory] {r g g'} (s : Fit i R r g) (t : Fit i R r g') :
    Fit i R r (g+g') where
  symm _ _ := (s.symm _ _).add (t.symm _ _)
  real _ _ _ _ := by
    rw [Pi.add_apply, Pi.add_apply, Matrix.add_apply, star_add, s.real, t.real]
  deck d := by
    rw [Pi.add_apply, Pi.add_apply, s.deck d, t.deck d]
    funext x; simp [Rotate.Iso.pull, Rotate.Iso.unmat, mul_add, add_mul]
  active _ m _ _ n := (s.active m n).add (t.active m n)
  width := s.width.add t.width

theorem Layout.fit_mono [Camera] (h : Layout i R w) (e : u ≤ v) {g}
    (s : Fit i R (number u) g) : Fit i R (number v) g :=
  {s with active := h.mono e s.active}

namespace Clinic.Live
variable [E.Size] {o : Clinic i} {m : Mission i} {x y : File i.y}
variable (p : o.Permits)

theorem mono [Camera] (h : Layout i R w) (p : o.Permits) (e : u ≤ v)
    (s : o.Live z R m u x) : o.Live z R m v x where
  gauge := ⟨h.fit_mono e s.gauge.toFit, s.gauge.close⟩
  mark := p.mono e s.mark
  price := s.price
  close := s.close
  edit n := h.hotter e (s.edit n)
  support n := h.hotter e (s.support n)

include p

theorem add [RawTheory] (t : RangeOK i.y z)
    (s : o.Live z R m u x) (e : o.Change R (number u) (Studio.alpha u) y) :
    o.Live z R m u (x+y) where
  gauge := ⟨s.gauge.toFit.add e.edit.toFit, by
    rw [Prod.fst_add, add_sub_right_comm]
    exact s.gauge.close.add (e.edit.price.mono t.distance)⟩
  mark := p.add s.mark e.mark
  price := s.price.add e.price
  close := by
    rw [Prod.fst_add, add_sub_right_comm]
    exact s.close.add e.edit.price
  edit {a q} n := by
    by_cases z : y.1 a q = 0
    · exact s.edit (by simpa [z] using n)
    · exact e.edit.support z
  support {a θ q} n := by
    by_cases z : y.2 a (θ, q) = 0
    · exact s.support (by simpa [z] using n)
    · exact e.support z

theorem entry (h : Gauge i z R o.venue (number u) m.g) : o.Live z R m u (m.g, 0) where
  gauge := h
  mark := p.zero u
  price := .zero
  close := by simp
  edit n := (n rfl).elim
  support n := (n rfl).elim

end Clinic.Live

/-! ### Bids into requests -/

@[reducible]
def dose (u v : Play.Beat) (k : Seat) (q : ℝ) : Dose :=
  ⟨number u, number v, Studio.alpha v, k, q⟩

open Grade.Studio

variable {q : ℝ} {U : Set Pt} {X : Field}

theorem surface
    (b : (arena i R).MatBid (pace i) u U q X) : Surface i X where
  symm := b.symm
  real a x j k := congrArg (fun m : KM => m j k) (b.color a x)
  deck d := by
    funext x
    rw [Rotate.Iso.pull, b.carries d, Rotate.Iso.unmat_mat]

variable [Camera]

namespace Layout

variable (h : Layout i R w)
include h

section
variable {B C : Type} [Zero B] [Arcs B] [Prices B] [Reps B C]
    {act : Rotate.Iso → B → B} {f : Sky → Pt → B}
    (b : (arena i R).Bid act (pace i) u U q f)
include b

theorem location {a x} (n : f a x ≠ 0) :
    ∃ p ∈ (arena i R).zone, p ∈ U ∧ i.ann.pocketChart p = x := by
  obtain ⟨p, hp, rfl⟩ := h.represent (b.scan n)
  exact ⟨p, hp, b.region hp n, rfl⟩

theorem uniform : UniformZ (whisper i.y) (Function.uncurry f) :=
  ⟨b.lifts, h.grown b.active (fun _ _ => not_imp_comm.mp b.scan)⟩

theorem demand {k j}
    (loc : U ⊆ (arena i R).route (seats i R) u v (j, k))
    (d : Settings i z (dose u v k q)) :
    Demand i z R (dose u v k q) j f where
  toSettings := d
  active := b.active
  width := h.uniform b
  price := price_pi_iff.mpr fun a => price_pi_iff.mpr (b.price a)
  support n := by
    obtain ⟨p, -, hp, rfl⟩ := h.location b n
    exact h.sleeve (loc hp)
end

theorem scroll {k j f}
    (b : (arena i R).JetBid (pace i) u ((arena i R).route (seats i R) u v (j, k)) q f)
    (d : Settings i z (dose u v k q)) :
    Scroll i z R (dose u v k q) j f where
  toDemand := h.demand b Subset.rfl d
  deck d x := (b.carries d x).symm

variable [RawTheory]

theorem nice (b : (arena i R).MatBid (pace i) u U q X) (a x) : Cal.niceM (X a) x :=
  fun i j => ⟨_, (RawTheory.uniform_matrix.mp ((h.uniform b.toBid).freeze a) i j).hol x⟩

theorem quality (b : (arena i R).MatBid (pace i) u U q X) :
    (arena i R).Quality X where
  symm _ _ _ := .of_forall (b.symm _)
  nice _ _ _ := h.nice b _ _

open Filter EE.Spot in
theorem outside_div [Cal.ZoomTheory] (b : (arena i R).MatBid (pace i) u U q X)
    (g : Ext.MF) (a x) (n : x ∉ hall i) : Raw.div g (X a) x = 0 := by
  have z : X a =ᶠ[Cal.hood x] fun _ => 0 :=
    Filter.eventually_of_mem (h.outside n) fun _ n => by_contra fun nz => n (b.scan nz)
  rw [Raw.div, divDen, dm_congr (h.nice b _ _) z, dm_const, Cal.hood_self z]
  funext k; simp [EE.divDen]

theorem edit (uv : u ≤ v)
    (b : (arena i R).MatBid (pace i) u ((arena i R).edit u v) q X)
    (p : premium i.y ≤ q) : Edit i R (number v) (alpha v) X where
  toSurface := surface b
  active := h.mono uv b.active
  width := (h.uniform b.toBid).mono (by
    change 2.12 * (i.y.f * db i.y.page) ≤ _
    xpay i.y.pos [])
  price := Price.mono (price_pi_iff.mpr fun a => price_pi_iff.mpr (b.price a)) p
  support n := by
    obtain ⟨_, hp, ⟨-, m⟩, rfl⟩ := h.location b.toBid n
    exact h.hot hp m

end Layout

section Floors

variable (i) (R)

def lo (u v : Play.Beat) : Pass → K
  | .deep => (arena i R).spanAt 0 0.15
  | .shallow => (arena i R).railing (mid u v)

def hi (v : Play.Beat) : Pass → K
  | .deep => (arena i R).spanAt 0 0.2
  | .shallow => (arena i R).railing v

omit [Camera] in
theorem floors (uv : u < v) (j) : Floors i R (lo i R u v j) (hi i R v j) := by
  cases j with
  | deep =>
    left
    exact ⟨rfl, rfl⟩
  | shallow =>
    right
    refine ⟨_, _, ?_, rail_strict (mids uv).2, ?_, rfl, rfl⟩
    · unfold rail; exact le_add_of_nonneg_right (mid _ _).property.1
    · unfold rail; linarith only [v.property.2]

variable {i R} {j : Pass}

theorem Layout.level_eq (h : Layout i R w) {p} (z : p ∈ (arena i R).zone) :
    i.h.level (i.ann.pocketChart p) = p 2 :=
  h.level z

theorem Layout.goal (h : Layout i R w) {p}
    (m : p ∈ (arena i R).goal j v) :
    i.ann.pocketChart p ∈ Therapy.floor i (hi i R v j) := by
  have z : p ∈ (arena i R).zone := by cases j <;> exact m.1
  refine ⟨h.sees z, ?_⟩
  rw [h.level_eq z]
  cases j <;> exact m.2

theorem Layout.shield [Cal.ZoomTheory] [RawTheory] (h : Layout i R w)
    (uv : u < v) {k g Q}
    (b : (arena i R).MatBid (pace i) u ((arena i R).lane (seats i R) u v k) q X)
    (d : Settings i z (dose u v k q))
    (goal : Q ∈ Icc (q + 10*buffer i.y) (q + 1000*buffer i.y))
    (vac : Paid (hall i) (vacuumFee i.y) (fun w => Raw.E i.h.lam (g w)))
    (div : Paid ((arena i R).guard j u v) Q
      ((arena i R).atPt (Counter.div g X))) :
    Shield i z R g (dose u v k q) (lo i R u v j) (hi i R v j) Q X where
  toDemand := h.demand b.toBid (fun _ m => m.2) d
  toSurface := surface b
  floor n := by
    obtain ⟨_, z, ⟨m, -⟩, rfl⟩ := h.location b.toBid n
    rw [h.level_eq z]
    refine Fuzzy.trans (.of_le ?_) m.2
    have t := K.real_strictMono.monotone (show 3 ≤ rail u from le_add_of_nonneg_right u.property.1)
    rw [map_ofNat] at t
    exact mul_le_mul_of_nonneg_right t (h.pos _).le
  floors := floors i R uv j
  goal := goal
  vacuum a x m := vac a x m.1
  div a x f := by
    by_cases z : x ∈ hall i
    · obtain ⟨p, t, rfl⟩ := h.represent z
      refine div a p ⟨t, ?_⟩
      rw [← h.level t]
      cases j <;> exact f
    · rw [h.outside_div b _ _ _ z]
      exact .zero

end Floors

section
omit [Camera]

theorem settings {k} (uv : u < v) (p : q ∈ Icc (floorPrice i.y) (ceiling z)) :
    Settings i z (dose u v k q) :=
  ⟨number_bounds _, number_bounds _, number_mono uv, ⟨alpha_low v, (alpha_ok v).2⟩, p.1, p.2⟩

/-! ### Prices -/

namespace RangeOK

variable (t : RangeOK i.y z)
include t

/-- Bids fall in this interval. -/
theorem range {q} (hq : q ∈ Icc (stake i z).low (stake i z).high) :
    Icc (expo (stake i z) q) (q + media i.y) ⊆ Icc (floorPrice i.y) (ceiling z) := by
  apply Icc_subset_Icc
  · exact t.floor.trans (sub_le_sub_right hq.1 _)
  · have b := t.ok
    have m : 0 < media i.y := (mul_pos (by norm_num) (b.pos.trans_le b.step)).trans_le b.b
    change _ ≤ 9.71*z.year.P 2
    have hi : q ≤ 9.69*z.year.P 2 := hq.2
    linarith only [hi, m, t.cost]

end RangeOK

section
omit [Request] [Design] [Forecast] [Zoom]

structure Agreement (c : Stakes) (q : ℝ) : Prop where
  shield (j) : wage c q j - c.b ∈ Icc (expo c q) (q+c.m)
  need (j) : ward c q j - c.b ∈
    Icc (wage c q j - c.b + 10*c.b) (wage c q j - c.b + 1000*c.b)
  deep (j) : ward c q j - 5*c.b ≤ ward c q j - c.b - c.b
  pay (j) : wage c q j - 5*c.b ≤ wage c q j - c.b - 2*c.b
  see (j) : expo c q ≤ wage c q j - c.b - 2*c.m - c.m
  adopt : q-2*c.b ∈ Icc (expo c q) (q+c.m)
  addition : q+2000*c.b ≤ q-2*c.b + 5000*c.b
  read : expo c q ≤ q-2*c.b-c.b-c.m
  scroll : expo c q ∈ Icc (expo c q) (q+c.m)
  extra : q+2*c.m ≤ expo c q + 100*c.m
  accuracy : expo c q + c.step ≤ expo c q - 2*c.m + 100*c.m

theorem agreement {c : Stakes} (h : c.Ok) (q) : Agreement c q := by
  constructor
  all_goals
    try intro j; cases j
  all_goals
    try simp only [wage, ward, margin, expo, mem_Icc]
    (try constructor) <;> linarith only [h.pos, h.step, h.b]

end

end

/-! ### Realize counter terms -/

namespace Clinic.Funded
variable [E.Size] [RawTheory] [Cal.ZoomTheory] {o : Clinic i} {m : Mission i}
    {h : Layout i R w}
    (t : RangeOK i.y z)
    (f : o.Funded z R m h)
    (th : Therapy o z R)
include t th f

theorem opens :
    (o.counter z R m).Opens h.toReady (seats i R) (stake i z) where
  mono e s := Live.mono h f.toPermits e s
  credit := f.credit
  lambda := f.lambda
  nominal := f.nominal
  venue := f.venue
  quality b := h.quality b
  shield q hq {j u v} k uv {X} b div x live := by
    have s := agreement t.ok q
    have price := t.range hq (s.shield j)
    have ask := h.shield uv b (settings uv price) (s.need j) f.fee_paid div
    obtain ⟨y, change, deal⟩ := th.shield ask x live.toPatient
    have alive := Live.add f.toPermits t live change
    have lens := f.lens alive live deal.light
    exact ⟨_, alive,
      fun a p hp => (deal.goal a _ (h.goal hp)).mono (s.deep j),
      fun a p hp => (deal.price a _ (h.sees hp)).mono (s.pay j),
      fun a p hp => (lens.price a p hp).mono (s.see j)⟩

  scroll q hq {u v} k uv {X} b x live := by
    have s := agreement t.ok q
    have ask := h.scroll b (settings uv (t.range hq s.scroll))
    obtain ⟨y, change, deal⟩ := th.scroll ask x live.toPatient
    have alive := Live.add f.toPermits t live change
    have lens := f.lens alive live deal.light
    refine ⟨_, alive, fun a p hp => (deal.price a _ (h.sees hp)).mono s.extra, ?_⟩
    intro a p hp
    refine price_pi_iff.mpr fun k => ?_
    have shot := deal.goal a p (h.band hp) (h.sees hp) k
    have join := ((lens.linear a p hp k).mono s.accuracy).add shot
    rw [sub_add_sub_cancel] at join
    simpa using! join.re
  adopt q hq {u v} uv {X} b x live := by
    have s := agreement t.ok q
    have price := t.range hq s.adopt
    have curr := Live.mono h f.toPermits uv.le live
    have change : o.Change R (number v) (alpha v) (X, 0) :=
      ⟨h.edit uv.le b (t.minimum.trans price.1), f.zero v, .zero, fun n => (n rfl).elim⟩
    have alive := Live.add f.toPermits t curr change
    obtain ⟨response, light⟩ := f.lip alive curr (by simp) price.2 (by
      simp only [Prod.fst_add, add_sub_cancel_left]
      exact price_pi_iff.mpr fun a => price_pi_iff.mpr (b.price a))
    have lens := f.lens alive curr light
    exact ⟨_, alive, rfl,
      fun a p hp => (response a _ (h.sees hp)).mono s.addition,
      fun a p hp => (lens.price a p hp).mono s.read⟩

/-- Reach high price at full roof. Inputs are in the Cartesian
prices but tested through pocket coordinates. -/
theorem reach [F.PouchTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
    [Locate] [StaffTheory] [PocketTheory]
    [Room.Radial.Theory] [IntegrationTheory] [GenericAPI.BoundTheory]
    (swap : Swap h.toReady)
    (entry : Gauge i z R o.venue (number 0) m.g)
    (start : Paid ((arena i R).watch 0) (ingress i.y)
      ((arena i R).atPt (o.out (m.g, 0)).eff))
    (aim : Paid ((arena i R).watch 0) (ingress i.y) (o.report m (m.g, 0))) :
    ∃ x, o.Live z R m 1 x ∧
      Paid ((arena i R).watch 1) (9.67*z.year.P 2) ((arena i R).atPt (o.out x).eff) ∧
      Paid ((arena i R).watch 1) (9.67*z.year.P 2) (o.report m x) := by
  have b : 0 < buffer i.y := t.ok.pos.trans_le t.ok.step
  have bn : 10000*buffer i.y ≤ media i.y := t.ok.b
  obtain ⟨x, live, pay, jet⟩ := (f.opens t th).reach (v := 1) (h.allows t.toTabs h.cover) swap
    (Live.entry f.toPermits entry)
    (fun a p hp => (start a p hp).mono t.start)
    (fun a p hp => (aim a p hp).mono <| show low i.y - 5*media i.y ≤ _ from by
      linarith only [b, bn, t.start])
    (by exact (show (0 : ℝ) < 1 by norm_num))
  exact ⟨x, live,
    fun a p hp => (pay a p hp).mono <| show _ ≤ 9.69*z.year.P 2 - buffer i.y from by
      linarith only [b, bn, t.cost],
    fun a p hp => (jet a p hp).mono <| show _ ≤ 9.69*z.year.P 2 - 5*media i.y from by
      linarith only [b, bn, t.cost]⟩

end Clinic.Funded

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade
