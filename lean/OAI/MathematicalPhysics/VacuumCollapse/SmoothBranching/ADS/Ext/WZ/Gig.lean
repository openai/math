module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Coupon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusCore

/-!
# Leading responses on a tile

Optical correction in the compact iteration (ADS breact).

We focus on one wing and one correction (a group of markers, identified by
an address). Run the era in isolation: one pen with three axes (hard, mask,
tile), followed by tone. The phase zone here consists of all momentums of
exact price zero.

* `GigTheory`: certificate for the leading responses. In particular:
* `Gig.Single`: after hard and mask, subtract the linear terms. At the
  degree of a single, we get exactly the coupon (including for optics,
  with all powers of the canonical adjustment and the bare contribution),
  with the averaged gain trace-adjusted. The through value at this degree
  is exactly the slow mean.
* `Gig.Heat`: on a charged address. At the joint degree we compute the
  through Hamiltonian in terms of a response Z after hard and mask,
  and an exactly quadratic crossed flux from actual tile and tone
  generators.
* Width leases: a sharp law for capturing responses on pose
  trajectories, together with their song. Also a snapshot with
  the price and illumination credentials.
* Support and pricing: in particular what happens if the vacuum
  single responses are tiny. Then we can price Z as tiny off coverage,
  despite possible leakage through the slower axes.

The responses W, Z themselves have direct definitions: they
are actual through coefficients (with the linear term subtracted)
after hard and mask, at the requested shifts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pen Credit
open Tone (Tick)
open Rotate (Iso)
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Forecast]

/-- Fee allowance at either leading degree. -/
abbrev Gig.fee (y : Year) : ℝ := y.x * c 155.9

/-- Regularity width. -/
abbrev Gig.width (y : Year) : ℝ := y.x * c 155.5

/-- Small width sacrifice for capturing at pose. -/
abbrev Gig.tip (y : Year) : ℝ := y.x / y.menu.v 244.75

section
variable [Zoom]

/-- One pen in a venue and one address. -/
structure Gig (e : Venue) where
  cell : Year.Cell
  a : Addr e.y

/-- Profile in spectator, tone shifts, tile shift. -/
abbrev Report (M : Type) := K → Dials → Clock Tick → M

namespace Report

variable {X Y : Type} (F : Report (X → Y))

abbrev joint : K × Dials × Clock Tick × X → Y :=
  fun (v, θ, t, z) => F v θ t z

/-- Slow mean: tile first, then tone. -/
def mean [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y] (v : K) : X → Y :=
  Clock.mean fun z => Clock.mean (Function.uncurry (F v z.1)) z.2

end Report

/-- Nominal Hamiltonian. -/
def Gig.Q (e : Venue) (v : K) : OH :=
  fun z => (z.2 ⬝ᵥ ((e.nom v z.1)⁻¹ *ᵥ z.2) : K)

/-- One eighth of contracted momentum Hessian. -/
def Gig.trace (e : Venue) (v : K) : OH → OH :=
  Avg.trace (fun i j z => e.nom v z.1 i j)

namespace Gig
variable {e : Venue} (g : Gig e)

abbrev gear := e.gear g.cell
abbrev key := e.y.key g.cell
abbrev charge := g.a.rate g.cell
abbrev slot := g.a.key g.cell
abbrev ink (f : Item e.y) := Item.ink g.a f
abbrev hot := g.a.task = .heat

/-- Face value of each polarity. -/
def value (w : ℝ) : ℝ :=
  if g.a.task.solo then w + 2 * e.y.fare e.j false true
  else w + 24 * e.y.p e.j

/-- Eligibility. No mirror is required to invoke a gig. -/
structure Play (l : Lease) (w : ℝ) (f : Item e.y) : Prop where
  ok : e.OK
  active : g.cell ∈ e.active e.j
  lease : l.Good e.y e.j
  eligible : f.Eligible e.desk l g.gear.tiled g.cell g.a w

abbrev d := e.degree g.cell g.a
abbrev twin := g.d false + g.d true
abbrev board := e.trial g.cell
abbrev tune := g.board.plan.tune

abbrev leaf : g.board.plan.Leaf := ⟨.now, g.cell, Finset.mem_singleton_self _⟩
abbrev hard : g.tune.Note := g.leaf.seat.hard
abbrev mask : g.tune.Note := g.leaf.seat.mask
abbrev tile : g.tune.Note := g.leaf.seat.tile
abbrev tone : g.tune.Note := g.board.note
abbrev cut := Set.Iic g.mask

/-- Activate the tone and tile shifts. -/
def atClocks (θ : Dials) (t : Clock Tick) : Clocks g.tune.key :=
  Function.update (Function.update (0 : Clocks g.tune.key) g.tone θ) g.tile t

/-! ## Width leases on actual pose trajectories -/

/-- Enter via pose and evaluate at the *actual* hit. `X` is the
adjusted tone shift at that hit. -/
structure Probe (l : Lease) (v : K → K) (X : K → Dials)
    (t : K → Clock Tick) (x : K → K4) : Prop where
  v_arc : Arc v
  X_arc : Arc X
  x_arc : Arc x
  v_small : Set.MapsTo v delta (disc (l.S + tip e.y) (v 0))
  X_small : Set.MapsTo X delta (disc (e.y.aim e.j 135000) (X 0))
  x_small : Set.MapsTo x delta (disc (l.S + tip e.y) (x 0))
  pose : ∃ (i : Bool) (z : K → K) (a : K → DSL.Coord K),
    Arc z ∧ Arc a ∧
    Set.MapsTo z delta (disc (l.u + tip e.y) (z 0)) ∧
    Set.MapsTo a delta (disc (l.S / 2) (a 0)) ∧
    ∀ r ∈ delta,
      let wing := (e.stave g.cell (v r)).wing i
      Stave.Bright (wing.chart.light (a r)) ∧
      x r = wing.hit (z r) (a r) ∧
      t r 0 = Wing.sign i * (z r - wing.theta (a r).1)

abbrev sings (e : Venue) (l : Lease) (r : Rate e.y) (v : K) (x : K4) :=
  Tuning.Song (e.tone v) e.badge (l.keys e.y) (l.air v) r x

/-- Sharp capture of a vacuum profile. -/
structure Cloth (l : Lease) (r : Rate e.y) (price : ℝ) (F : Report MF) : Prop where
  uniform : UniformZ (width e.y) F.joint
  pay (v θ t x) : Price price (F v θ t x)
  tone (v t) : PeriodicZ fun θ => F v θ t
  tile (v θ) : PeriodicZ (F v θ)
  untiled : g.gear.tiled = false → ∀ v θ t, F v θ t = F v θ 0
  song (v t x i j) : sings e l r v x fun X => F v (X - (e.tone v).shift x) t x i j
  arc {v X t x} : g.Probe l v X t x →
    Arc (fun s => F (v s) (X s - (e.tone (v s)).shift (x s)) (t s) (x s))

/-- Sharp capture of an optical profile. -/
structure Silk (l : Lease) (r : Rate e.y) (price : ℝ) (F : Report OH) : Prop where
  well : Avg.Well (width e.y) (Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ zone) F.joint
  pay (v θ t z) : z ∈ zone → Price price (F v θ t z)
  tone (v t z) : z ∈ zone → PeriodicZ fun θ => F v θ t z
  tile (v θ z) : z ∈ zone → PeriodicZ fun t => F v θ t z
  untiled : g.gear.tiled = false → ∀ v θ t z, z ∈ zone → F v θ t z = F v θ 0 z
  song (v t z) : z ∈ zone → sings e l r v z.1 fun X => F v (X - (e.tone v).shift z.1) t z
  arc {v X t x} {p : K → K4} : g.Probe l v X t x →
    Arc p → ExactPrice 0 (p 0) →
    Set.MapsTo p delta (disc (e.y.aim e.j 130000) (p 0)) →
    Arc (fun s => F (v s) (X s - (e.tone (v s)).shift (x s)) (t s) (x s, p s))

/-- Optics conjugation symmetry and covariance under jumps. -/
structure Reflected (e : Venue) (F F' : Report OH) : Prop where
  star (v θ t z) : z ∈ zone → conj (F v θ t z) = F' v θ t z
  jump {v v' u n} : e.group.Jump v v' u n →
    let i := Iso.az u n
    ∀ θ t z, z ∈ zone → F v' θ t (i.pos z.1, i.m *ᵥ z.2) = F v θ t z

/-! ## Actual responses at the hard-mask cut -/

variable [Press]

abbrev snap := e.snap g.cell

abbrev slip (f : Item e.y) (neg : Bool) (v : K) (θ : Dials) (t : Clock Tick) :
    Slip (Print.staff e.y.menu) where
  k := g.key
  snap := g.snap v
  Λ := e.Λ
  venue := e.nom.cx v
  solo := g.a.task.solo
  batch := g.a.batch.2
  neg := neg
  drum := e.drum g.cell
  ink := g.ink f v θ
  ct := t 0

variable [Chief]

abbrev score := (e.trialCast g.cell).score
abbrev request (f : Item e.y) := (e.trialCast g.cell).ink (e.sample g.a f)

def slow (F : K → GO g.tune.key) : Report OH :=
  fun v θ t => freeze (F v) (g.atClocks θ t)

section
variable (f : Item e.y)

/-- Vacuum single response. -/
def Vac (neg : Bool) : Report MF :=
  fun v θ t => freeze
    ((g.score v).reaction (g.request f v) g.cut (g.d neg)) (g.atClocks θ t)

/-- Optical single response, already trace adjusted. -/
def W (neg : Bool) : Report OH :=
  g.slow fun v => (g.score v).trailing (g.request f v) g.cut (g.d neg)

/-- Optical response in twin degree. -/
def Z : Report OH :=
  g.slow fun v => (g.score v).trailing (g.request f v) g.cut g.twin

/-- Hard-mask mean accumulated hard optical gain. -/
def V (neg : Bool) : Report OH :=
  g.slow fun v => Clocks.before g.cut
    (∑ ℓ ∈ Finset.range (g.d neg).size, (g.score v).flux (g.request f v) g.hard ℓ (g.d neg))

/-- Contribution from the bare Hamiltonian. -/
def Bare (neg : Bool) : Report OH :=
  g.slow fun v => Clocks.before g.cut ((g.score v).trailing (g.request f v) ∅ (g.d neg))

/-- Actual two-step terms for the crossed flux. -/
def tremor (v : K) : Tone.Tremor where
  tileW neg z := (g.score v).ham (g.request f v) g.cut (g.d neg)
    (g.atClocks z.1 z.2.1, z.2.2)
  tileG neg z := (g.score v).generator (g.request f v) g.tile 0 (g.d neg)
    (g.atClocks z.1 z.2.1, z.2.2)
  toneW neg z := (g.score v).ham (g.request f v) (Set.Iio g.tone) (g.d neg)
    (g.atClocks z.1 0, z.2)
  toneG neg z := (g.score v).generator (g.request f v) g.tone 0 (g.d neg)
    (g.atClocks z.1 0, z.2)

abbrev item := e.item g.cell g.a f

end

/-! ## Results -/

structure Single (l : Lease) (w : ℝ) (f : Item e.y) (neg : Bool) : Prop where
  vac : g.Cloth l (g.charge neg) (g.value w - fee e.y) (g.Vac f neg)
  W : g.Silk l (g.charge neg) (g.value w - fee e.y) (g.W f neg)
  V : g.Silk l (g.charge neg) (g.value w - fee e.y) (g.V f neg)
  bare : g.Silk l (g.charge neg) (g.value w - fee e.y) (g.Bare f neg)

  coupon (v θ t) : ∃ (c : Coupon (g.slip f neg v θ t)) (view : c.View),
    c.Good ∧ view.Valid zone ∧
    g.Vac f neg v θ t = c.vac ∧
    Set.EqOn (g.Bare f neg v θ t) c.bare zone ∧
    Set.EqOn (g.V f neg v θ t) view.mean zone
  covered (v θ t z) : z ∈ zone → g.W f neg v θ t z ≠ 0 →
    (g.slip f neg v θ t).covered z.1

  euler (v θ t z) : z ∈ zone → OpticK.EulerGerm 2 (g.V f neg v θ t) z
  trace (v θ t z) : z ∈ zone →
    g.W f neg v θ t z = g.Bare f neg v θ t z + g.V f neg v θ t z -
      Q e v z * trace e v (g.V f neg v θ t) z

  finalE (v x) :
    ((e.trialCast g.cell).coeff (e.sample g.a f) (g.d neg)).1 v x =
    (g.Vac f neg).mean v x
  finalH (v z) : z ∈ zone →
    ((e.trialCast g.cell).coeff (e.sample g.a f) (g.d neg)).2 v z =
    (g.W f neg).mean v z

structure Mirror (f : Item e.y) (neg : Bool) : Prop where
  star (v θ t x i j) : conj (g.Vac f neg v θ t x i j) = g.Vac f (!neg) v θ t x i j
  jump {v v' u n} : e.group.Jump v v' u n →
    let i := Iso.az u n
    ∀ θ t x, g.Vac f neg v' θ t (i.pos x) = i.mat (g.Vac f neg v θ t x)
  W : Reflected e (g.W f neg) (g.W f (!neg))
  V : Reflected e (g.V f neg) (g.V f (!neg))
  bare : Reflected e (g.Bare f neg) (g.Bare f (!neg))

structure Heat (l : Lease) (w : ℝ) (f : Item e.y) : Prop where
  Z : g.Silk l 0 (2 * g.value w - fee e.y) (g.Z f)
  mirror : f.Mirror e.group → Reflected e (g.Z f) (g.Z f)
  flux (v z) : z ∈ zone →
    (g.item f).2 v z = (g.Z f).mean v z + (g.tremor f v).flux z

  regular (v) : (g.tremor f v).Regular (width e.y) (g.value w - fee e.y) zone
  solves (v neg z) : z ∈ zone →
    Tone.Solves (Tone.nearCone (Tone.room e.y e.j) (Q e v) z) (Q e v)
      ((g.tremor f v).toneW neg) ((g.tremor f v).toneG neg)
  strip (v neg z) : z ∈ zone →
    Tone.ToneStrip (Tone.room e.y e.j) (e.tone v) e.badge g.slot neg z
      ((g.tremor f v).toneG neg)
  tile (v neg θ z) (φ : K4 → K) : z ∈ zone →
    let p : Tone.Pulse := ⟨g.gear.pitch, φ⟩
    Hol φ (disc p.room z.1) →
    (∀ x ∈ disc p.room z.1, ∀ h, difZ φ x h = (e.stave g.cell v).sail.freq x ⬝ᵥ h) →
    (∀ q ∈ Tone.nearCone p.room (Q e v) z, NearZ q {r | (e.glass g.cell v).χT r = 1}) →
    Tone.TileSolves p (Q e v) z (freeze ((g.tremor f v).tileW neg) θ)
      (freeze ((g.tremor f v).tileG neg) θ)

abbrev tiny (w : ℝ) (f : Item e.y) (G : ℝ) (v : K) : Prop :=
  ∀ neg θ t x, Price (g.value w + G) (g.Vac f neg v θ t x)

/-- If vacuum single responses are tiny, so is the metric feedback
to the tile, and the twin response gains in price off coverage. -/
structure Boost (w : ℝ) (f : Item e.y) (G : ℝ) (v : K) : Prop where
  feedback (neg θ t z) : z ∈ zone →
    Price (g.value w + G - fee e.y)
      ((g.tremor f v).tileW neg (θ, t, z) - g.W f neg v θ t z)
  off (neg θ t z) : z ∈ zone → ¬ (g.slip f neg v θ t).covered z.1 →
    Price (2 * g.value w + G - fee e.y) (g.Z f v θ t z)

/-! ## Credentials of a snapshot -/

abbrev liberated (b : Parcel.Case) := (g.snap (b.2 ())).free
abbrev tileClock (θ : Clocks g.tune.key) := θ g.tile 0

structure Theater where
  H : Score.Hall (Stamp e.toParcel) ℕ Unit
  L : Score.Lines g.tune (Stamp e.toParcel) ℕ Unit
  G : Score.Cuts g.tune (Stamp e.toParcel) ℕ Unit
  k : Score.Inputs g.tune (Stamp e.toParcel) ℕ Unit
  τ : Logic.Tariff (Stamp e.toParcel)

abbrev cost (e : Venue) := e.y.x * c 155

structure Theater.Admitted (w : ℝ) (f : Item e.y) (s : g.Theater) : Prop where
  played : s.H.Played s.L s.G s.k
  price : s.H.PricePlan s.τ (cost e)
  funds (b) : (s.k b).Funds s.τ (cost e)
  single (neg) : g.d neg ≠ 0 ∧ g.d neg ∈ s.τ.D ∧
    g.value w - fee e.y / 2 ≤ s.τ.p (g.d neg)
  twin : g.hot → g.twin ≠ 0 ∧ g.twin ∈ s.τ.D ∧
    2 * g.value w - fee e.y / 2 ≤ s.τ.p g.twin
  score (b) : s.H.score s.L b = g.score (b.2 ())
  request (b) : s.k b = g.request f (b.2 ())

  lead (b) : (s.k b).lead = (g.liberated b).nominal
  port (b) : s.H.Ω b = zone
  wide : Avg.Wide (g.key.w 10) zone
  illum (b) : (g.liberated b).IllumAt g.key g.gear zone
  hard : AxisVisible g.key g.liberated .hard g.tileClock s.H.D (s.G ∅) g.hard (s.L g.hard).pilot
  mask : AxisVisible g.key g.liberated .mask g.tileClock s.H.D (s.G ∅) g.mask (s.L g.mask).pilot

/-! ## The contract -/

structure Success (l : Lease) (w : ℝ) (f : Item e.y) : Prop where
  single (neg) : g.Single l w f neg
  mirror : f.Mirror e.group → ∀ neg, g.Mirror f neg
  heat : g.hot → g.Heat l w f
  boost : g.hot → ∀ G v, g.tiny w f G v → g.Boost w f G v
  theater : ∃ s : g.Theater, Theater.Admitted g w f s

def Valid (f : Item e.y) := ∃ l w, g.Play l w f

/-- A relation transferred to single responses. -/
structure Linear (neg : Bool) {I : Type} [Fintype I] (c : I → KC) (f : I → Item e.y)
    (v : K) (θ : I → Dials) (t : Clock Tick) : Prop where
  vac (x) : ∑ i, c i • g.Vac (f i) neg v (θ i) t x = 0
  W (z) : z ∈ zone → ∑ i, c i * g.W (f i) neg v (θ i) t z = 0
  V (z) : z ∈ zone → ∑ i, c i * g.V (f i) neg v (θ i) t z = 0
  bare (z) : z ∈ zone → ∑ i, c i * g.Bare (f i) neg v (θ i) t z = 0

end Gig
end

variable [Press] [Chief]

class GigTheory : Prop where
  success [Zoom] {e : Venue} {g : Gig e} {l w f} :
    g.Play l w f → g.Success l w f
  linear [Zoom] {e : Venue} (g : Gig e) (neg) {I : Type} [Fintype I]
    {c : I → KC} {f : I → Item e.y} {v : K} {θ : I → Credit.Dials} :
    (∀ i, g.Valid (f i)) →
    (∀ j b, ∑ i, c i • g.ink (f i) v (θ i) j b neg = 0) →
    ∀ t, g.Linear neg c f v θ t

variable [Zoom]

namespace Gig

export GigTheory (linear)
namespace Play
export GigTheory (success)
end Play

/-! ## Access lemmas -/

/-! ### Order of the four notes -/

variable {e : Venue}

section
omit [Press] [Chief]
variable (g : Gig e)

open Set

theorem leaf_unique (i) : i = g.leaf := by
  rcases i with ⟨_|_, c, h⟩
  · exact (Finset.notMem_empty _ h).elim
  have : c = g.cell := Finset.mem_singleton.mp h
  subst c; rfl

theorem notes (a) : a = g.hard ∨ a = g.mask ∨ a = g.tile ∨ a = g.tone := by
  cases a using g.board.plan.noteCases with
  | pen i j =>
    rw [g.leaf_unique i]
    fin_cases j
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  | guest h => cases h
  | tone h j =>
    have : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    subst j; exact .inr (.inr (.inr rfl))

theorem hard_mask : g.hard < g.mask := g.leaf.seat.hard_lt_mask
theorem mask_tile : g.mask < g.tile := g.leaf.seat.mask_lt_tile
theorem hard_tile : g.hard < g.tile := g.leaf.seat.hard_lt_tile
theorem tile_tone : g.tile < g.tone := Tune.Item.lt_of_packet (g.leaf.lt_tone g.board.rings)

theorem hard_first : Iio g.hard = ∅ := by
  refine eq_empty_of_forall_notMem fun a => ?_
  rcases g.notes a with rfl|rfl|rfl|rfl
  · exact lt_irrefl g.hard
  · exact g.hard_mask.not_gt
  · exact g.hard_tile.not_gt
  · exact (g.hard_tile.trans g.tile_tone).not_gt

theorem mask_second : Iio g.mask = Iic g.hard := g.leaf.seat.hard_mask.symm
theorem tile_third : Iio g.tile = g.cut := g.leaf.seat.mask_tile.symm

theorem tone_fourth : Iio g.tone = Iic g.tile := by
  refine Subset.antisymm (fun a ha => ?_) (fun _ ha => lt_of_le_of_lt ha g.tile_tone)
  rcases g.notes a with rfl|rfl|rfl|rfl
  · exact g.hard_tile.le
  · exact g.mask_tile.le
  · exact le_refl g.tile
  · exact (lt_irrefl g.tone ha).elim

theorem tone_last : Iic g.tone = univ := by
  refine eq_univ_of_forall fun a => ?_
  rcases g.notes a with rfl|rfl|rfl|rfl
  · exact (g.hard_tile.trans g.tile_tone).le
  · exact (g.mask_tile.trans g.tile_tone).le
  · exact g.tile_tone.le
  · exact le_refl g.tone

theorem at_tile (θ t) : g.atClocks θ t g.tile = t := Function.update_self ..

theorem at_tone (θ t) : g.atClocks θ t g.tone = θ := by
  erw [atClocks, Function.update_of_ne g.tile_tone.ne', Function.update_self]

end

/-! ### Mean values of single responses -/

variable {g : Gig e} {f : Item e.y} {l : Lease} {w : ℝ}

theorem Success.itemE (h : g.Success l w f) (hg : ¬g.hot) (v x) :
    (g.item f).1 v x = (g.Vac f false).mean v x + (g.Vac f true).mean v x := by
  rw [← (h.single false).finalE, ← (h.single true).finalE]
  unfold item Venue.item Parcel.select
  dsimp only
  rw [ite_eq_right hg]
  rfl

theorem Success.itemH (h : g.Success l w f) (hg : ¬g.hot) (v z) (hz : z ∈ zone) :
    (g.item f).2 v z = (g.W f false).mean v z + (g.W f true).mean v z := by
  rw [← (h.single false).finalH _ _ hz, ← (h.single true).finalH _ _ hz]
  unfold item Venue.item Parcel.select
  dsimp only
  rw [ite_eq_right hg]
  rfl

omit [Press] [Chief] in
theorem Cloth.mute {r p F} (h : g.Cloth l r p F) {v x} (hx : x ∉ l.air v) (θ t) :
    F v θ t x = F v 0 t x := by
  ext i j : 1
  let s := (e.tone v).shift x
  have k := (h.song v t x i j).mute hx
  simpa only [s, add_sub_cancel_right, sub_self] using (k (θ+s)).trans (k s).symm

omit [Press] [Chief] in
theorem Silk.mute {r p F} (h : g.Silk l r p F) {v z} (hz : z ∈ zone) (hx : z.1 ∉ l.air v) (θ t) :
    F v θ t z = F v 0 t z := by
  let s := (e.tone v).shift z.1
  have k := (h.song v t z hz).mute hx
  simpa only [s, add_sub_cancel_right, sub_self] using (k (θ+s)).trans (k s).symm

omit [Press] [Chief] in
theorem Cloth.mean_eq_tile {r p F} (h : g.Cloth l r p F) {v x} (hx : x ∉ l.air v) :
    F.mean v x = Clock.mean (Function.uncurry (F v 0)) x := by
  rw [Report.mean]
  let m := Clock.mean (Function.uncurry (F v 0)) x
  have hu (θ) : Clock.mean (Function.uncurry (F v θ)) x = m :=
    Clock.mean_congr (fun _ => h.mute hx _ _)
  rw [Clock.mean, show (fun θ => Clock.mean (Function.uncurry (F v θ)) x) = _ from funext hu,
    integralZ_const, unitZ_mass, one_smul]

/-! ### Additivity -/

section
omit [Chief] [Press]

theorem Play.valid (h : g.Play l w f) : g.Valid f := ⟨_, _, h⟩

theorem Play.empty (h : g.Play l w f) : g.Play l w 0 :=
  ⟨h.ok, h.active, h.lease, .zero⟩

theorem Play.add {f'} (h : g.Play l w f) (h' : g.Play l w f') :
    g.Play l w (f+f') :=
  ⟨h.ok, h.active, h.lease, Item.Eligible.add h.ok.badge.good.disjoint h.eligible h'.eligible⟩

/-- Loosest lease, used only to check addition here. -/
def broad (e : Venue) : Lease :=
  ⟨e.y.uRich, e.y.aim e.j 150001, e.y.steps, fun _ => Set.univ⟩

theorem Play.to_broad (h : g.Play l w f) {w'} (hw : w' ≤ w) :
    g.Play (broad e) w' f where
  ok := h.ok
  active := h.active
  lease := ⟨h.lease.u_lo.trans h.lease.u_hi, le_rfl, h.lease.S_lo.trans h.lease.S_hi,
    le_rfl, le_rfl, fun _ _ hx => (hx trivial).elim⟩
  eligible := (h.eligible.budget hw).widen ⟨h.lease.u_hi, h.lease.S_hi, h.lease.h, fun _ _ _ => trivial⟩

theorem Valid.empty (h : g.Valid f) : g.Valid 0 :=
  let ⟨_, _, h⟩ := h
  h.empty.valid

theorem Valid.add {f'} (h : g.Valid f) (h' : g.Valid f') : g.Valid (f+f') :=
  let ⟨_, _, h⟩ := h
  let ⟨_, _, h'⟩ := h'
  ((h.to_broad (min_le_left ..)).add (h'.to_broad (min_le_right ..))).valid

end

variable [GigTheory]

private theorem relation_add {f'} (h : g.Valid f) (h' : g.Valid f') (neg v θ t) :
    g.Linear neg (![-1, 1, 1]) (![f+f', f, f']) v (fun _ => θ) t := by
  apply GigTheory.linear
  · intro i
    fin_cases i
    · exact h.add h'
    · exact h
    · exact h'
  · intro j b
    simp [Fin.sum_univ_succ, Gig.ink, Item.ink_add]
    abel

theorem Valid.vac_add {f'} (h : g.Valid f) (h' : g.Valid f') (neg) :
    g.Vac (f+f') neg = g.Vac f neg + g.Vac f' neg := by
  funext v θ t x
  apply neg_add_eq_zero.mp
  simpa [Fin.sum_univ_succ] using (relation_add h h' neg v θ t).vac x

theorem Valid.vac_zero (h : g.Valid 0) (neg) :
    g.Vac 0 neg = 0 := by
  simpa using h.vac_add h neg

theorem Valid.W_add {f'} (h : g.Valid f) (h' : g.Valid f') (neg v θ t z) (hz : z ∈ zone) :
    g.W (f+f') neg v θ t z = g.W f neg v θ t z + g.W f' neg v θ t z := by
  apply neg_add_eq_zero.mp
  simpa [Fin.sum_univ_succ] using (relation_add h h' neg v θ t).W z hz

theorem Valid.W_zero (h : g.Valid 0) (neg v θ t z) (hz : z ∈ zone) :
    g.W 0 neg v θ t z = 0 := by
  simpa using h.W_add h neg v θ t z hz

theorem Valid.V_add {f'} (h : g.Valid f) (h' : g.Valid f') (neg v θ t z) (hz : z ∈ zone) :
    g.V (f+f') neg v θ t z = g.V f neg v θ t z + g.V f' neg v θ t z := by
  apply neg_add_eq_zero.mp
  simpa [Fin.sum_univ_succ] using (relation_add h h' neg v θ t).V z hz

theorem Valid.V_zero (h : g.Valid 0) (neg v θ t z) (hz : z ∈ zone) :
    g.V 0 neg v θ t z = 0 := by
  simpa using h.V_add h neg v θ t z hz

theorem Valid.bare_add {f'} (h : g.Valid f) (h' : g.Valid f') (neg v θ t z) (hz : z ∈ zone) :
    g.Bare (f+f') neg v θ t z = g.Bare f neg v θ t z + g.Bare f' neg v θ t z := by
  apply neg_add_eq_zero.mp
  simpa [Fin.sum_univ_succ] using (relation_add h h' neg v θ t).bare z hz

theorem Valid.bare_zero (h : g.Valid 0) (neg v θ t z) (hz : z ∈ zone) :
    g.Bare 0 neg v θ t z = 0 := by
  simpa using h.bare_add h neg v θ t z hz

section

variable {I : Type} {s : Finset I} {f : I → Item e.y}

omit [Press] [Chief] [GigTheory] in
private theorem valid_map_sum {A : Type} [AddCommMonoid A] {F : Item e.y → A}
    (h : g.Valid 0) (hv : ∀ i ∈ s, g.Valid (f i))
    (z : F 0 = 0) (add : ∀ a b, g.Valid a → g.Valid b → F (a+b) = F a + F b) :
    g.Valid (∑ i ∈ s, f i) ∧ F (∑ i ∈ s, f i) = ∑ i ∈ s, F (f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ⟨h, z⟩
  | @insert i s hi ih =>
    obtain ⟨hs, hF⟩ := ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    have h' := hv i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add _ _ h' hs, hF]
    exact ⟨h'.add hs, rfl⟩

omit [Press] [Chief] [GigTheory] in
theorem Valid.sum (h : g.Valid 0) (hv : ∀ i ∈ s, g.Valid (f i)) :
    g.Valid (∑ i ∈ s, f i) :=
  (valid_map_sum (F := id) h hv rfl (fun _ _ _ _ => rfl)).1

theorem Valid.vac_sum (h : g.Valid 0) (hv : ∀ i ∈ s, g.Valid (f i)) (neg) :
    g.Vac (∑ i ∈ s, f i) neg = ∑ i ∈ s, g.Vac (f i) neg :=
  (valid_map_sum (F := fun f => g.Vac f neg) h hv (h.vac_zero neg)
    (fun _ _ h₁ h₂ => h₁.vac_add h₂ neg)).2

theorem Valid.W_sum (h : g.Valid 0) (hv : ∀ i ∈ s, g.Valid (f i)) (neg v θ t z)
    (hz : z ∈ zone) :
    g.W (∑ i ∈ s, f i) neg v θ t z = ∑ i ∈ s, g.W (f i) neg v θ t z :=
  (valid_map_sum (F := fun f => g.W f neg v θ t z) h hv (h.W_zero _ _ _ _ _ hz)
    (fun _ _ h₁ h₂ => h₁.W_add h₂ _ _ _ _ _ hz)).2

theorem Valid.V_sum (h : g.Valid 0) (hv : ∀ i ∈ s, g.Valid (f i)) (neg v θ t z)
    (hz : z ∈ zone) :
    g.V (∑ i ∈ s, f i) neg v θ t z = ∑ i ∈ s, g.V (f i) neg v θ t z :=
  (valid_map_sum (F := fun f => g.V f neg v θ t z) h hv (h.V_zero _ _ _ _ _ hz)
    (fun _ _ h₁ h₂ => h₁.V_add h₂ _ _ _ _ _ hz)).2

theorem Valid.bare_sum (h : g.Valid 0) (hv : ∀ i ∈ s, g.Valid (f i)) (neg v θ t z)
    (hz : z ∈ zone) :
    g.Bare (∑ i ∈ s, f i) neg v θ t z = ∑ i ∈ s, g.Bare (f i) neg v θ t z :=
  (valid_map_sum (F := fun f => g.Bare f neg v θ t z) h hv (h.bare_zero _ _ _ _ _ hz)
    (fun _ _ h₁ h₂ => h₁.bare_add h₂ _ _ _ _ _ hz)).2

end

end Gig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ
