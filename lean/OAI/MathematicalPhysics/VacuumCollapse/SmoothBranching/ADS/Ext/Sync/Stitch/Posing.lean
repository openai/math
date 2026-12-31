module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon.Width
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Posing

Part of physical dictionary insertion. cf ADS breact 535–1182 (posed windows,
soft terms). We will push a metric response through positions on one wing
to a clock-dependent metric field. Crucially the **mean** of this field
enjoys a sharp radial width even in a tiled wing.

Positions `Pos` here have spectator, offset, chart coordinates. They project
by `place` to `Site`: spectator, tile clock and spacetime. We use:

* the regulator (`Rates`): sharp radius R and through-offset width u
* a veranda V within the wing where we make the response
* packet geometry and the descent via the branch shares of this chart.

Key lemmas, in `Stage`:

* `Print.clear`: publishes a field supported in the veranda with compatible
  periods and deck behavior. We use it for symmetric perturbations of the
  nominal metric (pre-mean, still depending on the tile clock).
* `Clear.width`, `Clear.mean`: width estimates. A field on spectator,
  clock and spacetime that passes our `Clear` tests has good regularity
  after clock mean, even though we cannot claim that width jointly.
  (This uses `Rates.lift_dephase_probe`: carry the tile clock and pick up
  on one bright branch. Note this involves the varying **poses**, not just
  a shift of the coarse phase.)
* `Green.dx`: `Green` regularity is retained by every spacetime derivative
  (assuming the field is holomorphic jointly in its parameters at some
  width). To see it we can differentiate after pulling back to poses and use
  the Jacobian of the wing to read the result. We'll use this for the
  linearized density.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Stitch

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter ZoomCalc
open DSL Ribbon Stave

variable [Zoom]

/-- Spectator, tile clock, spacetime point. -/
abbrev Site := K × K × K4

set_option genSizeOf false
set_option genInjectivity false

/-- Geometric part of the venue: one wing family and its ready credentials. -/
structure Stage where
  r : Gear
  side : Bool
  f : K → Wing K
  nom : K → K4 → Wing.M4
  rich (v) : Wing.Rich r (nom v) (f v)
  quality : Wing.Quality r (fun v : Unit → K => f (v ()))
  varies : Wing.Varies r (fun v : Unit → K => nom (v ())) (fun v => f (v ()))

namespace Stage
open scoped ZoomCalc.ZMove

variable (s : Stage)

def clock (p : Pos) := Wing.sign s.side * (p.2.1 - (s.f p.1).theta p.2.2.1)

def place (p : Pos) : Site := (p.1, s.clock p, actual s.f p)

abbrev On (p : Pos) : Prop := (s.f p.1).Lit p.2.2

abbrev canvas (p : Pos) := (s.f p.1).canvas p.2.2

abbrev b := s.r.b

abbrev P := s.r.pitch

lemma valid : s.r.Valid := (s.rich 0).valid

lemma b0 : 0 ≤ s.b := s.valid.offset_nonneg.trans s.valid.offset_le

lemma P_big : 10^6 * s.b < s.P := s.valid.lt_pitch

structure Rates (R u : ℝ) : Prop where
  big : 200 * s.b ≤ R
  small : 10 * R ≤ s.P
  u_le : u ≤ R/8
  offset : s.r.offset ≤ u

/-- A veranda in the poses. On this set we will do the dictionary calculation,
on each launch through the connected segment above a suitable canvas threshold. -/
structure Port (R u : ℝ) (V : Pos → Prop) : Prop extends s.Rates R u where
  light {p} : V p → 0 < s.canvas p
  band {p} : V p → p.2.1 ∈ s.r.window
  deck {v z z' : K} {a a' : Coord K} : V (v, z, a) → IntK (z-z') → (s.f v).Mate a a' → V (v, z', a')
  near {p q} : V p → Near s.f R u p q → V q

/-- Eulerian front of this veranda. -/
def Front (V : Pos → Prop) (y : Site) : Prop := ∃ p, V p ∧ s.place p = y

variable {s} {R u : ℝ} {V : Pos → Prop}
variable {p q : Pos}

lemma on (h : 0 < s.canvas p) : s.On p := by
  unfold On Wing.Lit
  rw [(s.rich _).aperture.light h]
  exact bright_one

lemma Port.on (m : s.Port R u V) (h : V p) : s.On p := Stage.on (m.light h)

/-! ## Packets -/

lemma Rates.Rhalf (m : s.Rates R u) : R/2 ≤ R := by
  linarith only [m.big, s.b0]

lemma Rates.bhalf (m : s.Rates R u) : s.b ≤ R/2 := by
  linarith only [m.big, s.b0]

lemma Rates.bR (m : s.Rates R u) : s.b ≤ R := m.bhalf.trans m.Rhalf

lemma Rates.RP (m : s.Rates R u) : R ≤ s.P := by
  linarith only [m.small, s.P_big, s.b0]

lemma Rates.uR (m : s.Rates R u) : u ≤ R := by
  linarith only [m.u_le, m.Rhalf]

-- Adapter to unit-indexed spectator.

abbrev spectator (v : K) : Unit → K := fun _ => v

lemma high_spec {v v' : K} {a} (h : High a (v'-v)) : High a (spectator v' - spectator v) := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, fun _ => h⟩

lemma arc_spec {v : K → K} (h : Arc v) : Arc (fun t => spectator (v t)) :=
  fun _ => h

lemma Rates.va (m : s.Rates R u) (n : Near s.f R u p q) :
    High (R/2) ((spectator q.1, q.2.2)-(spectator p.1, p.2.2)) :=
  (high_spec (n.v.mono m.Rhalf)).pair n.a

lemma Rates.on (m : s.Rates R u) (hp : s.On p) (n : Near s.f R u p q) : s.On q :=
  (s.varies.motion hp ((m.va n).mono m.bhalf) (m.va n).price).lit

lemma Rates.near_of_high (m : s.Rates R u) (hp : s.On p) (h : High (2*R) (q-p)) :
    Near s.f R u p q := by
  have le : R ≤ 2*R := by linarith only [m.Rhalf]
  refine ⟨h.fst.mono le, h.snd.fst.mono (m.uR.trans le), h.snd.snd.mono (m.Rhalf.trans le), ?_⟩
  have hv : High (2*R) ((spectator q.1, q.2.2)-(spectator p.1, p.2.2)) :=
    (high_spec h.fst).pair h.snd.snd
  obtain ⟨w, hw, hh⟩ := hv
  exact (s.varies.motion hp (hh.high (lt_of_le_of_lt (m.bR.trans le) hw)) hh).pos.high
    (by change R < w - s.b; linarith only [hw, m.bR])

lemma Rates.wide (m : s.Rates R u) (hp : s.On p) : WideZ (packet s.f R u p) :=
  ⟨_, fun _ (h : Near ..) _ k => h.trans (m.near_of_high (m.on hp h) k)⟩

/-- Even at arbitrary offsets, entering a bright pose moves the center very little. -/
lemma Rates.small_hit (m : s.Rates R u) (hp : s.On p) :
    High R (actual s.f p - center s.f p) := by
  have tiny : Price (s.P-s.b)
      ((s.f p.1).enter p.2.1 p.2.2 - p.2.2) := by
    rw [Wing.enter, add_sub_cancel_left]; exact (s.rich _).diagram.skew ..
  exact ((s.rich _).motion hp (tiny.high (by change s.b < _; linarith only [s.P_big, s.b0])) tiny).pos.high
    (by change R < s.P - s.b - s.b; linarith only [m.small, s.P_big, s.b0])

lemma Rates.actual (m : s.Rates R u) (hp : s.On p) (n : Near s.f R u p q) :
    High R (actual s.f q - actual s.f p) :=
  (m.small_hit (m.on hp n)).sub_trans (n.x.sub_trans (m.small_hit hp).sub_symm)

lemma Rates.place_arc (m : s.Rates R u) {γ} (h : Probe s.f R u γ) :
    Arc (fun t => s.place (γ t)) := by
  let p := γ 0
  have θ := s.quality.theta.hol (spectator p.1, p.2.2.1)
    ((arc_spec h.arc.fst).pair h.arc.snd.snd.fst)
    (fun _ ht => ((high_spec ((h.v ht).mono m.Rhalf)).pair (h.a ht).fst).mono m.bhalf)
  have x := s.varies.hit.hol p.2.1 (spectator p.1, p.2.2)
    (h.arc.snd.fst.pair ((arc_spec h.arc.fst).pair h.arc.snd.snd))
    (fun _ ht => ⟨(h.lam ht).mono m.offset, (m.va (h.near ht)).mono m.bhalf⟩)
  exact h.arc.fst.pair (((Arc.const (Wing.sign s.side)).mul (h.arc.snd.fst.sub θ)).pair x)

variable (s)
lemma lifts_place : Lifts s.place := by
  have θ : Lifts (fun p : Pos => (s.f p.1).theta p.2.2.1) := by
    exact ((LiftsOn.pi (fun _ => LiftsOn.id.fst)).pair LiftsOn.id.snd.snd.fst).post s.quality.theta.lifts
  have x : Lifts (actual s.f) := by
    exact (LiftsOn.id.snd.fst.pair ((LiftsOn.pi (fun _ => LiftsOn.id.fst)).pair LiftsOn.id.snd.snd)).post
      s.varies.hit.lifts
  unfold place clock
  zmove [θ, x]

lemma unit_price {x : K} (h : x ∈ Icc 0 1) : Price 0 x :=
  Price.one.of_abs_le (by rw [abs_one, abs_of_nonneg h.1]; exact h.2)

/-! ## The branch pickup -/

def lift (j : Branch) (y : Site) : Pos :=
  (y.1, (s.f y.1).pick s.side y.2.1 j y.2.2)

abbrev pad (v : K) (x : K4) := (s.f v).chart.pad x

abbrev share (j : Branch) (v : K) (x : K4) := (s.f v).chart.share j x

abbrev Ready (j : Branch) (v : K) (x : K4) :=
  Bright (s.pad v x) ∧ Bright (s.share j v x)

variable {s} {j : Branch} {v v' t : K} {x x' : K4} {y y' : Site}

lemma ready (hp : Bright (s.pad v x)) : ∃ j, s.Ready j v x := by
  have h : ∑ _j : Branch, (1 : K)/1000 < ∑ j, s.share j v x := by
    rw [(s.rich _).chart.sum_share hp.pos, Finset.sum_const, Finset.card_univ]
    norm_num [Branch]
  obtain ⟨j, _, h⟩ := Finset.exists_lt_of_sum_lt h
  exact ⟨j, hp, .milli h.le⟩

lemma Ready.move [ArcTheory] (h : s.Ready j v x) (hv : High s.b (v'-v)) (hx : High s.b (x'-x)) :
    s.Ready j v' x' :=
  have hi : (spectator v', x') ∈ disc s.r.b (spectator v, x) := (high_spec hv).pair hx
  ⟨h.1.congr ((s.quality.chart.pad.hol _).mapsTo_disc
      (fun _ _ => unit_price ((s.rich _).chart.pad _)) hi),
   h.2.congr (((s.quality.chart.share j).hol _).mapsTo_disc
      (fun _ _ => unit_price ((s.rich _).chart.share ..)) hi)⟩

lemma lift_eq (h : Bright (s.pad y.1 y.2.2)) (hj : 0 < s.share j y.1 y.2.2) :
    s.On (s.lift j y) ∧ s.place (s.lift j y) = y := by
  obtain ⟨ho, hl, hh⟩ := (s.rich _).pick h hj s.side y.2.1
  let q := s.lift j y
  refine ⟨ho, Prod.ext rfl (Prod.ext ?_ hh)⟩
  change Wing.sign s.side * (q.2.1 - _) = y.2.1
  change (s.f q.1).theta q.2.2.1 + Wing.sign s.side * y.2.1 = q.2.1 at hl
  rw [← hl, add_sub_cancel_left]
  cases s.side <;> simp [Wing.sign]

lemma Ready.eq (h : s.Ready j y.1 y.2.2) : s.place (s.lift j y) = y :=
  (lift_eq h.1 h.2.pos).2

lemma Ready.on (h : s.Ready j y.1 y.2.2) : s.On (s.lift j y) :=
  (lift_eq h.1 h.2.pos).1

lemma pad_of (hp : s.On p) : Bright (s.pad (s.place p).1 (s.place p).2.2) :=
  (s.rich _).bright_pad hp _

lemma placement (hp : s.On p) :
    (s.f p.1).Places s.side (s.place p).2.1 (s.place p).2.2 p.2.1 p.2.2 := by
  refine ⟨hp, ?_, rfl⟩
  unfold Wing.leaf place clock
  cases s.side <;> simp [Wing.sign]

lemma mate {z z' : K} {a a'} (hl : s.On (v, z, a)) (hr : s.On (v, z', a'))
    (h : s.place (v, z, a) = s.place (v, z', a')) :
    (s.f v).Mate a a' ∧ IntK (z-z') :=
  (s.rich _).mate (h ▸ placement hl : (s.f v).Places s.side (s.place (v, z', a')).2.1 _ z a)
    (placement hr)

lemma Port.of_front (m : s.Port R u V) (hp : s.On p) (hf : s.Front V (s.place p)) : V p := by
  rcases p with ⟨v, z, a⟩
  obtain ⟨⟨v', z', a'⟩, hv, h⟩ := hf
  obtain rfl : v' = v := congrArg Prod.fst h
  obtain ⟨mate, k⟩ := mate (m.on hv) hp h
  exact m.deck hv k mate

lemma Port.front_pad (m : s.Port R u V) (hf : s.Front V y) :
    High 0 (s.pad y.1 y.2.2 - 1) := by
  obtain ⟨p, hv, rfl⟩ := hf
  exact (s.rich _).canvas_pad (m.light hv) _

lemma Port.front_lift (m : s.Port R u V) (hf : s.Front V y)
    (h : s.Ready j y.1 y.2.2) : V (s.lift j y) :=
  m.of_front h.on (by rwa [h.eq])

lemma lift_near (m : s.Rates R u) (h : s.Ready j y.1 y.2.2) (i : High (2*s.P) (y'-y)) :
    Near s.f R u (s.lift j y) (s.lift j y') := by
  refine m.near_of_high h.on ?_
  have k : s.P + 10*s.b + 2*R ≤ 2*s.P := by linarith only [m.small, s.P_big, s.b0]
  have k' : 10*s.b + 2*R ≤ 2*s.P := by linarith only [k, s.P_big, s.b0]
  obtain ⟨g₁, g₂⟩ := s.varies.pick_lip (v := spectator y.1) h.1 h.2 s.side
    (p := 2*R) (by linarith only [m.Rhalf])
    (clk := y.2.1) (clk' := y'.2.1) (v' := spectator y'.1) (x' := y'.2.2)
    (i.snd.fst.mono k') (((high_spec i.fst).pair i.snd.snd).mono k)
  rw [mem_disc] at g₁ g₂
  exact (i.fst.mono (by linarith only [m.RP])).pair
    ((g₁.mono (by change 2*R ≤ s.b + 2*R; linarith only [s.b0])).pair
      (g₂.mono (by change 2*R ≤ s.P + 2*R; linarith only [s.P_big, s.b0])))

lemma lift_probe (m : s.Rates R u) (h : s.Ready j y.1 y.2.2) {γ : K → Site} (a : Arc γ)
    (k : MapsTo γ delta (disc (2*s.P) y)) :
    Probe s.f R u (fun t => s.lift j (γ t)) := by
  refine probe_of_packet (p := s.lift j y) ?_ (fun t ht => lift_near (y := y) (y' := γ t) m h (k ht))
  have b := s.varies.pick_hol (v := spectator y.1) (x := y.2.2) (j := j) h.1 h.2 s.side y.2.1
  have c := a.snd.fst.pair ((arc_spec a.fst).pair a.snd.snd)
  refine (a.fst.pair (b c ?_) : _)
  intro t ht
  have hi := mem_disc.mp (k ht)
  have d : s.P + 10*s.b ≤ 2*s.P := by linarith only [s.P_big, s.b0]
  exact ⟨hi.snd.fst.mono (by change 10*s.b ≤ _; linarith only [d, s.b0]),
    ((high_spec hi.fst).pair hi.snd.snd).mono d⟩

lemma bP (s : Stage) : s.b ≤ 2 * s.P := by linarith only [s.P_big, s.b0]

lemma Ready.move_site [ArcTheory] (h : s.Ready j y.1 y.2.2) (i : High (2*s.P) (y'-y)) :
    s.Ready j y'.1 y'.2.2 :=
  h.move (i.fst.mono s.bP) (i.snd.snd.mono s.bP)

lemma Port.move [ArcTheory] (m : s.Port R u V) (hf : s.Front V y)
    (i : High (2*s.P) (y'-y)) : s.Front V y' := by
  obtain ⟨j, h⟩ := ready (bright_one.congr (m.front_pad hf))
  exact ⟨_, m.near (m.front_lift hf h) (lift_near m.toRates h i), (h.move_site i).eq⟩

/-! ## Dephasing

When `(v, x)` moves, carry the tile clock by the negative of the angle on
the `j`th core branch (with sign-adjustment). Then we stay within a packet
even though in the tiled case the angle itself can change very rapidly. -/

variable (s)

lemma price_recv (v z a) : Price 0 ((s.f v).recv z a - z) := by
  have d := (s.rich v).diagram
  have step (k) (hk : IntK k) : (s.f v).send k a = k := by
    have h := (s.rich v).periods.drift 0 k (cartInt_k.mpr hk)
    have h0 := d.send_zero a
    rw [zero_add] at h
    unfold Wing.send at *
    rwa [h, add_eq_left, ← zero_add ((s.f v).drift 0 a)]
  obtain ⟨k, hk, lo, hi⟩ := IntK.exists_floor z
  have h : k ≤ (s.f v).recv z a := by
    rw [← (d.mono a).le_iff_le]
    simpa only [step k hk, d.send_recv]
  have h' : (s.f v).recv z a ≤ k+1 := by
    rw [← (d.mono a).le_iff_le]
    simpa only [step _ (hk.add .one), d.send_recv] using hi.le
  apply Price.one.of_abs_le
  rw [abs_one, abs_le]
  constructor <;> linarith only [h, h', lo, hi]

lemma recv_hol (v z a) :
    Hol (fun q : K × Coord K => (s.f q.1).recv z q.2) (disc s.b (v, a)) := by
  intro γ h i
  refine (s.varies.recv.hol z (spectator v, a) ((Arc.const z).pair ((arc_spec h.fst).pair h.snd)) ?_ : _)
  intro t ht
  have h' := mem_disc.mp (i ht)
  exact ⟨by simp, (high_spec h'.fst).pair h'.snd⟩

def back (j : Branch) (c : K × K4) : Coord K :=
  (s.f c.1).chart.back j c.2

def offset (j : Branch) (c : K × K4) : K :=
  -(Wing.sign s.side * (s.f c.1).theta (s.back j c).1)

def dephase (j : Branch) (clk : K) (c : K × K4) : Site :=
  (c.1, clk + s.offset j c, c.2)

lemma lift_dephase (j clk c) :
    s.lift j (s.dephase j clk c) =
      let a := s.back j c
      let z := (s.f c.1).recv (Wing.sign s.side * clk) a
      (c.1, z, (s.f c.1).leave z a) := by
  have h : (s.f c.1).theta (s.back j c).1 + Wing.sign s.side * (clk + s.offset j c) =
      Wing.sign s.side * clk := by
    unfold offset
    cases s.side <;> simp [Wing.sign]
  dsimp only [lift, dephase, Wing.pick, Wing.read, back]
  unfold back at h
  rw [h]

section
variable {s} [ArcTheory]

lemma Rates.recv (m : s.Rates R u) (z) {a a'}
    (h : High (R/2) ((v', a')-(v, a))) :
    High u ((s.f v').recv z a' - (s.f v).recv z a) := by
  have ha : (v', a') ∈ disc s.b (v, a) := h.mono m.bhalf
  have hb : (v, a) ∈ disc s.b (v, a) := by simp
  have hol := (s.recv_hol v z a).sub (Hol.const z)
  have k := hol.high_sub_disc (fun q _ => s.price_recv ..) ha hb h
  dsimp only at k
  rw [sub_sub_sub_cancel_right] at k
  exact k.mono (by linarith only [m.u_le, m.big, m.Rhalf])

variable [DSL.ChartTheory]

lemma Rates.lift_dephase_probe (m : s.Rates R u) (clk : K)
    {γ : K → K × K4} (ar : Arc γ) (g : ∀ t ∈ delta, High R (γ t - γ 0))
    (h : s.Ready j (γ 0).1 (γ 0).2) :
    Probe s.f R u (fun t => s.lift j (s.dephase j clk (γ t))) := by
  let a (t) := s.back j (γ t)
  let k := Wing.sign s.side * clk
  let z (t) := (s.f (γ t).1).recv k (a t)
  let d (t) := (s.f (γ t).1).leave (z t) (a t)
  let p (t) : Pos := ((γ t).1, z t, d t)
  have pg (t) : s.lift j (s.dephase j clk (γ t)) = p t := s.lift_dephase ..
  simp only [pg]
  have γspec (t) (ht : t ∈ delta) :
      High R ((spectator (γ t).1, (γ t).2)-(spectator (γ 0).1, (γ 0).2)) :=
    (high_spec (g t ht).fst).pair (g t ht).snd
  have land := (s.quality.chart.chartVision s.b0 s.b0).maps_land
    (v := spectator (γ 0).1) (x := (γ 0).2) (j := j) m.bhalf
    (visible_iff.mpr h.1) (visible_iff.mpr h.2)
  have ma (t) (ht : t ∈ delta) : High (R/2) (a t - a 0) := by
    have h' : (spectator (γ t).1, (γ t).2) ∈ disc (R/2+s.b) (spectator (γ 0).1, (γ 0).2) :=
      (γspec _ ht).mono (by linarith only [m.bhalf])
    exact (mem_disc.mp (land h')).snd
  have mv (t) (ht : t ∈ delta) : High (R/2) ((γ t).1 - (γ 0).1) := (g t ht).fst.mono m.Rhalf
  have mz (t) (ht : t ∈ delta) : High u (z t - z 0) :=
    m.recv _ ((mv t ht).pair (ma t ht))
  have da (t) : High (R/2) (d t - a t) := by
    unfold d Wing.leave
    rw [add_sub_cancel_left]
    exact ((s.rich _).diagram.unskew ..).high
      (by change R/2 < s.P-s.b; linarith only [s.P_big, s.b0, m.small])
  have on (t) (ht : t ∈ delta) : s.Ready j (γ t).1 (γ t).2 :=
    h.move ((g t ht).mono m.bR).fst ((g t ht).mono m.bR).snd
  have center' (t) (ht : t ∈ delta) :
      High R ((γ t).2 - center s.f (p t)) := by
    rw [← pg]
    obtain ⟨lit, e⟩ := lift_eq (y := s.dephase j clk (γ t)) (on t ht).1 (on t ht).2.pos
    have hit := congrArg (fun y : Site => y.2.2) e
    have sm := m.small_hit lit
    rwa [← show _ = (γ t).2 from hit]
  have aarc : Arc a :=
    ((s.quality.chart.back j).hol (spectator (γ 0).1, (γ 0).2)
      ((arc_spec ar.fst).pair ar.snd) (fun _ ht => (γspec _ ht).mono m.bR) : _)
  have zarc : Arc z :=
    (s.recv_hol (γ 0).1 k (a 0) (ar.fst.pair aarc)
      (fun _ ht => ((mv _ ht).pair (ma _ ht)).mono m.bhalf) : _)
  have darc : Arc d :=
    (s.varies.leave.hol (z 0) (spectator (γ 0).1, a 0)
      (zarc.pair ((arc_spec ar.fst).pair aarc)) (fun _ ht =>
      ⟨(mz _ ht).mono m.offset, ((high_spec (mv _ ht)).pair (ma _ ht)).mono m.bhalf⟩) : _)
  exact ⟨ar.fst.pair (zarc.pair darc), fun _ ht => (g _ ht).fst, fun _ ht => mz _ ht,
    fun t ht => (da t).sub_trans ((ma _ ht).sub_trans (da 0).sub_symm),
    fun _ ht => (center' _ ht).sub_symm.sub_trans ((g _ ht).snd.sub_trans
      (center' 0 (by simp)))⟩

end

lemma lifts_lift (j : Branch) : Lifts (s.lift j) := by
  let a (y : Site) := (s.f y.1).chart.back j y.2.2
  let z (y : Site) := (s.f y.1).read s.side y.2.1 (a y)
  have v : Lifts (fun y : Site => spectator y.1) :=
    LiftsOn.pi (fun _ => LiftsOn.id.fst)
  have ha : Lifts a := ((v.pair LiftsOn.id.snd.snd).post (s.quality.chart.back j).lifts : _)
  have hz : Lifts z := by
    have θ := (v.pair ha.fst).post s.quality.theta.lifts
    have t := θ.add ((LiftsOn.const (Wing.sign s.side)).mul LiftsOn.id.snd.fst)
    exact ((t.pair (v.pair ha)).post s.varies.recv.lifts : _)
  have hd := (hz.pair (v.pair ha)).post s.varies.leave.lifts
  exact ((LiftsOn.id.fst).pair (hz.pair hd) : _)

/-! ## Publishing -/

/-- Strong regularity of an Eulerian function along packet arcs in the veranda. -/
def Green (R u : ℝ) (V : Pos → Prop) {A} [Arcs A] (F : Site → A) : Prop :=
  ∀ ⦃γ⦄, Probe s.f R u γ → V (γ 0) → Arc (fun t => F (s.place (γ t)))

/-- Depending periodically on offset/local clock, and not at all in the
untiled case. -/
def Tile (z z' : K) : Prop :=
  IntK (z-z') ∨ s.r.tiled = false

/-- The regularity/support conditions we want to hold through the
physical sales. -/
structure Clear (R u : ℝ) (V : Pos → Prop) {A A'} [Arcs A] [Reps A A'] [Zero A]
    (F : Site → A) : Prop where
  lifts : Lifts F
  front {y : Site} : F y ≠ 0 → s.Front V y
  tile {v t t' : K} {x : K4} : s.Tile t t' → F (v, t, x) = F (v, t', x)
  green : s.Green R u V F

/-- Weighted descent with the staves' shares. -/
def publish (H : Pos → KM) (y : Site) : KM :=
  flare 1 (s.pad y.1 y.2.2) • ∑ j : Branch, s.share j y.1 y.2.2 • H (s.lift j y)

/-- Data to be published. -/
structure Print (R u : ℝ) (V : Pos → Prop) (H : Pos → KM) : Prop where
  woven : Woven s.f R u H
  support {p : Pos} : H p ≠ 0 → V p
  deck {v z z' : K} {a a' : Coord K} : s.Tile z z' → (s.f v).Mate a a' → H (v, z, a) = H (v, z', a')

lemma lifts_share (j : Branch) : Lifts (fun y : Site => s.share j y.1 y.2.2) :=
  (((LiftsOn.pi (fun _ => LiftsOn.id.fst)).pair LiftsOn.id.snd.snd).post
    (s.quality.chart.share j).lifts : _)

lemma lifts_pad : Lifts (fun y : Site => s.pad y.1 y.2.2) :=
  (((LiftsOn.pi (fun _ => LiftsOn.id.fst)).pair LiftsOn.id.snd.snd).post
    s.quality.chart.pad.lifts : _)

lemma lifts_publish [DSL.ChartTheory] {H : Pos → KM} (h : Lifts H) :
    Lifts (s.publish H) :=
  ((s.lifts_pad.post (flare_uniform 1).lifts).smul (LiftsOn.sum (fun j _ =>
    (s.lifts_share j).smul ((s.lifts_lift j).post h))) : _)

variable {s} {z z' z'' : K}

lemma Tile.symm (h : s.Tile z z') : s.Tile z' z :=
  h.imp (fun hz => neg_sub z z' ▸ hz.neg) id

lemma Tile.trans (h : s.Tile z z') (h' : s.Tile z' z'') : s.Tile z z'' :=
  h.elim (fun hz => h'.imp (fun hz' => sub_add_sub_cancel z z' z'' ▸ hz.add hz') id) .inr

lemma Tile.refl (s : Stage) (z : K) : s.Tile z z :=
  .inl (by rw [sub_self]; exact .zero)

lemma Tile.sign (h : s.Tile z z') : s.Tile (Wing.sign s.side * z) (Wing.sign s.side * z') := by
  unfold Tile
  rw [← mul_sub]
  refine h.imp (fun hz => ?_) id
  cases s.side <;> simp only [Wing.sign, one_mul, neg_mul]
  · exact hz
  · exact hz.neg

lemma Tile.hit (h : s.Tile z z') (v : K) (a : Coord K) :
    (s.f v).hit z a = (s.f v).hit z' a := by
  unfold Wing.hit Wing.enter
  have g := s.rich v
  rcases h with h|h
  · have h := g.periods.skew z' _ (cartInt_k.mpr h)
    rw [add_sub_cancel] at h
    rw [h]
  · rw [(g.plain h).skew]
    rfl

lemma selfMate {a} (hp : (s.f v).Lit a) : (s.f v).Mate a a :=
  ⟨hp, hp, hp.pos, hp.pos, rfl⟩

namespace Print
variable [DSL.ChartTheory]
variable {H : Pos → KM} (h : s.Print R u V H) (m : s.Port R u V)
include h

lemma front (hy : s.publish H y ≠ 0) : s.Front V y := by
  contrapose! hy
  unfold publish
  by_cases f : flare 1 (s.pad y.1 y.2.2) = 0
  · rw [f, zero_smul]
  have b : Bright (s.pad y.1 y.2.2) := visible_iff.mp ⟨_, f⟩
  refine (congrArg (_ • ·) (Finset.sum_eq_zero (fun j _ => ?_))).trans (smul_zero _)
  rcases ((s.rich _).chart.share j _).1.eq_or_lt with zero|pos
  · rw [← show 0 = s.share j y.1 y.2.2 from zero, zero_smul]
  · have e := (lift_eq b pos).2
    have g : H (s.lift j y) = 0 := by
      by_contra n
      exact hy ⟨_, h.support n, e⟩
    rw [g, smul_zero]

omit [DSL.ChartTheory] in
lemma eq_of (hp : s.On p) (hq : s.On q) (e : s.place p = s.place q) : H p = H q := by
  rcases p with ⟨v, z, a⟩
  rcases q with ⟨v', z', a'⟩
  obtain rfl : v = v' := congrArg Prod.fst e
  obtain ⟨g, k⟩ := mate hp hq e
  exact h.deck (.inl k) g
include m

lemma place (hp : s.On p) : s.publish H (s.place p) = H p := by
  by_cases f : s.Front V (s.place p)
  · let y := s.place p
    have b := pad_of hp
    have g : flare 1 (s.pad y.1 y.2.2) = 1 := by
      have ha : Bright (1/2) := .milli (by norm_num)
      have hy : High 0 (1 - s.pad y.1 y.2.2) := (m.front_pad f).sub_symm
      exact flare_one (by linarith only [ha.gt_high hy])
    have step (j) : s.share j y.1 y.2.2 • H (s.lift j y) = s.share j y.1 y.2.2 • H p := by
      rcases ((s.rich y.1).chart.share j y.2.2).1.eq_or_lt with z|pos
      · rw [← show 0 = s.share j y.1 y.2.2 from z, zero_smul, zero_smul]
      · rw [h.eq_of (lift_eq b pos).1 hp (lift_eq b pos).2]
    have sum : ∑ j, s.share j y.1 y.2.2 = 1 := (s.rich _).chart.sum_share b.pos
    change s.publish H y = _
    simp only [publish, g, step, one_smul, ← Finset.sum_smul, sum]
  · have hn : H p = 0 := by
      by_contra k
      exact f ⟨_, h.support k, rfl⟩
    rw [hn]
    by_contra k
    exact f (h.front k)

lemma tile {t'} (ht : s.Tile t t') :
    s.publish H (v, t, x) = s.publish H (v, t', x) := by
  by_cases b : Bright (s.pad v x)
  · obtain ⟨j, hj⟩ := ready b
    have k := lift_eq (y := (v, t, x)) hj.1 hj.2.pos
    obtain ⟨z, a, hp, e⟩ : ∃ z a, s.On (v, z, a) ∧ s.place (v, z, a) = (v, t, x) :=
      ⟨(s.lift j (v, t, x)).2.1, (s.lift j (v, t, x)).2.2, k⟩
    let z' := z - (Wing.sign s.side * t - Wing.sign s.side * t')
    have kt : s.Tile z z' := by
      unfold Tile z'
      rw [sub_sub_cancel]
      exact ht.sign
    have e' : s.place (v, z', a) = (v, t', x) := by
      refine Prod.ext rfl (Prod.ext ?_ ((kt.hit _ _).symm.trans (congrArg (·.2.2) e)))
      have e := congrArg (·.2.1) e
      dsimp only [Stage.place, clock, z'] at e ⊢
      cases he : s.side <;> simp only [he, Wing.sign, one_mul, neg_mul] at e ⊢ <;> linear_combination e
    rw [← e, ← e', h.place m hp, h.place m (show s.On (v, z', a) from hp)]
    exact h.deck kt (selfMate hp)
  · have n (t) : s.publish H (v, t, x) = 0 := by
      by_contra k
      exact b (bright_one.congr (m.front_pad (h.front k)))
    rw [n, n]

lemma clear : s.Clear R u V (s.publish H) where
  lifts := s.lifts_publish h.woven.lifts
  front := fun n => h.front n
  tile := h.tile m
  green _ a hp := (h.woven.arc a).congr fun _ ht =>
    (h.place m (m.toRates.on (m.on hp) (a.near ht))).symm

end Print

namespace Clear
open scoped ZoomCalc.ZMove.Side

variable {A A' : Type} [Arcs A] [Reps A A']
section
variable [Zero A] {F : Site → A} (h : s.Clear R u V F) (m : s.Port R u V)
include h m

/-- Green automatically through *all bright* by deck + front. -/
lemma arc {γ} (a : Probe s.f R u γ) (hp : s.On (γ 0)) :
    Arc (fun t => F (s.place (γ t))) := by
  by_cases f : V (γ 0)
  · exact h.green a f
  refine (Arc.const 0).congr (fun t ht => Eq.symm ?_)
  by_contra n
  have k := m.of_front (m.toRates.on hp (a.near ht)) (h.front n)
  exact f (m.near k (a.near ht).symm)

lemma width [ArcTheory] : UniformZ (2*s.P) F where
  lifts := h.lifts
  hol y γ a hd := by
    by_cases f : s.Front V y
    · obtain ⟨j, hj⟩ := ready (bright_one.congr (m.front_pad f))
      exact (h.arc m (lift_probe m.toRates hj a hd)
        (hj.move_site (hd (by simp))).on).congr
        (fun _ ht => congrArg F (hj.move_site (hd ht)).eq)
    refine (Arc.const 0).congr (fun t ht => Eq.symm ?_)
    by_contra n
    exact f (m.move (h.front n) (mem_disc.mp (hd ht)).sub_symm)

end

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
variable {F : Site → A} (h : s.Clear R u V F) (m : s.Port R u V)
include h

variable [IntegrationTheory]

/-- Unit clock in any one cube slot. -/
lemma translate {ι : Type} [Finite ι] (i : ι) (v x t) :
    (∫ᶻ θ : Clock ι, F (v, θ i + t, x) ∂unitZ) =
      (∫ᶻ θ : Clock ι, F (v, θ i, x) ∂unitZ) := by
  refine unitZ_translate (f := fun θ : Clock ι => F (v, θ i, x)) (fun _ => t) ?_ ?_
  · intro θ z hz
    refine h.tile (.inl ?_)
    simpa using cartInt_k.mp (cartInt_pi.mp hz i)
  · zmove [h.lifts]
    zside

variable [ArcTheory] [DSL.ChartTheory]
include m

lemma mean [GenericAPI.FubiniTheory] {ι : Type} [Finite ι] (i : ι) :
    UniformZ R (Clock.mean (fun z : Clock ι × K × K4 => F (z.2.1, z.1 i, z.2.2))) where
  lifts := by
    unfold Clock.mean
    refine LiftsOn.integralZ_finite ?_
    zmove [h.lifts]
    zside
  hol c γ ar p := by
    have g (t) (ht : t ∈ delta) : High R (γ t - γ 0) :=
      (mem_disc.mp (p ht)).sub_trans (mem_disc.mp (p (by simp))).sub_symm
    have k (t) (ht : t ∈ delta) : High s.b (γ t - γ 0) := (g t ht).mono m.toRates.bR
    by_cases b : Bright (s.pad (γ 0).1 (γ 0).2)
    · obtain ⟨j, hj⟩ := ready b
      have step (θ : Clock ι) :
          Arc (fun t => F (s.dephase j (θ i) (γ t))) := by
        refine (h.arc m (m.toRates.lift_dephase_probe (θ i) ar g hj)
          (Ready.on (y := s.dephase j (θ i) (γ 0)) hj)).congr (fun t ht => ?_)
        exact congrArg F (Ready.eq (y := s.dephase j (θ i) (γ t)) (hj.move (k t ht).fst (k t ht).snd))
      have q : Arc (fun t => ∫ᶻ θ : Clock ι, F (s.dephase j (θ i) (γ t)) ∂unitZ) := by
        refine arc_integralZ_finite (fun θ _ => step θ) (fun t _ => ?_)
        unfold dephase
        zmove [h.lifts]
        zside
      exact q.congr (fun _ _ => h.translate i ..)
    · refine (Arc.const 0).congr (fun t ht => ?_)
      unfold Clock.mean
      have hn (z) : F ((γ t).1, z, (γ t).2) = 0 := by
        by_contra n
        obtain ⟨j, hj⟩ := ready (bright_one.congr (m.front_pad (h.front n)))
        exact b (hj.move (k t ht).fst.sub_symm (k t ht).snd.sub_symm).1
      simp [hn]

end Clear

/-! ## Green differentiation -/

lemma band_mono {lo hi lo' hi' : K} (s : Stage) (h : lo' ≤ lo) (k : hi ≤ hi') :
    s.r.band lo hi ⊆ s.r.band lo' hi' := by
  unfold Gear.band
  split
  · rintro z ⟨n, hn, g⟩
    have p := s.valid.port_pos.le
    exact ⟨n, hn, Icc_subset_Icc (mul_le_mul_of_nonneg_right h p)
      (mul_le_mul_of_nonneg_right k p) g⟩
  · exact fun _ h => h

lemma Port.posed (m : s.Port R u V) (hp : V p) :
    (s.f p.1).Posed s.r (s.nom p.1) p.2.1 p.2.2 :=
  (s.rich _).posed (s.band_mono (by norm_num) (by norm_num) (m.band hp)) (m.on hp)

abbrev jac (s : Stage) (p : Pos) := (s.f p.1).jac p.2.1 p.2.2

lemma Port.arc_jac_inv (m : s.Port R u V) {γ} (hp : V (γ 0))
    (h : Probe s.f R u γ) : Arc (fun t => (s.jac (γ t))⁻¹) := by
  have g := (s.varies.posed_hol (v := spectator (γ 0).1) (m.band hp) (m.on hp)).jac_inv
  refine (g (h.arc.snd.fst.pair ((arc_spec h.arc.fst).pair h.arc.snd.snd)) ?_ : _)
  intro _ ht
  exact ⟨(h.lam ht).mono m.offset,
    (m.toRates.va (h.near ht)).mono (by change 100*s.b ≤ R/2; linarith only [m.big])⟩

variable [ArcTheory]

def direction (s : Stage) (p : Pos) (i : Fin 4) : Pos :=
  (0, (s.f p.1).direction p.2.2 i)

lemma Rates.arc_direction (m : s.Rates R u) {γ} (h : Probe s.f R u γ)
    (i : Fin 4) : Arc (fun t => s.direction (γ t) i) := by
  let w := (Wing.unit i).1
  let θ (q : (Unit → K) × Launch K) := (s.f (q.1 ())).theta q.2
  let c (t) := (spectator (γ t).1, (γ t).2.2.1)
  have hp : Hol θ (disc s.b (c 0)) := s.quality.theta.hol _
  have ar : Arc c := (arc_spec h.arc.fst).pair h.arc.snd.snd.fst
  have b : Arc (fun t => difZ θ (c t) (0, w)) :=
    hp.arc_difZ (.disc ..) ar (.const _) (fun _ ht =>
      ((high_spec (h.v ht)).mono m.bR).pair ((h.a ht).fst.mono m.bhalf))
  unfold direction Wing.direction
  refine (Arc.const _).pair ((b.congr ?_).pair (Arc.const (Wing.unit i)))
  intro t _
  have hp : HolAt θ (c t) := ⟨_, s.quality.theta.hol _⟩
  have d : HasDifZ (fun x => (spectator (γ t).1, x)) (γ t).2.2.1 w (0, w) :=
    (HasDifZ.const _).pair .id
  exact ((d.comp hp).difZ.symm : _)

lemma place_direction (s : Stage) (p : Pos) (i : Fin 4) :
    HasDifZ (fun z => s.place (p.1, z)) p.2 (s.direction p i).2
      (0, 0, fun j => s.jac p j i) := by
  let w := (s.direction p i).2
  have hc : HasDifZ (fun z => s.clock (p.1, z)) p.2 w 0 := by
    have ht : HolAt (s.f p.1).theta p.2.2.1 :=
      ⟨_, (s.rich _).smooth.theta.hol _⟩
    have hi := HasDifZ.id (x := p.2) (v := w)
    have d := (HasDifZ.const (Wing.sign s.side)).mul (hi.fst.sub (hi.snd.fst.comp ht))
    dsimp only [w, direction, Wing.direction] at d
    rw [zero_mul, zero_add, sub_self, mul_zero] at d
    exact d
  let g (z : K × DSL.Coord K) := (s.f p.1).hit z.1 z.2
  have hx : HolAt g p.2 :=
    ⟨s.b, fun _ a h => (s.rich _).smooth.hit.hol p.2.1 p.2.2 a (fun _ ht =>
       let d := mem_disc.mp (h ht)
       ⟨d.fst.mono s.valid.offset_le, d.snd⟩)⟩
  exact ((HasDifZ.const p.1).pair (hc.pair (hx.hasDifZ w)) : _)

namespace Green
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {F : Site → A} (g : s.Green R u V F) (m : s.Port R u V)
include g m

omit [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [Cart A] in
lemma hol (hp : V p) :
    Hol (F ∘ s.place) (packet s.f R u p) :=
  fun _ a h => g (probe_of_packet a h) (m.near hp (h (by simp)))

lemma dif_direction (hp : V p) (hF : HolAt F (s.place p)) (i : Fin 4) :
    difZ (F ∘ s.place) p (s.direction p i) =
      difZ F (s.place p) (0, 0, fun j => s.jac p j i) := by
  have h := (s.place_direction p i).comp hF
  have hw : HolAt (F ∘ s.place) p := by
    refine ⟨2*R, fun _ a t => g.hol m hp a ?_⟩
    exact fun _ h => m.toRates.near_of_high (m.on hp) (t h)
  have e := (((HasDifZ.const p.1).pair (HasDifZ.id (x := p.2) (v := (s.direction p i).2))).comp hw).difZ
  exact (e.symm.trans h.difZ : _)

lemma dx_eq (hp : V p) (hF : HolAt F (s.place p)) (x : K4) :
    ∑ i, ((s.jac p)⁻¹.mulVec x) i • difZ (F ∘ s.place) p (s.direction p i) =
      difZ F (s.place p) (0, 0, x) := by
  simp only [g.dif_direction m hp hF]
  let J := s.jac p
  let c := J⁻¹.mulVec x
  have hx : J.mulVec c = x := by
    have d : IsUnit J.det := ((m.posed hp).jac_low.ne_zero).isUnit
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ d, Matrix.one_mulVec]
  let col (i) : Site := (0, 0, fun j => J j i)
  have sum : ∑ i, c i • col i = (0, 0, x) := by
    apply Prod.ext
    · simp [Prod.fst_sum, col]
    apply Prod.ext
    · simp [Prod.fst_sum, Prod.snd_sum, col]
    funext j
    simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, col, Pi.smul_apply, smul_eq_mul]
    exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans (congrFun hx j)
  let L := hF.difZLinear
  change ∑ i, c i • L (col i) = L (0, 0, x)
  rw [← sum, map_sum]
  simp only [map_smul]

lemma dx (hF : ∀ y, HolAt F y) (x : K4) : s.Green R u V (fun y => difZ F y (0, 0, x)) := by
  intro γ h hp
  have c (i) : Arc (fun t => ((s.jac (γ t))⁻¹.mulVec x) i) := by
    refine Arc.sum (s := Finset.univ) (f := fun t j => (s.jac (γ t))⁻¹ i j * x j) (fun j _ => ?_)
    have a : Arc (fun t => (s.jac (γ t))⁻¹ i j) := m.arc_jac_inv hp h i j
    exact a.mul (.const _)
  have d (i) := (g.hol m hp).arc_difZ (m.toRates.wide (m.on hp)) h.arc
    (m.toRates.arc_direction h i) (fun _ ht => h.near ht)
  refine (Arc.sum (s := Finset.univ) (f := fun t i =>
    ((s.jac (γ t))⁻¹.mulVec x) i • difZ (F ∘ s.place) (γ t) (s.direction (γ t) i))
    (fun i _ => (c i).smul (d i))).congr ?_
  exact fun _ ht => g.dx_eq m (m.near hp (h.near ht)) (hF _) _

end Green

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Stitch
