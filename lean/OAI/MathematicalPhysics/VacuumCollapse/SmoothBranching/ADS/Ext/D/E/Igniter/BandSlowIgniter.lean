module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandCadence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Blink

/-!
# Igniting the cutoff correction

ADS `dann`, cutting step (F.D10 cutoff control).
We give a rule assigning marker launches with fixed unmarked launches.
The rule takes letters addressed to individual cells and harmonics
on individual edges. Outputs obey the launch contracts, including the
sensitive shear tests. On an edge, taking a full product and reading out
the result at the addressed harmonic recovers the desired letter times a stamp,
up to costed error.

Here the harmonic is refined: we don't combine all resonances or mask Fourier
modes with the same ultimate output, or even combine the two polarizations.
Think of this as paying one G ticket at a time from one full-product edge
and one pulse. The estimate given here is with the spark arguments at a
*visit*, just as in `Microwave.Delivery` (and not a full output estimate with
polarization, vacuum feedback etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Igniter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place G.Head Engine Engine.Aurora Engine.Microwave
open scoped Classical

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-- A schedule of installed unmarked launches. -/
abbrev Board (a : Atlas b) := a.Cell → Target b.page → Prop

/-- Light test through the cell; independent of the actual beam footprint. -/
def Lit (a : Atlas b) (pred : KV 4 → G.Hue b.page → Prop) (c : a.Cell) (h : Target b.page) :=
  ∀ p, b.Shutter p → p ∈ Glass.window b.d (a.y c) → pred (b.ann.pocketChart p) h.hue

/-- Modest assumptions on scalar rates; also blink prerequisites
and admissibility (for soft G) of every installed edge. -/
structure Supply (j : Jar b) (A : Board j.a) : Prop where
  pane : Pane j.a
  limit : KHuge j.g.limit
  price : Price 0 j.g.limit
  mesh (h) : j.g.tau * j.g.mesh h ≠ 0
  tick (h) : Price (-(b.f * h.band.grid)) (j.g.tau * j.g.mesh h)
  stamp (h) : j.toll h dims.stamp ≤ b.f * h.band.pulse
  cheap (h) (γ) : γ ≠ dims.stamp → j.toll h γ ≤ b.f * h.band.gap * 256.99
  lift (t) : Lifts (fun c => A c t)
  works {c t} : A c t → j.a.works c (.cut t)
  book {c t} : A c t → Age.book j.a c (.cut t)
  soft {c t} : A c t → Lit j.a j.soft c t

/-! ## Letters -/

/-- One scalar per cell, target, edge, knot, tick, mask index. -/
abbrev Letter (a : Atlas b) :=
  a.Cell → Target b.page → Bool → K → K → K → Text

/-- Score on the target hue. -/
def tone {m : Menu} (t : Target m) (k i z : K) : Row m K :=
  ((t.embed k, t.embed i), z)

/-- Ordinary tests at a single address. -/
structure Letter.One (j : Jar b) (A : Board j.a) (s r : ℝ)
    (c : j.a.Cell) (t : Target b.page) (k i z : K) (f : Text) : Prop where
  text : Text.Valid b f (.day b s)
  focus {v p} : f v p ≠ 0 → Focus j.a c p
  price (v p) : Price r (f v p)
  install : f ≠ 0 → A c t
  hard : f ≠ 0 → Lit j.a (j.hard .cut) c t
  knot : f ≠ 0 → k ≠ 0
  raw : f ≠ 0 → Raw b.f j.g 0 t.hue (tone t k i z)

structure Letter.Valid (j : Jar b) (A : Board j.a) (s r : ℝ) (L : Letter j.a) : Prop where
  lift (t e) : LiftsOn
    (fun x : j.a.Cell × (K × K × K) × K × KV 4 =>
      L x.1 t e x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2)
    {x | CartInt x.2.1}
  one (c t e) {k i z} : IntK k → IntK i → IntK z →
    Letter.One j A s r c t k i z (L c t e k i z)
  slow (c t e) {k i z} (v p) : IntK k → IntK i → IntK z →
    Slow (b.f * t.hue.band.pulse) fun n =>
      KC.wave (n * (k * j.g.pool t.pool + i / j.g.mesh t.hue)) * L c t e k i (z+n*k) v p

/-! ## Shots -/

abbrev Shot (a : Atlas b) := Stem a → Light

abbrev Salvo (a : Atlas b) := Part → Shot a

def Shot.spark {a : Atlas b} (f : Shot a) (P : a.Cell → Ray b.page → Fin 2 → KC) : Kick a :=
  fun k u => f k u • P k.c k.r

def load {a : Atlas b} (u : Salvo a) (f : Shot a) : Salvo a :=
  Function.update u dims.mark f

abbrev ask {m : Menu} (t : Target m) (e : Bool) :=
  (Node.root (.cut t)).ask e

/-- The cut agenda. -/
def agenda (j : Jar b) (s : ℝ) : Show j :=
  ⟨(Age.cut s).program j.a, b.dayX s, b.dayT s, none⟩

structure Shot.Ready (j : Jar b) (s : ℝ) (w : Widths) (f : Shot j.a) : Prop where
  lift : LiftsOn (Function.uncurry f) {z | CartInt z.1.2.2}
  fit {k} (ne : f k ≠ 0) :
    Spark.Fit (agenda j s).program j.g w k.c k.r k.x
  soft (k) : Soft b w (Spark.toll (agenda j s).program k.r k.x) (f k)
  fare {k} (ne : f k ≠ 0) : (agenda j s).Fare w k

structure Shot.Good (j : Jar b) (A : Board j.a) (s : ℝ) (i : Part)
    (p : ℝ) (f : Shot j.a) : Prop where
  ready : Shot.Ready j s (.day b s) f
  warm : i ≠ dims.mark → ∀ w : Widths, b.blank ≤ w.x → Shot.Ready j s w f
  slow (k : Stem j.a) (u : KV 4) (q : Shear b.page) :
    Shear.YoungRay k.r → CartInt k.x → k.r.Visible k.x →
      Slow (j.toll q.hue q.tag) fun n =>
        KC.wave (n * (q.b k.word / j.g.mesh q.hue)) * f (k.shift q n) u
  ray {k} : f k ≠ 0 → ∃ t e, k.r = (ask t e).hit i ∧ A k.c t
  head {k} : f k ≠ 0 → k.x (0,.head) = 1
  knot {k} : f k ≠ 0 → k.x (0,.knot) ≠ 0
  price (k u) : Price p (f k u)

/-! ## Reading -/

/-- Cut invoices of one address, positive orientation. -/
structure Order {m : Menu} (t : Target m) (k i z : K) (x : Chit m K) : Prop where
  dated : (Node.root (.cut t)).Dated x
  head : x (0,.head) = 1
  knot : x (0,.knot) = k
  tick : x (0,.tick) = i
  mask : ∑ γ, x (0,.foil γ) = z

def flakes {a : Atlas b} (u : Salvo a) (c : a.Cell) (e : Ask b.page)
    (x : Chit b.page K) (ξ : K) (p : KV 4) (v : K) : KC :=
  ∏ i, u i (c, e.hit i, (e.hit i).cap x) (mark a c (e.hit i) ξ p v)

/-- Isolate the edge-product and read with fee. -/
def receipt (j : Jar b) (u : Salvo j.a) (c : j.a.Cell) (t : Target b.page) (e : Bool)
    (k i z ξ : K) (p : KV 4) (v : K) : KC :=
  ∫ᶻ x, if Order t k i z x then
    KC.phase (j.a.bar c (.cut t) (x (0,.cash) * b.mz) ξ p - 2*K.pi * j.g.pool t.pool * z)
    * flakes u c (ask t e) x ξ p v
  else 0 ∂gridZ

structure Shot.Sends (j : Jar b) (A : Board j.a) (s r : ℝ)
    (u : Salvo j.a) (f : Shot j.a) (L : Letter j.a) : Prop where
  good : Shot.Good j A s dims.mark (r - 4*b.pulse) f
  live {c t e x} : f (c,(ask t e).hit dims.mark,x) ≠ 0 →
    L c t e (x (0,.knot)) (x (0,.tick)) (x (0,.foil dims.stamp)) ≠ 0
  delivered {c t e k i z ξ p v} : IntK k → IntK i → IntK z → ξ ∈ unitZ.set →
    p ∈ Glass.window b.d (j.a.y c) →
      Price (r + 0.1*b.d)
        (receipt j (load u f) c t e k i z ξ p v -
          stamp j.a c (ask t e) ξ p • L c t e k i z v p)

/-- Solution at a fixed cut age. -/
structure Kit (a : Atlas b) where
  spare : Salvo a
  draw : Letter a →ₗ[KC] Shot a

structure Kit.Valid (j : Jar b) (A : Board j.a) (s : ℝ) (k : Kit j.a) : Prop where
  good {i} : i ≠ dims.mark → Shot.Good j A s i 0 (k.spare i)
  sends {r L} : Letter.Valid j A s r L →
    Shot.Sends j A s r k.spare (k.draw L) L

class Law [Request] [Design] [Forecast] : Prop where
  get [Zoom]
    {b : Book} {j : Jar b} {A : Board j.a} (h : Supply j A)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 0.75) : ∃ k, Kit.Valid j A s k

/-! ## Polarization and launch -/

variable {j : Jar b} {A : Board j.a} {s p : ℝ} {w : Widths} {f : Shot j.a} {i : Part}
  {P : j.a.Cell → Ray b.page → Fin 2 → KC}

theorem Shot.spark_ne {k} (ne : f.spark P k ≠ 0) : f k ≠ 0 := by
  intro e
  apply ne
  funext u
  rw [Shot.spark, e, Pi.zero_apply, zero_smul]; rfl

theorem Shot.Ready.offers (h : Shot.Ready j s w f)
    (ok : (agenda j s).Sound) (hP : Lifts (Function.uncurry P)) :
    (agenda j s).Offers w (f.spark P) := by
  refine ⟨⟨fun ne => h.fit (Shot.spark_ne ne), ?_, ?_⟩, fun ne => h.fare (Shot.spark_ne ne)⟩
  · intro c r x
    exact (h.soft (c,r,x)).shape ok.program.pad.2 ok.program.pulse.2 (P c r)
  · refine (h.lift.mono ?_).smul (hP.comp (.pair LiftsOn.id.fst.fst LiftsOn.id.fst.snd.fst)
      (Set.mapsTo_univ _ _))
    exact fun _ hx => cartInt_pi.mpr fun i => cartInt_k.mpr (hx i)

theorem Shot.Good.contract (h : Shot.Good j A s i p f)
    (ok : (agenda j s).Sound) (hP : Lifts (Function.uncurry P)) :
    (agenda j s).Contract (f.spark P) := by
  refine ⟨h.ready.offers ok hP, fun _ k u q z yr ix vx => ?_⟩
  simp only [Shot.spark, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  exact (h.slow k u q yr (cartInt_pi.mpr fun i => cartInt_k.mpr (ix i)) vx).mul
    (.const (P k.c k.r z))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Igniter
