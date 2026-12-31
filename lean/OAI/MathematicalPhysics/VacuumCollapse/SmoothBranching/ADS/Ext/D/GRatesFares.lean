module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Earlier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Album
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.RatesTravel

/-!
# Paying for motion

This contributes to activation in ADS `dann` (cf. F.C).

Use probes of pocket coordinates and sky simultaneously, at specified
widths. We arrange safe probes even through motion in an earlier chord.
We also need to run up through the transition wave bands, across the
scalloped roofs, arranging a different zone for the probes at each
width. For this we certify propagation of probes and of membership
in the zone.

Ultimately, for each band, probes should reach the roof of the *next*
band (even though the zone is disjoint from that roof: one can activate
in stages with successively higher roofs).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace G
namespace Wx
open ZoomCalc T.Glide DSL D.Geo DSL.Geo Campaign
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Probes in Cartesian coordinates -/

/-- We ask to be able to lift at the probe width. -/
def Trip (b : Ann K) (s : Scope) (A : K → KV 3) (x : K → KV 4) : Prop :=
  ∃ p, Probe b s A p ∧ Set.EqOn x (b.pocketChart ∘ p) delta

/-- Cartesian zone. -/
def patch (b : Ann K) (s : Scope) : Set (KV 4) :=
  b.pocketChart '' s.zone

abbrev tiny (y : Slip) := 2.10 * y.nextDialPrices.δ

/-- Path visible through a given earlier short chord, at any of its placements. -/
def brushes (c : Skein) (x : K → KV 4) : Prop :=
  ∃ w, c.Holds w ∧ ∃ t ∈ delta, 0 < w.chart.pad (x t)

/-- Consequences for Cartesian probes at good scopes.
We can visit any pocket representative at any time.
We can perturb slightly in Cartesian and sky directions.
Also, we see a fairly high price pose in any earlier chord chamber. -/
structure Visits (y : Slip) (b : Ann K) (s : Scope) (A : K → KV 3) (x : K → KV 4) :
    Prop where
  fair : Fair b s.toGauge A
  arc : Arc x
  patch {t} : t ∈ delta → x t ∈ patch b s
  admit (r) {t} : t ∈ delta → (y.nextDial.Admit b r (x t) ↔ y.nextDial.Admit b r (x 0))
  through {q τ} : τ ∈ delta → q ∈ b.pocketBand → x τ = b.pocketChart q →
    ∃ p, Probe b s A p ∧ p τ = q ∧ Set.EqOn x (b.pocketChart ∘ p) delta
  nudge {B x'} : Arc B → Arc x' →
    (∀ t ∈ delta, (B t, x' t) ∈ disc (tiny y) (A t, x t)) → Trip b s B x'
  sees {c} : Earlier b y c → brushes c x → c.Sees (4 * c.pitch) x

/-- An altitude restriction for warm zones should be upwards closed
and insensitive to the warm width. -/
structure Safe (y : Slip) (S : Set K) : Prop where
  close : ZoneSafe y S
  up {x z} : x ∈ S → Fuzzy x z → z ∈ S

/-- Scopes to be used in a chamber: rates make sense compatibly,
the zone is stable through legs and probes have good geometry. -/
structure Plan (y : Slip) (b : Ann K) (s : Scope) : Prop where
  radial : s.radial = (fun x => kappa y x / 2)
  legit {p} : p ∈ s.zone → Legit y s.toGauge (p 2)
  field {p} : p ∈ s.zone → p 2 ∈ field y
  band {p} : p ∈ s.zone → p ∈ b.pocketBand
  patch {p} : p ∈ b.pocketBand → (b.pocketChart p ∈ patch b s ↔ p ∈ s.zone)
  level {x} : x ∈ Wx.patch b s → b.level x ∈ Wx.field y
  stay {p} : p ∈ s.zone → box (s.width p) p ⊆ s.zone
  wide {x} : x ∈ Wx.patch b s → disc (tiny y) x ⊆ Wx.patch b s
  pose {A p} : Probe b s A p → PoseLegit y p
  leg {c p q} : Earlier b y c → c.Leg p q → p ∈ s.zone → q ∈ s.zone
  visits {A x} : Trip b s A x → Visits y b s A x

/-! ## Earlier chords -/

/-- Entry for an effective edge. -/
def Edge {B : Type} (c : Skein) (E : Echo.Move B) : Prop :=
  ∃ (w : B → Wing K) (m : DSL.Move) (r : ℝ),
    E = Echo.rideOp (fun a => Silo.Tabs.ruling (w a)) m ∧ m.Legal r ∧
    0 ≤ r ∧ r ≤ c.ζ / 10 ∧
    (∀ a, c.Holds (w a)) ∧ (∀ a, Echo.Made (Silo.Tabs.ruling (w a)))

/-- Child dependency relation in Cartesian coordinates. -/
def follows (c : Skein) (x z : KV 4) : Prop :=
  ∃ p q, c.Leg p q ∧ x = c.b.pocketChart p ∧ z = c.b.pocketChart q

/-- A probe through observation: output analyticity along it.
To test it, also test through children. Depending on application, the
inputs, a scalar factor and other parameters may all vary along the probe. -/
structure Hears {B : Type} (y : Slip) (b : Ann K) (c : Skein) (E : Echo.Move B) : Prop where
  congr (a a' : B) {x f g} : Lifts f → Lifts g →
    (∀ z, follows c x z → f z = g z) → E a f x = E a' g x
  arc_mul {s A x} (a : K → B) (u : K → KC) {f : K → KV 4 → KC} :
    Plan y b s → Trip b s A x →
    (∀ t ∈ delta, Lifts (f t)) →
    (∀ z, Trip b s A z → (∃ t ∈ delta, follows c (x t) (z t)) →
      Arc (fun t => u t * f t (z t))) →
    Arc (fun t => u t * E (a t) (f t) (x t))

/-- Common depth movement rule in our field. -/
structure Journey (y : Slip) (b : Ann K) (x z : KV 4) : Prop where
  root : b.level x ∈ field y
  child : b.level z ∈ field y
  fuzzy : Fuzzy (b.level x) (b.level z)
  admit (r) : y.nextDial.Admit b r x ↔ y.nextDial.Admit b r z

/-- Also range according to the specific chord type. -/
structure Step (y : Slip) (b : Ann K) (c : Skein) (x z : KV 4)
    : Prop extends Journey y b x z where
  root_le : |b.level x| ≤ 2 * c.diam
  child_le : |b.level z| ≤ 2 * c.diam
  shallow : min (b.level x) (b.level z) ≤ 2e-7 * c.diam → b.level x < b.level z
  kappa : kappa y (b.level z) ≤ kappa y (b.level x)

structure Hops (y : Slip) (b : Ann K) (c : Skein) : Prop where
  step {x z} : follows c x z → Step y b c x z
  hears {B E} : Edge c (B := B) E → Hears y b c E
  pose {p} : PoseLegit y p → brushes c (b.pocketChart ∘ p) →
    Echo.Pose b c.fee c.cut c.ζ c.ζ p
  climate : Climate y b

/-- Also a uniform-width rule independent of chamber weather. -/
structure EchoWidth {B : Type} (c : Skein) (E : Echo.Move B) : Prop where
  arc_mul {r x} (a : K → B) (u : K → KC) {f : K → KV 4 → KC} :
    2 * c.cut ≤ r → Arc x → Set.MapsTo x delta (disc r (x 0)) →
    (∀ t ∈ delta, Lifts (f t)) →
    (∀ z, Arc z → Set.MapsTo z delta (disc r (z 0)) →
      (∃ t ∈ delta, follows c (x t) (z t)) → Arc (fun t => u t * f t (z t))) →
    Arc (fun t => u t * E (a t) (f t) (x t))

/-! ## Roofs -/

variable [Camera]

structure Outfit (y : Slip) (b : Ann K)
    (p : Band y.page → Picture) (a : ∀ i, (p i).Album) : Prop where
  ready i : (p i).Ready
  ann i : (p i).b = b
  dial i : (p i).d = y.nextDial
  fee i : (p i).fee = y.f * i.scale
  length i : (p i).ℓ = mon (y.f * i.scale)
  valid i : (a i).Valid

variable (y : Slip) (b : Ann K) {p : Band y.page → Picture} (a : ∀ i, (p i).Album)

/-- The thresholds we use. -/
def Range (r : ℝ) : Prop := r ∈ Set.Icc 1 1.2

def down (r : ℝ) : Roof y :=
  fun i => (a i).Under r

def below (r : ℝ) (i : Band y.page) (x : KV 4) : Prop :=
  ∃ z, Sight b x z ∧ (a i).Under r z (b.level x)

/-- The longer waves have to propagate probes too. We want their
zones and the shadows of all roofs to behave appropriately on lit
moves, feeding an observation from a child. -/
structure Gates (r : ℝ) (x z : KV 4) : Prop extends Journey y b x z where
  post (i) : below y b a r i z → below y b a r i x
  pass (i) :
    x ∈ patch b (activeScope y (down y a r) i) →
    z ∈ patch b (activeScope y (down y a r) i)

structure Ladder (r : ℝ) : Prop where
  kappa {i q} : q ∈ (activeScope y (down y a r) i).zone →
    kappa y (q 2) ≤ 2 * y.f * i.scope
  lower {i Y x} : x ≤ (0.99 : K) * (p i).diam → down y a r i Y x
  upper {i Y x} : down y a r i Y x → x ≤ (1.21 : K) * (p i).diam
  nested {i j Y x} : i ≤ j → down y a r j Y x → down y a r i Y x

  below_iff {q} : q ∈ b.pocketBand → ∀ i,
    below y b a r i (b.pocketChart q) ↔ down y a r i (q 3) (q 2)
  patch (i) (x) : x ∈ Wx.patch b (activeScope y (down y a r) i) ↔
    b.level x ∈ field y ∧ ∀ j : Band y.page, j.scale = i.scope → ¬below y b a r j x
  wide {i x} : b.level x ∈ field y → ∀ z ∈ disc (tiny y) x,
    below y b a r i z ↔ below y b a r i x
  /-- A trajectory at an eligible width cannot cross any roof. -/
  trip {s A x} : Plan y b s → Trip b s A x →
    ∀ i, ∀ t ∈ delta, below y b a r i (x t) ↔ below y b a r i (x 0)

  plan {s} : s ∈ active y (down y a r) → Plan y b s
  from_warm : Covers (warm y) (active y (down y a r))
  earlier {c x z} : Earlier b y c → follows c x z → Gates y b a r x z
  swoop {i j x z} : Swoop ((a i).coil j).wing z x → Gates y b a r x z

structure Flightplan : Prop where
  climate : Climate y b
  traction (i j) : Traction y ((a i).coil j) i
  ladder {r} : Range r → Ladder y b a r
  nested {r r'} : r ≤ r' → Covers (active y (down y a r)) (active y (down y a r'))

end Wx

open ZoomCalc Wx Geo Campaign in
class Fares : Prop where
  hops [Request] [Design] [Forecast] [Zoom] {b y c} :
    Earlier b y c → Hops y b c
  width [Zoom] {c : Skein} : c.Spun → ∀ {B E}, Edge c (B := B) E → EchoWidth c E
  warm_plan [Request] [Design] [Forecast] [Zoom] {y b} :
    Climate y b → ∀ {S}, Safe y S → ∀ {s}, s ∈ warmOn y S → Plan y b s
  safe_floor [Request] [Design] [Forecast] [Zoom] (y) {f} :
    0 < f → Low (2 * y.nextDialPrices.δ) f → Safe y {x | Fuzzy f x}
  day_plan [Request] [Design] [Forecast] [Zoom] {y b} :
    Climate y b → ∀ {T B}, Day y T B → Plan y b (dayScope y T B)
  fly [Request] [Design] [Forecast] [Zoom] [Camera] {y b p a} :
    Outfit y b p a → Flightplan y b a

namespace Wx.Climate
export Fares (warm_plan day_plan)
end Wx.Climate

namespace Wx.Outfit
export Fares (fly)
end Wx.Outfit

namespace Wx

open ZoomCalc T.Glide DSL D.Geo DSL.Geo Campaign
variable [Request] [Design] [Forecast] [Zoom]

theorem safe_univ (y) : Safe y Set.univ := ⟨fun _ _ _ _ => trivial, fun _ _ => trivial⟩

theorem Climate.plan_warm [Fares] {y b s} (h : Climate y b)
    (m : s ∈ warm y) : Plan y b s :=
  h.warm_plan (safe_univ y) m

omit [Request] [Design] [Forecast]
variable {b : Ann K} {u : Set Scope} {s : Scope}
  {A : K → KV 3} {x p : K → KV 4} {X : Type} [Arcs X] {f : KV 3 → KV 4 → X}

theorem Probe.trip (h : Probe b s A p) :
    Trip b s A (b.pocketChart ∘ p) :=
  ⟨_, h, fun _ _ => rfl⟩

theorem Trip.const (a : KV 3) {Q} (hz : Q ∈ patch b s) :
    Trip b s (fun _ => a) (fun _ => Q) := by
  obtain ⟨P, h, rfl⟩ := hz
  exact ((Fair.const a).probe_const h).trip

theorem Test.trip (h : Test b u f) (m : s ∈ u) (w : Trip b s A x) :
    Arc (fun t => f (A t) (x t)) := by
  obtain ⟨p, hp, e⟩ := w
  exact (h m hp).congr fun _ ht => congrArg _ (e ht).symm

theorem test_iff_trip :
    Test b u f ↔ ∀ ⦃s⦄, s ∈ u → ∀ ⦃A x⦄, Trip b s A x → Arc (fun t => f (A t) (x t)) :=
  ⟨fun h _ hs _ _ => h.trip hs, fun h _ hs _ _ w => h hs w.trip⟩

theorem Covers.trip {v} (h : Covers v u) (m : s ∈ u) (w : Trip b s A x) :
    ∃ s' ∈ v, Trip b s' A x := by
  obtain ⟨p, hp, e⟩ := w
  obtain ⟨s', m', hp'⟩ := h.probe m hp
  exact ⟨_, m', p, hp', e⟩

end Wx
end G
end

namespace Campaign
open ZoomCalc T.Glide DSL D.Geo DSL.Geo G G.Wx

namespace Earlier
export G.Fares (hops)
end Earlier

theorem PoseLegit.sees [Fares] [Request] [Design] [Forecast] [Zoom]
    {y p} (hp : PoseLegit y p) {b c} (h : Earlier b y c)
    (meets : brushes c (b.pocketChart ∘ p)) :
    c.Sees c.ζ (b.pocketChart ∘ p) := by
  cases h.ann
  exact (h.hops.pose hp meets).sees

end Campaign

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
