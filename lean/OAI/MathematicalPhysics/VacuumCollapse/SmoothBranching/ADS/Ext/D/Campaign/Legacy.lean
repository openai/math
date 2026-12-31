module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Earlier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Radios
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareTreaty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesStaff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Match
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Slide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Currency

/-!
# Legacy audit of the main earlier oracle

We record which earlier chords may supply the oracle for this era; probe,
regularity and rotation guarantees are needed for subsequent WKB solves
and elimination. In particular these include a slit criterion for its
phase-space pigments and the bandwidth and geometry debts for rides.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc T.Glide E.Engine Geo
open Silo Silo.Tabs
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

abbrev width (y : Slip) : ℝ := y.f * db y.page * c 13.55
abbrev charge (y : Slip) : ℝ := y.f * db y.page * 100000

def aperture (y : Slip) : Avg.Port :=
  {xp | Price (-3 * y.nextDialPrices.pi) xp.2 ∧ Low (3 * y.nextDialPrices.pi) xp.2}

def PoseSafe (y : Slip) (X : K → K4) : Prop :=
  PoseLegit y X ∧ Fuzzy |X 0 2| (10 * y.nextDial.Hdiam)

def weather (i : G.Issue) : Weather (Fin 3) :=
  iso (1000 * charge i.y) ∪ {q | ∃ (X : K → K4) (a : K → Air),
    PoseSafe i.y X ∧ q = ray (fun t => (a t, i.ann.pocketChart (X t)))}

def rank : Load → Year.Rank
  | .bare | .first => 0
  | .second => 1
  | .full => 2

/-- Economy of one available echo. -/
structure Ride (i : G.Issue) (z : Slip) (l : Load) (t : Skein) (wing : Air → Wing K)
    (m : DSL.Move) (band σ : ℝ) : Prop where
  legal : m.Legal band
  span : band ≤ z.year.η * c 60
  earlier : Earlier i.ann i.y t
  made (a) : Echo.Made (ruling (wing a))
  quality : DSL.Palette.Quality (charge i.y) (charge i.y) z.year.η
    ⟨band, fun (_ : Unit) a => ruling (wing a)⟩
  funded : t.Funded wing (weather i) (z.year.η * c 60) σ (charge i.y)
  loaded : l ≠ .bare
  first : l = .first → t.k = 0
  second : l = .second → t.k ≠ 1

/-- Periodic or rotation symmetry; a sends to b by f. -/
def Dance (i : G.Issue) (a b : Air) (φ : Rotate.Iso) : Prop :=
  ∃ d : Sky, a = d + b ∧
    ((Beat .entered i.y.time i.h.mz d ∧ φ = .ident) ∨ (d 2 = 0 ∧ φ = d.turn))

/-- Momentum slit at the given pose. -/
def Slit (i : G.Issue) (b : ℝ) (x p : K4) : Prop :=
  let π := i.y.nextDialPrices.pi
  let q := (mer i.ann x false)ᵀ *ᵥ p
  ExactPrice b (q 0) ∧ High (b - 2 * π) (q 1) ∧
    High (b - π) (q 2) ∧ High (b - π) (q 3)

abbrev halo (i : G.Issue) (x : K4) : Prop :=
  Fuzzy |i.h.level x| (10 * i.y.nextDial.Hdiam)

/-- Audit of the oracle for earlier layers. The eras involved are `i.y`
and the following era `z`; this does not assert their own validity,
which is assumed in addition to the audit. -/
structure Legacy (i : G.Issue) (z : Slip) (o : Oracle) : Prop where
  valid : o.Valid
  width : o.w = Campaign.width i.y
  base : o.base = z.x * z.page.v 220
  cost (l) : o.cost l = 0.9 * z.year.cheap (rank l)
  lambda : o.Λ = i.h.lam
  aperture : o.Ω = Campaign.aperture i.y
  signal (l) : (o.cue l).cue = {f | Cue (weather i) (Function.uncurry f)}
  width_cue {l f} : f ∈ (o.cue l).cue →
    UniformZ (1000 * charge i.y) (Function.uncurry f)
  arc_cue {l f} : f ∈ (o.cue l).cue → ∀ {X}, PoseSafe i.y X →
    ∀ (a : K → Air), Arc (fun t => f (a t) (i.ann.pocketChart (X t)))
  sky_cue {l f} : f ∈ (o.cue l).cue →
    ∀ x, halo i x → ∀ a a', f a x = f a' x
  venue (l j k) : (fun a x => o.venue a x j k) ∈ (o.cue l).cue
  venue_width : UniformZ (i.y.x * c 98) (Function.uncurry o.venue)
  venue_symm (a x) : (o.venue a x).IsSymm
  venue_real (a x j k) : star (o.venue a x j k) = o.venue a x j k
  venue_exact (a x) : halo i x → ∀ j k, o.venue a x j k = i.ann.gCart x j k
  echo {l E} : E ∈ (o.cue l).move →
    ∃ t wing m band σ,
      E = Echo.rideOp (fun a => ruling (wing a)) m ∧ Ride i z l t wing m band σ
  ether_uniform : ∃ w, ∀ l f, o.ether l f → UniformZ w (Function.uncurry f)
  ether_hol {l f} : o.ether l f → ∀ a xp, xp ∈ o.Ω →
    Hol (Function.uncurry f) (disc (1000 * charge i.y) (a, xp))
  ether_pose {l f} : o.ether l f →
    ∀ {X}, PoseSafe i.y X → ∀ {p}, Arc p →
    ∀ {b}, b ≤ Campaign.width i.y → (∀ t ∈ delta, Slit i b (X t) (p t)) →
    ∀ (a : K → Air), Arc (fun t => f (a t) (i.ann.pocketChart (X t), p t))
  ether_sky {l f} : o.ether l f →
    ∀ x p, halo i x → ∀ a a', f a (x, p) = f a' (x, p)
  venue_dance {φ a b} : Dance i a b φ → o.venue a = φ.pull (o.venue b)
  symmetry {l} {F : Rotate.Map} {a b g g'} : Dance i a b F.iso →
    o.Ready l a g → o.Ready l b g' → Rotate.FieldMatch F Set.univ g g' →
    Rotate.FieldMatch F Set.univ (o.serve l a g) (o.serve l b g') ∧
    ∀ c Y, 0 < c → Rotate.PhaseDomain F Y c o.Ω o.Ω →
      Rotate.PhaseMatch F Y c 2 (o.light l a g) (o.light l b g')
  equal {l a b U g g'} :
    o.Ready l a g → o.Ready l b g' → WideZ U → Set.EqOn g g' U →
    (∀ f ∈ (o.cue l).cue, Set.EqOn (f a) (f b) U) →
    (∀ f, o.ether l f → ∀ xp ∈ o.Ω, xp.1 ∈ U → f a xp = f b xp) →
    (∀ E ∈ (o.cue l).move, ∀ f h, Lifts f → Lifts h → Set.EqOn f h U →
      Set.EqOn (E a f) (E b h) U) →
    Set.EqOn (o.serve l a g) (o.serve l b g') U ∧
    ∀ xp ∈ o.Ω, xp.1 ∈ U → o.light l a g xp = o.light l b g' xp
  second_outside {a g x} : o.Ready .second a g →
    3 * i.y.nextDial.Odiam ≤ i.h.level x →
    o.serve .second a g x = o.serve .bare a g x ∧
    ∀ p, (x, p) ∈ o.Ω → o.light .second a g (x, p) = o.light .bare a g (x, p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
