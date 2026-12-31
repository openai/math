module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportContracts

/-!
# A reusable receipt for synthetic WKB calls

One certification of the WKB insertion process works for many calls,
varying not just the ink but also the candidate metric. This matters
for Lipschitz estimates, and also for replays to extract additional
structure (e.g., support in the grading). The receipt is for the WKB
solver with unmodified metric input; feed an actual patched field as
needed.

* Choose any billing mileage, including short (present-year only)
  when there's no future staffing. This changes no effective outputs.
* Choose probes and width. To use a call, check the metric and program
  against them; the effective outputs are then available in that ground
  grammar.
* Using empty probe test and largest width gives a basic check that
  covers all eligible calls, yet with enough information for
  replay: a dummy index for polynomial dependences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Radial Crown Counter

variable [Request] [Design] [Forecast]

section
variable [Zoom]

namespace Roster

variable {β ρ : Type} (r : Roster)

abbrev letter (w : Year) := r.plan.Badge (r.plan.menus (r.meter w).m)

/-- Activation configuration for the chosen geometry and mileage. -/
def table (w : Year) (e : Terrain r.plan β ρ) (A : DSL.Ground β ρ → Prop) :
    Agency r.plan (r.letter w) β ρ where
  meter := r.meter w
  stamps := Stamps.badge ..
  D := {n | n.size ≤ r.y.depth}
  Λ := r.lam
  terrain := e
  air := A
  wA := 1000 * r.toll.charge
  Ω _ := phase
  ether := Pool.ether e.offers
  relax := false
  frugal _ := ∅
  noPay _ := False

end Roster

namespace Docket

variable (d : Docket)

abbrev screenplay (i : Ink) (g : Sheet) : Screenplay d.plan ℕ Unit where
  program j c := i (c.2 ()) j.stand j.cell
  bed c := Crew.complexify (slice g (c.2 ()))

def repeatAir (W : Zones.Weather) (f : DSL.Ground ℕ Unit) : Prop :=
  ∃ f₀, d.weatherAir W f₀ ∧ f = fun _ => f₀ ()

def repeatTerrain : Terrain d.plan ℕ Unit :=
  d.map.reindex (casePull (fun _ => ()) (fun _ => id))

def relay (y : Year) (W : Zones.Weather) : Agency d.plan (d.letter y) ℕ Unit :=
  d.table y d.repeatTerrain (d.repeatAir W)

/-- Scenario for a fixed call. -/
abbrev here (v : K) : Score.Cases ℕ Unit := (0, fun _ => v)

variable [Pen.Press]

structure Receipt (y : Year) (W : Zones.Weather) (w : ℝ) (u : User (d.relay y W)) : Prop where
  license : (d.relay y W).Licensed
  booking : u.Booking
  porch : (d.relay y W).Porch u.root (w + d.fee)
  fixed {t n f} : u.root t n f → ∀ a b, f a = f b
  feeds {t n f} : u.root t n f → Zones.feeds (W.probes d.travel) f
  use {i : Ink} {g : Sheet} : d.Usable i → d.Trusted g →
    d.Thin i w → UniformZ w g → d.Worn i (W.probes 0) → On (W.probes 0) g →
    u.Use (d.screenplay i g).plays

abbrev Check (y : Year) := d.Receipt y .empty d.top

variable {d} {i : Ink} {g : Sheet} {y : Year} {W : Zones.Weather}

theorem Check.buy {u} (h : d.Check y u) (hi : d.Usable i) (hg : d.Trusted g) :
    u.Use (d.screenplay i g).plays :=
  h.use hi hg hi.thin hg.width
    (fun _ _ _ _ _ _ _ _ h => h.elim)
    (fun _ h => h.elim)

omit [Pen.Press] in
theorem relay_fixed {f} (h : (d.relay y W).ether f) (a b : ℕ) : f a = f b := by
  funext x
  have ag := Counter.Pool.agree h (a := (a, x.1)) (b := (b, x.1)) (z := x.2) (by
    rintro _ (⟨_, rfl⟩|⟨_, rfl⟩) <;> exact Filter.EventuallyEq.refl _ _)
  exact (of_eventually_nhdsZ ag :)

/-- Using any receipt to compute the same call. -/
theorem film_reply [Pen.Chief] (h : d.Valid) (b : d.Bills y)
    (u : User (d.relay y W)) (i : Ink) (g : Sheet) (v : K) :
    d.film i g v =
      reply d.y.depth (u.score (here v)) (u.ink 0 (d.screenplay i g).plays (here v)) := by
  have badged : (d.relay y W).stamps.Badged := .badge
  apply Eq.trans _ ((d.screenplay i g).screen d.cells.no_tone badged u (here v))
  have eq : (u.tape (here v)).guest = fun f => (d.cells.no_guest f).elim :=
    funext (fun f => (d.cells.no_guest f).elim)
  rw [eq, screen_years (m := (d.relay y W).m) (m' := d.m) _ rfl (b.leaf h)]
  rfl

end Docket
end

class ReceiptTheory [Pen.Press] : Prop where
  receipt [Zoom] {d : Docket} {y W w} :
    d.Ready → d.Bills y → d.Windy W → d.Band w → ∃ u, d.Receipt y W w u

namespace Docket.Ready
export ReceiptTheory (receipt)

theorem check [Pen.Press] [ReceiptTheory] [Zoom] {d : Docket} {y}
    (h : d.Ready) (b : d.Bills y) : ∃ u, d.Check y u :=
  h.receipt b h.empty h.toValid.band_top

end Docket.Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal
