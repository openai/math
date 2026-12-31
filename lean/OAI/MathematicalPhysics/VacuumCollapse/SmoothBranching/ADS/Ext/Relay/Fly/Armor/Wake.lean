module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlideTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipGrip

/-!
# Along a quiet glider

Analytic width assertions for propagation along glider connectors,
as in ADS dann. The nominal geometry on the particular arc will be
stationary, even when making the year step in a much larger
non-stationary region. The assertions:

* Integration in an angular gap with relative width. Crucial when
  a need to resolve fine *depths* doesn't mean the angular widths
  are expensive. See `Echoes` (window criterion) and `D.Geo.Echo.Long`.
* Angular probe test for optics; see `D.Clip.Grips` for the
  velocity criterion and the price gain it gives.

Tests work with the stave family even as seen by changing observers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [Rider] [PiecerAll]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

def glass (a : Take) (z : Passport.Sky) : Pen.Glass K :=
  .make a.tau (Passport.base a.b.nom z) (Passport.stave a.stave z) (Passport.band a.band z)

/-- Stationarity and relative widths for moves and optical probes. -/
structure Wake (a : Take) : Prop where
  echoBare (e) : Echoes a.b.hall a.b.slip a.b.nom (fun v => (a.stave v).wing e)
  echo (e) : Echoes a.b.hall a.b.slip (Passport.base a.b.nom)
    (fun z => (Passport.stave a.stave z).wing e)
  still {x} : (∀ v y, |a.b.hall.level y| ≤ 2 * |a.b.hall.level x| →
        a.b.nom v y = a.b.hall.ann.gCart y) →
    ∀ (p : K4) (z z' : Passport.Sky) i,
      (glass a z).χ i (x,p) = (glass a z').χ i (x,p) ∧
      (glass a z).I i (x,p) = (glass a z').I i (x,p)
  grip :
    let b := a.b.hall
    let s := a.b.slip
    s.age ≠ 0 →
    (∀ v y, |b.level y| ≤ 10*s.dial.Ldiam → a.b.nom v y = b.ann.gCart y) →
    ∀ {F X₀ : ℝ} {x₀ : K} {u : K → K4},
      1000*s.dialPrices.Δ ≤ F → ExactPrice X₀ (max |x₀| s.dial.a) →
      Arc u → (∀ t ∈ delta, |u t 2| ≤ 3*s.dial.Ldiam ∧ u t ∈ b.ann.pocketBand ∧
        High F (u t - u 0) ∧ High (X₀+F) (u t 2 - x₀)) →
      ∀ z : K → Passport.Sky,
        D.Clip.Grips b.ann X₀ s.dialPrices.Δ u a.tau (Passport.base a.b.nom ∘ z)
          (Passport.stave a.stave ∘ z) (Passport.band a.band ∘ z)

end

class Echo : Prop where
  wake [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Take} :
    p.OK → a.role = .fly → a.Valid p → Wake a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor
