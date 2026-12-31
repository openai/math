module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.ORoot

/-!
# Angular checks on the relay layers

For activation, cf. ADS breact and rgeo.

We want both the hard (mask) and tile apertures illuminated at
the nominal shell in the requested scanner angles. Furthermore the
hard aperture should be illuminated at knot samples in complementary
directions.

Here are layer-local criteria on the geometry that we can use to
verify these openings; in particular these use the pre-gluing coordinates
of the shooting families. They're posed on the full current-year
crop.

The gliding layer is special as it comes very close to directions we
are asked to illuminate. There we can claim exemptions whenever
incidence transport is set up (the `haze` argument).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc DSL Silo
open scoped Matrix

variable [Request] [Design] [Forecast] [PiecerAll]

section
variable [Zoom]

abbrev Mask := K → (K4 × KV 3) → K

/-- Angular gap from the requested scanner directions. -/
def Gap (a : Take) (haze : Mask) (v : K) (x u : K4) : Prop :=
  ∀ ξ : KV 3, ξ ⬝ᵥ ξ = 1 → a.b.hall.Scan a.b.slip.X 0.03 x →
    a.b.hall.Cone (a.b.hall.coneWidth a.b.slip.X 0.03) x ξ →
    haze v (x, ξ) ≤ 0.99 →
    let p := ktx (-OpticK.root (a.b.nom v x) ξ) ξ
    100 * (a.band v x)^2 * (p ⬝ᵥ p) ≤ (p ⬝ᵥ u)^2

/-- The angular checks on a take. -/
structure Litmus (a : Take) (haze : Mask) : Prop where
  hard {v e b} : 0 < (a.half e v).light b →
    Gap a haze v ((a.half e v).win.pos b) ((a.half e v).guide.heading b)
  tile {v e b} : 0 < (a.half e v).flag b →
    let x := (a.half e v).win.pos b
    Gap a haze v x ((a.b.nom v x)⁻¹ *ᵥ (a.half e v).grad b)
  duo {v e e' b b'} : e ≠ e' →
    0 < (a.half e v).light b → 0 < (a.half e' v).light b' →
    (a.half e v).win.pos b = (a.half e' v).win.pos b' →
    ∃ c : K, (a.half e v).guide.heading b = c • (a.half e' v).guide.heading b'
  time {v e b} : 0 < (a.half e v).light b →
    10^100 * a.band v ((a.half e v).win.pos b) ≤ |(a.half e v).guide.heading b 0|

end

variable [Block] [Aperture] [Vista] [Bell] [Rider]

/-- No exemption needed on this layer. -/
def Always (r : Role) : Prop :=
  ∀ [AlmanacTables] [Zoom] [Desk] [Calendar],
    ∀ {p : Province}, p.OK → ∀ {s : Stagebill}, s.OK p → s.i = 0 →
    ∀ {a : Take}, a.role = r → a.plays → a.b = s.b → a.crop = .full →
    Litmus a 0

class RimArc : Prop where
  ok : Always .rim

class ArcArc : Prop where
  ok : Always .arc

class TwinArc : Prop where
  bridge : Always .bridge
  mate : Always .mate

class WallArc : Prop where
  ok : Always .wall

class PoleArc : Prop where
  ok : Always .pole

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare
