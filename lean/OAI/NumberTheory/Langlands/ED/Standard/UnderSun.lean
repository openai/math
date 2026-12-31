module

public import OAI.NumberTheory.Langlands.ED.Standard.PencilActual
public import OAI.NumberTheory.Langlands.ED.Section.Geo.Azimuth
public import OAI.NumberTheory.Langlands.ED.Section.Geo.Horizon.Glow.Lone
import OAI.NumberTheory.Langlands.ED.Section.Geo.Horizon.Daylight

public section
namespace OAI.NumberTheory.Langlands.ED.Standard

open AG Division Section Section.Geo
open scoped Ac

attribute [local instance] elliptic_isScheme

variable {d e : Type} [Fintype d] [Fintype e] {R : Ac} {T : Target R}
    {P : BiAF R R R} {F : Assignment d R} {G : Assignment e R}

theorem daybreak (t : T.Effective) (a : BiPreserves T T T P)
    (f : Elliptic T F) (g : Elliptic T G) :
    ∃ H, Elliptic T H ∧ Nonempty ((skyHorizon d e).Glow P F G H) :=
  Horizon.daybreak (skyNoon d e) (elliptic t) (elliptic t) (elliptic t) t a f g

theorem unified (t : T.Effective) {H K} (h : Elliptic T H) (k : Elliptic T K)
    (p : (skyHorizon d e).Glow P F G H) (q : (skyHorizon d e).Glow P F G K) :
    p.Unified q :=
  Horizon.Glow.unified (skyNoon d e) (elliptic t) (elliptic t) (elliptic t) t h k p q

end OAI.NumberTheory.Langlands.ED.Standard
