module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RxDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set
open scoped ENNReal

namespace BSD.P2
namespace Guard

variable {F : Level}

/-- Raw depth of one prescription at a point. -/
def depth (v : Place F) (P : Rx) : Point F → ℝ
  | none => P.x.down F v
  | some x => P.seam.down F x

section Finite

variable (w : FPlace F)

/-- Weight. -/
def weight (v : Place F) (P : Rx) : Point F → ℝ≥0∞
  | none => index w * ENNReal.ofReal (P.x.down F v) / ENNReal.ofReal (period w)
  | some x => ENNReal.ofReal (P.seam.down F x)

/-- Test sum in a deck orbit. -/
def finiteSum (v : Place F) (O : Set F.Time) (P : Rx) (x y : Point F) : ℝ≥0∞ :=
  ∑' z : points O, weight w v P z * min (M w x y) (M w x z)

/-- Finite-place cost. Each orbit is tested via every possible basepoint `b`. -/
def finiteCost (P Q : Rx) : ℝ≥0∞ :=
  ⨆ b : F.Time,
    let v := b.g • Place.finite w
    ⨆ x ∈ points (orbit w b), ⨆ y ∈ points (orbit w b),
      ⨆ (_ : 0 < depth v P x) (_ : 0 < depth v Q y),
        finiteSum w v (orbit w b) (P + Q) x y

end Finite

section Arch

variable (w : IPlace F)

/-- One ray's integrand (`z` seen in the ray's own signed coordinates). -/
def ray (g : F.G) (P : Rx) (z t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (P.seam.down F ⟨t,g⟩) / ENNReal.ofReal |Real.exp (-t) - z|

/-- Archimedean test at a proposed separator. -/
def archEval (g : F.G) (P : Rx) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (P.x.down F (g • Place.infinite w)) / ENNReal.ofReal |z| +
  ((∫⁻ t : ℝ, ray g P z t) + (∫⁻ t : ℝ, ray (g * w.conjOver ℚ) P (-z) t)) / 2

/-- Both orientations are tested; simultaneous reversal just replaces the
separator by its negative. -/
def archCost (P Q : Rx) : ℝ≥0∞ :=
  ⨆ g : F.G,
    let v := g • Place.infinite w
    ⨆ x ∈ points (chart w g), ⨆ y ∈ points (chart w g),
      ⨆ (_ : 0 < depth v P x) (_ : 0 < depth v Q y),
        ⨅ z ∈ uIoo (coord g x) (coord g y), archEval w g (P + Q) z

end Arch
end Guard

def cost (F : Level) (w : Place F) (P Q : Rx) : ℝ≥0∞ :=
  match w with
  | .finite v => Guard.finiteCost v P Q
  | .infinite v => Guard.archCost v P Q

/-- The indicated pole is a guard meeting the costs, at the given level. -/
structure GuardsAt (F : Level) (P Q : Rx) (G : Pole) : Prop where
  nonneg : 0 ≤ G
  pin : G.IsPin
  left : P.AtLevel F
  right : Q.AtLevel F
  level : G.AtLevel F
  bound (w : Place F) : cost F w P Q ≤ ENNReal.ofReal (G.down F w)

/-- There is a common level witnessing the guard costs. -/
def Guards (P Q : Rx) (G : Pole) : Prop := ∃ F, GuardsAt F P Q G

theorem Guards.nonneg {P Q : Rx} {G : Pole} (h : Guards P Q G) : 0 ≤ G := h.choose_spec.nonneg

theorem Guards.pin {P Q : Rx} {G : Pole} (h : Guards P Q G) : G.IsPin := h.choose_spec.pin

theorem GuardsAt.guards {F : Level} {P Q : Rx} {G : Pole} (h : GuardsAt F P Q G) :
    Guards P Q G := ⟨F, h⟩

/-- All costs are finite, and vanish off a finite set of places. -/
structure FiniteCosts (F : Level) (P Q : Rx) : Prop where
  lt_top (w : Place F) : cost F w P Q < ⊤
  finite : Set.Finite {w : Place F | cost F w P Q ≠ 0}

open Classical in
/-- With finite costs, least pin guard at level `F` (assumes inputs at that
level; returns 0 on failure of finite costs). -/
def leastGuard (F : Level) (P Q : Rx) : Pole :=
  if h : FiniteCosts F P Q then
    Pole.ofPlaces F (Finsupp.ofSupportFinite (fun w => (cost F w P Q).toReal) <|
      h.finite.subset (fun w hw he => hw (show (cost F w P Q).toReal = 0 by rw [he]; rfl)))
  else 0

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
