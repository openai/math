module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Prototype
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Davit
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Hook
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Taut

/-!
# Winch

Prepare criteria for a sleeve calendar. Client conditions, for each step:
kinematics (`Winch.Power`, `Fires`); and if attaching, also panel and
record conditions (`Serves`, `Quiet`, `Finishes`).

Conditions can be checked **before** any choice of schedule and error
constants (uniform over the finite sequence of steps) or gap certificate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications.Sweep _root_.CategoryTheory UpperHalfPlane

/-- Attachment data on effective stations; also used before dressing. -/
structure Winch (X Y : Davit) (t : ℚ) where
  readX : X.Reading
  readY : Y.Reading
  S : X.Act ⥤ Y.Act
  L : X.Coef ⥤ Y.Act
  β : (readX t ⋙ L) ⟶ S

namespace Winch

variable {X Y Z : Davit} {t : ℚ} {d : ℕ}

abbrev x (w : Winch X Y t) := X.inn w.readX
abbrev y (w : Winch X Y t) := Y.inn w.readY

-- Hook independent of schedule, also tests u at small positive/negative
-- labels.
structure Holds (w : Winch X Y t) (c : Cable d X.dial Y.dial)
    (π : Y.dial.C ⟶ Y.dial.C) : Prop where
  gives {r : Schedule} {n} : r.G.label n = t →
    w.y.Gives r n (X := w.x.slot) w.L
  exact : TriCat.Exact w.S
  shows : Y.dial.Shows Y.dial π c.r
  source (u : ℚ) : |(u:ℝ)| ≤ 1 → ∀ v,
    Nonempty (Y.enter.obj (w.L.obj ((w.readX u).obj v)) ≅
      π.obj ((tap d Y.dial.C u).obj (c.A (X.enter.obj v))))
  square (v) : IsoArrow (Y.enter.map (w.β.app v))
    (π.h.map ((tap d Y.dial.C c.t).map (c.β (X.enter.obj v))))

variable [Probe.PricingAPI] in
/-- To be obtained to any (positive) tolerance `η`, also for arbitrarily
small positive aperture bound `ε`. -/
structure Power (w : Winch X Y t) (R : Rigging) (c : Cable d X.dial Y.dial) (η ε : ℝ) :
    Prop where
  label : c.t = t
  aperture : c.a ≤ ε
  offset : c.offset ≤ ε
  reports : ∃ s : Sonar d X.dial, w.x.Reporting s
  ready : ∃ s ξ, c.Taut s R X.home ξ ∧ ξ ≤ ε ∧ w.y.Reporting s
  integralX : X.Q.IsIntegral
  integralY : Y.Q.IsIntegral
  holds : ∃ π, w.Holds c π
  drift (v : X.Act) : |Y.y (w.S.obj v) - X.y v| ≤ η * (X.P I).mass v
  seed : Seeded (X := w.x.slot) (Y := w.y.slot) w.L c.y
  passes : X.loom.Passes Y.loom w.S

open Detect.Signal (Quick Loss)

/-- Preparation extras. -/
structure Fires (w : Winch X Y t) (c : Cable d X.dial Y.dial)
    (a : Bow X.Act) (η g : ℝ) (k : ℕ) : Prop where
  quick : ∃ f, Quick (X.P I) a η g k f ∧ ∀ v, |X.y v - f v| ≤ η * (X.P I).mass v
  loss : Loss (X.P I) a.T η
  passive : (X.P I).Sends (X.P I) a.A 0
  move (v : X.Act) : ‖(X.P I).Z (a.T.obj v) - (X.P I).Z v‖ ≤ η * (X.P I).mass v
  passesA : X.loom.Passes X.loom a.A
  passesT : X.loom.Passes X.loom a.T
  routed : c.Routed (X := w.x.toBerth) (Y := w.y.toBerth) a.β

end Winch

variable {X Y Z : Davit} {t : ℚ}

-- Covers any label for previous births
def Spreads (θ : X.Act ⥤ Y.Act) : Prop :=
  ∀ (r : Schedule) (n : ℕ) Γ Γ',
    Widens r.G n (X.shelf Γ r n) (Y.shelf Γ' r n) θ

namespace Winch

open Filter

/-- Cell from a given sequence of coefficients.
Calendar mark, booking ("panel") and record conditions on such cells use
prototype sequences: we plan the budget and pay readings on these; in
the resolution we will attach cells with coefficients that fit them. -/
def cell (w : Winch X Y t) (M : ℕ → X.Coef) (j : ℕ) : Y.Act := w.L.obj (M j)

/-- Booking a prototype with coverage. -/
structure Serves (w : Winch X Y t) (μ : Mesh) (k : ℕ)
    (θ : Z.Act ⥤ X.Act) (M : ℕ → X.Coef) : Prop where
  spread : Spreads θ
  proto : Prototype μ X.Q M
  narrow : SendsNarrow X.Q (Y.P I) w.L (1/128)
  tight : ∃ l, ∀ᶠ j in μ.along, Y.loom.Tight (μ.d j) l (w.cell M j)
  cover : ∀ᶠ j in μ.along,
    ∀ v, Z.loom.Tight (μ.d j) k v →
      ∃ N, Wraps X.Q (M j) N ∧
        ∃ q : N ⟶ (w.readX t).obj (θ.obj v), Splits X.Q q

def Quiet (w : Winch X Y t) (μ : Mesh) (M : ℕ → X.Coef) : Prop :=
  MassBounded (Y.P I) Y.y ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in μ.along, |Y.y (w.cell M j)| ≤ ε * (μ.d j : ℝ)

/-- To finish the sweep we ask this on the widened incoming prototype cell. -/
def Finishes (w : Winch X Y t) (μ : Mesh) (M : ℕ → X.Coef) (u : ℕ → X.Act) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in μ.along,
    ∀ (q : M j ⟶ (w.readX t).obj (u j)) (V : Y.Act) (g : w.S.obj (u j) ⟶ V),
    Y.Act.tri (w.L.map q ≫ w.β.app (u j)) g →
    Bracket (Y.P I) Y.y (ε * (μ.d j : ℝ)) V

end Winch
