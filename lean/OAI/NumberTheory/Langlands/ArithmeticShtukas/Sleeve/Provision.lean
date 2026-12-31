module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Approx

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Winch

/-!
# Sleeve certificate

Sufficient operational conditions to improve a discrepancy bound at one
effective station. This keeps the client free of debit/port bookkeeping.
The only condition connecting successive transfers specifically is the
record condition at the final pair; it uses marking to pass just a
property of the cells from one step to the next.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications.Sweep _root_.CategoryTheory UpperHalfPlane

variable [Probe.PricingAPI]

/-- Armed for attachments at labels indexed by 0 through `G.d + 4`,
in reverse order. `D n` = davit at gap index n, `M` = final bound. -/
def Armed (D : ℕ → Davit) (G : Grid) (μ : Mesh) (R : Rigging) : Prop :=
  (∃ M : ℝ, 1 ≤ M ∧ ∀ v, |(D 0).y v| ≤ M * ((D 0).P I).mass v) ∧
  ∃ mark : ∀ l, (ℕ → (D l).Act) → Prop,
    ∀ (n : ℕ), n ≤ G.d + 4 →
    ∀ η ε : ℝ, 0 < η → 0 < ε → ∀ k : ℕ, 0 < k →
      ∃ (Z : Davit) (w : Winch Z (D n) (G.label n))
        (c : Cable G.d Z.dial (D n).dial)
        (θ : (D (n + 1)).Act ⥤ Z.Act) (P : ℕ → Z.Coef),
        w.Power R c η ε ∧ w.Serves μ k θ P ∧
        (2 ≤ n → w.Quiet μ P) ∧
        (n = 1 → mark n (w.cell P)) ∧
        (n = 0 → ∀ u, mark (n + 1) u → w.Finishes μ P (θ.obj ∘ u))

/-- Prepared to launch from `X` to `Y`. -/
def Maneuver (X Y : Davit) (G : Grid) (R : Rigging) (g : ℝ) : Prop :=
  ∀ η ε : ℝ, 0 < η → 0 < ε → ∀ k : ℕ, 0 < k →
    ∃ (w : Winch X Y (G.label (G.d + 5)))
      (c : Cable G.d X.dial Y.dial) (a : Bow X.Act),
      w.Power R c η ε ∧ w.Fires c a η g k

/-- Operational readiness at `X`. -/
def Provision (X : Davit) : Prop :=
  ∃ (μ : Mesh) (G : Grid) (R : Rigging) (D : ℕ → Davit) (g : ℝ),
    X.loom.Layers μ X.y ∧ R.OK ∧ Armed D G μ R ∧ 16 ≤ g ∧
      Maneuver X (D (G.d + 5)) G R g

class ProvidedAPI : Prop where
  ready {X : Davit} : Provision X →
    ∃ (p : Plan), ∃ Γ r n, X.loom.Layers p.mesh X.y ∧ ApproxCalendar p (X.shelf Γ r n)
