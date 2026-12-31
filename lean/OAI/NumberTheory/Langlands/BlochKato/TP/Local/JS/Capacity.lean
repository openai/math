module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Scene

/-!
# Capacity for locked masks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} (s : Scene p F)

def tag (p : ℕ) [Fact p.Prime] (L : GField) (r t : L.G) : DuoLight p :=
  pane (badge p L r) (badge p L t)

def band (I J : Gap p) : DuoLight p :=
  pane I.zone J.zone

/-- Capacity bound at one point. -/
def Estimate {V : Type} [AddCommGroup V] [Module E.R V]
    (ρ : DuoLight p →+* Module.End E.R V)
    (C t : ℝ) (L : GField) (r s : L.G) (g : Gp p) : Prop :=
  ∀ {f : ℕ}, 4 ≤ p^f → GField.cyclo (p^f - 1) ≤ L →
  ∀ {m}, m*m = m → tag p L r s * m = m →
  ∀ {i}, Locked ρ m g i f →
  ∀ {c}, Lift (base p) L c →
  ∀ {j n : ℕ}, C * (t+1) ≤ (p:ℝ)^j → p^n ≤ p^f →
    (p:ℝ)^n * E.rk (ρ (diff g i c ^ p^(j+n) * m))
      ≤ C * (p:ℝ)^i.natAbs * E.rk (ρ m)

def Scene.Capacity (C : ℝ) : Prop :=
  ∀ {e} (he : s.zone e) {L : GField} (r t : L.G) (g : Gp p),
    e.MonoHue L (label p L r t g) →
    ∀ {d}, s.wrap d → ∀ {S} (ht : 0 ≤ S),
      Estimate (s.run he d ht) C S L r t g

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
