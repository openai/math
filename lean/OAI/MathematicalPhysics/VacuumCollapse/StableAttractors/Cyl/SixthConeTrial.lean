module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp

/-!
# Definitions for radial transfer
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set

/-- Frozen `C^k` comparison of certificates, as in `MetCmp`. -/
def CertCmp (k : ℕ∞) (f : ℋ (X 4 → ℝ)) (B : ℋ ℝ) (f₀ : X 4 → ℝ) : Prop :=
  ∀ {t : ℋ ℝ} {t₀ : ℝ} {x : ℋ (X 3)} {x₀ : X 3},
    Cv (t-B) t₀ → Cv x x₀ → Ev (x ∈ ball 1) →
    CvJet k f (X.cons t x) f₀ (X.cons t₀ x₀)

/-- A trial candidate, requiring only regularity and rim normalization. -/
structure Trial (k : ℕ∞) (f : X 4 → ℝ) : Prop where
  reg : COn k f (tube 1)
  rim : ∀ x ∈ tube 1, 0.49 ≤ rad x → f x = rad x

lemma Cert.trial {k : ℕ∞} {s : Side} {g : GField} {h : Horizon}
    {f : X 4 → ℝ} {c : ℝ} (hc : Cert k s g univ h f c) : Trial k f :=
  ⟨fun x => hc.reg x trivial, fun x => hc.rim x trivial⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
