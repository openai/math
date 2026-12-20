module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Scene
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Neutral

/-!
# Seed and lifting tasks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation

variable [EvalTheory]

open scoped Quaternion

namespace Scene

variable (s : Scene)

/-- A prefix on the seed module, corresponding to a profile. -/
structure Seed (f : Profile s.G) (X : HMat ℕ → s.D.G.Cut) : Prop where
  flat : s.P.FlatCut X
  diag {a w : Fin s.d → ℚ} : (∀ i, s.ta < a i) → (∀ i, s.tw < w i) →
    X (s.m.diag a w) = (s.s.phase (yWidth a)).slotKer s.B s.B.mass f *
      (s.D.η.ob (zObj s.M s.p w)).full

/-- Seed calibration. -/
structure Sown {ε} (u : Tiling s ε)
    (X : ℕ → HMat ℕ → s.D.G.Cut) : Prop where
  seed (k) : s.Seed (u.f k) (X k)
  cal {e L} (safe : Safe s.B s.ta s.tw e L) (τ k) :
    Calibration.Calibrated s.P s.Q'.g s.m s.ta s.tw
      (s.cut τ e L) (X k) (X (k+1)) ε (quat (u.q k))

end Scene

class SeedTheory : Prop where
  sow (s : Scene) {ε} (u : Tiling s ε) : ∃ X, s.Sown u X

class SproutTheory : Prop where
  sprout (s : Scene) {ε} (u : Tiling s ε)
      {X : ℕ → HMat ℕ → s.D.G.Cut} :
    (∀ k, s.Seed (u.f k) (X k)) →
      ∃ p p', (∀ k, s.fromP (p k) (X k)) ∧
        Good s.m s.A s.H s.F s.ta s.tw s.B.nuLo ε ⟨u.n,p,p',u.q⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading
