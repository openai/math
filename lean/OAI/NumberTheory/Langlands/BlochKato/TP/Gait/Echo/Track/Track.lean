module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Dial
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Tableau

/-!
# Geometric data expected by the echo criterion
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {I : ℕ → Type}

variable (K I) in
structure Track extends Dial K I where
  a : HD I K
  b : HD I K
  g : HD I K
  w : HD I K
  v : HD I K
  ar : ∀ n, I n → Paint K
  br : ∀ n, I n → Paint K
  gr : ∀ n, I n → Paint K
  wr : ∀ n, I n → Paint K
  vr : ∀ n, I n → Paint K

namespace Track

variable {J : Type} (T : Track K I) (r : Radar K J) (A : Aura K)

/-- `a` and `b`: pivot pulse twists at x and y.
`g`, `w`: two correction twists, assessed in the top twist `v`.
Each of these is paired with specific row boxes. -/
structure OK : Prop extends T.toDial.OK where
  aTab : A.Tableau T.a T.ar
  bTab : A.Tableau T.b T.br
  gTab : A.Tableau T.g T.gr
  wTab : A.Tableau T.w T.wr
  vTab : A.Tableau T.v T.vr
  gHot : (A.hbed I).Hot Set.univ (T.g - T.cut)
  wHot : (A.hbed I).Hot Set.univ (T.w - T.cut)
  aPay : T.a ≤ T.v
  bPay : T.b + T.fee r.S ≤ T.v
  gPay : T.g ≤ T.v
  wPay : T.w ≤ T.v
  room : ∃ s, Draw s (T.span r) ∧
    s + 1 ≤ (A.hbed I).w T.v T.x ∧
    s + 1 ≤ (A.hbed I).w T.v T.y
end Track

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
