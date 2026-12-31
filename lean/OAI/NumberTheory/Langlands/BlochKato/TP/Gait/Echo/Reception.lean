module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Track.Track
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Blip

/-!
# The finite condition at Zoom
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Filter Scale

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {I : ℕ → Type}

abbrev Slip (A : Aura K) (v : ∀ n, I n → Paint K) := A.T.Obj (A.etch v)

abbrev showing {A : Aura K} {v : ∀ n, I n → Paint K}
    (a : Slip A v) (ω : A.T.Ω) (k : I (A.T.idx ω)) : A.face (A.T.idx ω) :=
  (A.T.rep a ω k).val

variable {J : Type} [Fintype J] (r : Radar K J) (T : Track K I) (i : J) {A : Aura K}

def Reception (a : Slip A T.ar) (b : J → Slip A T.br) (ε : Slip A T.vr) : Prop :=
  ∀ᶠ ω in A.T.env, let n := A.T.idx ω
    ∀ k, Blip r A.D (dark n) T.x T.y (T.p n) (T.e n k)
      (T.gr n k).1 (T.wr n k).1 (T.vr n k).1 i
      (showing a ω k) (fun j => showing (b j) ω k) (showing ε ω k)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
