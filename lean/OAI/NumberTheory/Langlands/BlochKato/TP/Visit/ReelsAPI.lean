module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Spins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Copies
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plot

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {D : Cadre K} {dye : D.Pigment}

def solo {u} (O : Octave D u) (T : TanShift D.E) (x : ℕ) (f : Pin → ℕ →₀ Pole K) :
    Reel T.target where
  T v :=
    { X := O.Plot T (f v)
      B := fun r => (O.cloud T (f v)).ball r.toNNReal }
  i u v := O.rise T (f u) (f v)
  cut v u p := O.cut T (f v) (f u) (f v - Finsupp.single x (Pole.pin K p))

abbrev spin (B : Braid D dye) (T : TanShift D.E)
    (J : Type) (x : ℕ) (f : Pin → ℕ →₀ Pole K) : Reel T.target :=
  (solo B.strings T x f).copies J

def Spinner (B : Braid D dye) (T : TanShift D.E) (J : Type) : Prop :=
  ∃ k : ℕ, 0 < k ∧
    ∀ (x : ℕ) (f : Pin → ℕ →₀ Pole K), Spins D.b x f →
      Spins.On (spin B T J x f) k (k * boxVol D.b (f 0))

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit
