module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Letter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Comb
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HD

/-!
# Pixel: families of packets

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel



open Light Studio Filter Scale

variable {I : ℕ → Type}

abbrev Hue (I : ℕ → Type) (K : Type) := ∀ n, I n → TimeGroup K → ℝ

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (I K) in
structure Brush where
  c : ∀ n, I n → Comb K

namespace Brush
variable (b : Brush I K)

abbrev teeth (n) := Σ i, (b.c n i).I

/-- Approximate reading, used also for cuffed versions on walls. -/
def Reads (f : Hue I K) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, Continuous (f n i) ∧ (b.c n i).Sampled (f n i) (blur n / 2)

def sample (f : Hue I K) (n : ℕ) (t : b.teeth n) :=
  f n t.1 ((b.c n t.1).tag t.2)

end Brush
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Brush.Etches (b : Brush I K) (R : Rates K) (E : HS I K)
    (side : Bool) (fee : HP I K) : Prop where
  nn : 0 ≤ E
  short : E.Short
  pin : fee.IsPin
  qp : RowQP (fun n i => (b.c n i).r)
  draw : Draw fee (fun n i => Pole.pin K (b.c n i).fee)
  ok : ∀ᶠ n in uf.f, ∀ i, (b.c n i).OK R ∧
    (∀ z, (b.c n i).P z = (reps E n i : Seam K) z) ∧
    (b.c n i).loss ≤ blur n ∧ (b.c n i).side = side

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

