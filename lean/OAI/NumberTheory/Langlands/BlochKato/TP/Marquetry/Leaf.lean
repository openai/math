module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Stamp
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Route
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Rim
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge

/-! Patch data and rectangle locations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

open FIN CMP Studio
open scoped NNReal

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

abbrev Panel := ℕ →₀ Pole K

/-- Rectangle increment lifting one place-hole. -/
def boost (x : ℕ) (v : Place ℚ) (s : ℝ) : Panel K :=
  Finsupp.single x (Pole.pin K (s • Pin.base v))

/-- Rectangle at a depth (minus sign!). -/
def port (x : ℕ) (d : Holes) : Panel K :=
  Finsupp.single x (-(Pole.pin K (Pin.atField (algebraMap ℚ _) d)))

abbrev Lath (I : Type) {R : Type} [Ring R] (M : Ob R) :=
  Panel K → Submodule R (I → M)

/-- Patch choice, plus color tables.

`M` is the ambient scalar pulse module. Each patch is a submodule at
every rectangle. Color tables give integer matrices at Galois elements;
only residues matter since pulses are torsion at each level. -/
structure Veneer (I : Type) {R : Type} [Ring R] (M : Ob R) where
  patch : ℕ → Layer → Lath K I M
  field : GField
  table : field.G → Matrix I I ℤ

/-- Family of congruence kernels for scalar pulses. -/
abbrev Joint {R : Type} [Ring R] (M : Ob R) :=
  ℕ → ℕ → Seam K → Submodule R M


end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
