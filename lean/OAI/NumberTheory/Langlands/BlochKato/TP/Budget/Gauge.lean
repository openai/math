module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Trunc
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Short
public import OAI.NumberTheory.Langlands.BlochKato.TP.Color.Bounded
public import OAI.NumberTheory.Langlands.BlochKato.TP.GaugeCore
public import OAI.NumberTheory.Langlands.BlochKato.TP.RadPulse

/-!
# Pulse radii on a budget
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Budget

open ED Cap

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {M : ℕ}

abbrev ear (B : Budget R U) (a : U) : Subring B.Trunc :=
  (Shape.flat B ℝ).sensor a 0

/-- Radius bound on the scalar pulse by label range. -/
def Bounded (B : Budget R U) (a : U) (r : ℝ) (x : Pulse B (ZMod M)) : Prop :=
  Color.Bounded (B.ear a) r x

variable [Algebra K0 R]

def low (B : Budget R U) (a : U) (b : ℝ) : AddSubgroup B.Trunc :=
  (B.ear a).toAddSubgroup ⊓ B.onTrunc.short b

variable [Quartic] [Package]

/-- Radius bound on the elliptic pulse via a low cap in the cone. -/
def Gauge (B : Budget R U) (a : U) (r : ℝ) (x : Pulse B (J M)) : Prop :=
  Color.Gauge (B.ear a) (B.low a) r x

end OAI.NumberTheory.Langlands.BlochKato.TP.Budget
