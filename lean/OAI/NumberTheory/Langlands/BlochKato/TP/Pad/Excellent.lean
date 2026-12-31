module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart
public import OAI.NumberTheory.Langlands.BlochKato.TP.Measured
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Mass

/-!
# Laws for the global infinite-axes budget

In a wire at cost d we implicitly spend

  r * (tacit reference cost) + d

at frequency r. More generally for ribbons (affine profiles) we spend

  r * (tacit reference cost + s) + d.

Thus the effective width on axis i is

  r * (wide i s) + gw i d.

This convention enables one global budget and avoids coherence issues.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

namespace Chart

variable (A : Chart P) (w : Widths)

/-- Effective width on a ribbon. -/
def breadth (s d : Cost P) (i : Axis) (r : ℝ) : ℝ :=
  r * A.wide w i s + A.gw i d

/-- Ribbon density on positive bands. -/
def density (s d : Cost P) (r : ℝ) : ℝ :=
  A.vol w (s + r⁻¹ • d) * r⁻¹

end Chart

/-- Laws for a global budget.

As with `Radial`, usually used alongside
`[B.toSpectrum.Resonates E] [B.FiniteLength E] [IsReduced R]`.
-/
structure Excellent (A : Chart P) (w : Widths) {R : Type} [CommRing R]
    (B : Budget R (Cost P)) (E : Point) [Module E.R R] : Prop where
  radial : B.Radial E
  luminous : B.Luminous
  mass {I : Band} (h : I.Pos) (s d : Cost P) :
    E.dime (B.ribbon I s d) = I.integral (A.density w s d)
  negative {I : Band} {s d : Cost P} {i : Axis}
    (h : ∀ r ∈ I.range, A.breadth w s d i r < 0) :
    B.ribbon I s d = ⊥

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
