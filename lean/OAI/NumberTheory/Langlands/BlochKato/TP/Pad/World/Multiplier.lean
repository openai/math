module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Algebra
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll

/-!
# Scalar laws from scrolls
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad.World

open ED ED.Torsion

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [Division] [TorsionData] [AddCommGroup V]
variable {A : Chart P} {w : Widths} {h : V → ℝ}
variable (W : World A w h)

theorem has_multiplier : W.B.Scalar where
  scalar_static x := (W.scroll.scalar x).1
  scalar_mem x := (W.scroll.scalar x).2.2

theorem commute_multiplier : SMulCommClass K0 W.E.R W.R :=
  W.B.toSpectrum.commutes_of_scalar W.E fun m x => (W.scroll.scalar x).2.1 m

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad.World
