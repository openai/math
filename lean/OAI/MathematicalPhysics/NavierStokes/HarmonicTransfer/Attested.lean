module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrequencyGraph
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IncomingGratingOperators

/-!
# Spectral restrictions on the grating

For later conversion to physical incoming populations (Paper II
A7–A10; cf. spectrum matching in A.9).

Even in the wide solve, each grating label must have a narrow axial
pitch window. This is how the launch will only perturb populations
in narrow speed bands (per label).

At narrow width the K speeds are restricted to actual pedestal bands.
At wide width this can fail: the broader blanket pedestal is present,
but with very tiny amplitude. Thus positivity for an actual broad program
will also ask that it be a small perturbation of a narrow one.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale] [Capacity]

/-- Additional demands on the K modes: pitch localization,
stronger spatial localization (helps transport), and restriction to
the chosen trios at narrow width. -/
structure Programmed (w : Width) (b : Skt) : Prop where
  bend : ∀ i, Label.isK i → b i ≠ 0 →
    ∃ j : Label, Label.tl j = Label.tl i ∧ j.2 = i.2 ∧
      TrigonometricField.Rate Frame.ez (fun _ => ‖rho‖) (TrigonometricField.zenv .narrow j (b i))
  small : ∀ i, Label.isK i → ∀ x ∈ slab.dom, b i x ≠ 0 → ‖Frame.z x‖ ≤ ‖Bf‖ / ‖K‖
  ped : w = .narrow → ∀ i, Label.isK i → b i ≠ 0 →
    ∃ j, i = trios.aux j ∨ i = -(trios.aux j)

/-- A programmed grating with reality condition. -/
structure Attested (w : Width) (b : Skt) : Prop extends Grating w b, Programmed w b where
  real : star b = b

/-- Tiny perturbation of an attested narrow program. -/
def TouchesNarrow (b : Skt) : Prop :=
  ∃ c, Attested .narrow c ∧ ‖b - c‖ ≤ Real.exp (-2e31)

theorem Attested.touchesNarrow {b : Skt} (h : Attested .narrow b) : TouchesNarrow b :=
  ⟨b, h, by simp [Real.exp_nonneg]⟩

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
