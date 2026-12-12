module

public import OAI.NumberTheory.Transcendence.Tensor.Layout

/-!
# Activating one factor (ABC, Section 12)

The wire product and decoder operation on the tested factor in
the activation argument, as an abstract linear transformation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

variable {X H B V K : Type} [Fintype H] [Fintype V] [CommSemiring K]

/-- Two-site test on one factor.

The input has layout on `X` and an extra row `H` at site T. The
output adds packet indices `B` at A and T. Tensor with a wire
`V` between A and T and apply local kernels. The kernel `f` is
to be local in the A-index; `g` in the T-index (it consumes
the probe row and returns a row). All other indices untouched.

In application `g` incorporates the decoder, postcomposed with
the distinguished probe to keep the row-index format unchanged.
-/
def act (f : X × H → B → V → K) (g : X × H → B → V → H → K)
    (Z : X × H → K) : (X × H) × B × B → K :=
  fun y => ∑ w, ∑ h, g y.1 y.2.2 w h * (f y.1 y.2.1 w * Z (y.1.1, h))

end OAI.NumberTheory.ABC.Cost
