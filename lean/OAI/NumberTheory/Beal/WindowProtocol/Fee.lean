module

public import OAI.NumberTheory.Beal.Sensor.Multiplexing
import OAI.NumberTheory.Beal.Cone.Geometry

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor OAI.NumberTheory.Transcendence.Arith

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)

def fee [Finite X] [Fintype D] : ℝ :=
  ∑ i, P.weight i * (psi (ratio (P.base i)) + (P.win i).rms)

/-- Shift paid for by the size term. -/
def discount (κ : ℝ) (i : D) := -κ * (P.win i).tau

def Covered (V : Finset (FinPlace K)) : Prop :=
  ∀ i v, v ∉ V → v.abv (P.win i).d = 1

omit [NumberField K] in
lemma weight_pos (i : D) : 0 < P.weight i :=
  div_pos (P.win i).cut.I.mass_pos (P.base i).pos

end OAI.NumberTheory.Beal.WindowPrice.Mux
