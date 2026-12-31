module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketLow

/-!
# The “tip”: a packet window

Hypotheses for the Taylor estimates exported in `Tip`.
At an event `o`, one longitudinal (vertical) direction singled out.
The covector is large along the negative longitudinal pole.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Packet Source PS
open scoped Matrix.Norms.Elementwise

variable [Epoch]

@[expose] section

/-- Slack exponent. -/
def tipSlack : ℝ := 0.001 * α^2 * p

/-- Power-radius base neighborhood (for inputs, larger than packet widths). -/
def tipNear (o x : ℋ (X 4)) : Prop :=
  K.Bd (-0.4*α*p) (x - o)

/-- Size `m`, per-derivative cost `d` on the neighborhood. -/
def tipField {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℝ) (o : ℋ (X 4)) (m : ℝ) (f : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), tipNear o x → K.Sym d m f x

/-- At the central time, in the anisotropic box (frequency exponent `ℓ`). -/
structure Tip (v : Cyl.Rates) (o : ℋ (X 4)) (ℓ : ℝ) (w : ℋ Z4) : Prop where
  lower : 0.96*p ≤ ℓ
  upper : ℓ ≤ 1.04*p
  time : Ev (w.1 0 = o 0)
  neg : Ev (w.2 0 < 0)
  freq : K.Mag ℓ (w.2 0)
  pos : K.Bd (-ℓ + tipSlack) (X.tail (w.1 - o) 0)
  angle (i : Fin 2) : K.Bd (-v.α i * ℓ + tipSlack) (X.tail (w.1 - o) i.succ)
  dir (i : Fin 2) : K.Bd (v.α i * ℓ + tipSlack) (w.2 i.succ)

/-- Optical geometry suitable for tip estimates: valid at the normalized
pole and controlled nearby. -/
structure TipGlass (d : ℝ) (o : ℋ (X 4)) (G : ℋ Glass) : Prop where
  lower : 0 ≤ d
  upper : d ≤ tipSlack
  valid : Glass.Valid G (o, -X.cons 1 0)
  time : ∀ x : ℋ (X 4), tipNear o x → Ev (G.j x 0 = dtCov)
  field : tipField d o 0 G.film

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
