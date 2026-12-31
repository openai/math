module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark

/-!
# Reading low geometry variations near the ray

Samples from a fixed cone to the past and toward the lower side in
the aligned coordinates (EClip, EPacket.Frame). The reading
`packetRead` smooths at scale `K^(-z)`; at time t, within the
narrow `readZone`, it only needs data on `readSamples t`.
This is important in matching — fields actually agree on the
samples; also one doesn't need data beyond the wedge or later
than t. See `ListenAPI` for the properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

def packetCone : BlurWindow 4 :=
  ⟨X.cons (-1 / 2) (X.cons (-1 / 2) 0), 1 / 8⟩

variable [Epoch] [Cur]

/-- Region where the reading is used, in Eulerian coordinates. -/
def readZone : Set (X 4) :=
  {x | ‖X.tail (chartInv x) - Cyl.focus‖ ≤ K.val ^ (-1.1 * z)}

/-- Allowed samples for readings at time t, in Eulerian coordinates. -/
def readSamples (t : ℝ) : Set (X 4) :=
  {x | let y := X.tail (chartInv x) - Cyl.focus
       let d := K.val ^ (-z)
       t - x 0 ∈ Set.Icc (0.1 * d) d ∧
       y 0 ≤ -(0.1 * d) ∧
       ‖y‖ ≤ d}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spacetime smoothing used for engine inputs. -/
def packetRead (f : X 4 → E) : X 4 → E :=
  (K.blur packetCone (K.val ^ (-z)) (f ∘ chart)) ∘ chartInv

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
