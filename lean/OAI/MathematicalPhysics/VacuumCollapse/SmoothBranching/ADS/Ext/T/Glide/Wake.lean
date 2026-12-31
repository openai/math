module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Position
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Final spine parameters

ADS `tglide`. Some common notation used both at startup and in the
iteration.

* Toricity and other symmetries on a region.
* Parameters for a final annulus (as opposed to a preliminary
  choice with "naked" quiet metric).
* A raw pitch function.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage

abbrev MetricK [Zoom] := KV 4 → KMat 4 4
abbrev MetricR := V 4 → Mat 4 4

/-- Basic symmetries of an annular metric. -/
structure Symmetries [Zoom] (g : MetricK) (D : Set (KV 4)) : Prop where
  symm {X} : X ∈ D → (g X).IsSymm
  toric {X} : X ∈ D → AxK.ToricAt g X
  rev {X} : X ∈ D → AxK.ReversibleAt g X

variable [Request] [Design] [Block]

def lambda [Zoom] (m : Magnitude) : K := -3 * (m.pow (s 800)) ^ 2

/-- Width exponent we can spend on the metric input to
the final annulus. -/
def inputWidth : Lane → ℝ
  | .main => 10^9 * (s 581 : ℝ)
  | .disk _ => 10^9 * (s 476 : ℝ)

/-- Width exponent we can use on final annulus data. -/
def annWidth : Lane → ℝ
  | .main => 1e50 * (s 581 : ℝ)
  | .disk _ => 1e50 * (s 476 : ℝ)

/-- Half-width in pitch of the quiet zone. -/
def quiet [Zoom] (m : Magnitude) : Lane → K
  | .main => m.pow (s 580)
  | .disk _ => m.pow (s 475)

/-- Half-width in angle for launching (used for main). -/
def door [Zoom] (m : Magnitude) : Lane → K
  | .main => m.pow (s 578)
  | .disk _ => 0.0001

def unitOff [Zoom] (m : Magnitude) : K := m.pow (0.95 * hVal)

def Spine.Vacuum [Zoom] (b : Spine K) (lam : K) : Prop :=
  ∀ X, b.Quiet (b.pitch X) → EE.Spot.ricci b.gCart X = lam • b.gCart X

structure PlainPitch (p : V 4 → ℝ) : Prop where
  continuous : Continuous p
  time (t X) : p (Ax.shiftT t X) = p X
  rot (z X) : p (Ax.rot z X) = p X
  rev (X) : p (Ax.rev X) = p X

structure Spine.PitchRaw [Zoom] (b : Spine K) (w : ℝ) (p : Hy (V 4 → ℝ)) : Prop where
  plain : Ev (PlainPitch p)
  model : ModelsOn b.pitch p Set.univ
  rate : RateZ p b.tube (-w) w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
