module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK

/-!
# Compact analyticity in the pump

Reflecting proof, ADS chapters through exterior launch.
This is the same requirement as `Launch.CompactHol`, with width
and pivot matrix supplied as arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pose

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave
open scoped Matrix

variable [Request] [Design] [Block]

def edge (w : ℝ) (u : K) : K :=
  mon (s 800) * (3 + u * mon w) / 2

def bowl (w : ℝ) : Set (KV 4) :=
  Lab.shell (edge w 7) (3 * mon (s 800))

def roll (Q : KMat 3 3) (φ : K) (v : KV 3) : KV 3 :=
  Q *ᵥ ksp (AxK.rot φ (ktx 0 (Qᵀ *ᵥ v)))

def pose (Q : KMat 3 3) (x : KV 4) (a : K × K × KV 3) : KV 4 :=
  ktx (x 0 + a.1) (roll Q a.2.1 (ksp x) + mon (s 800) • a.2.2)

def poseSet (w : ℝ) : Set (K × K × KV 3) :=
  {a | High ((s 800 : ℝ) - s 470) a.1 ∧ High 2 a.2.1 ∧ High w a.2.2}

def Around {A : Type} [Arcs A] (w : ℝ) (Q : KMat 3 3) (f : KV 4 → A) : Prop :=
  ∀ x ∈ bowl w, Hol (fun a => f (pose Q x a)) (poseSet w)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pose
