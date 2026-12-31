module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairMetric
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Dressing the chamber pair

Compatibility on both chambers: a physical-cylinder metric agrees with the
two reduced metrics. Also an extension operation used to keep this agreement
when the reduced metrics move. These are only coordinate operations; e.g.
this file poses no equation.

Used for station construction and for transferring linear rank and density;
compare Ha5, Af1.2.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching

open Matrix SmoothBranching.Cyl Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "X₄" => V 4
local notation "G" => Ten ℝ
local notation "RunG" => Ground G
local notation "N" => Mat 10 10

/-- Physical extension of chamber pair up to spatial radial level `r`. -/
structure Mantle (r : ℝ) (g : Fabric) (u v : RunG) : Prop where
  i (z) : sp z ∈ ki → gi g z = Reduced.decode (u.uncurry z)
  e (z) : sp z ∈ ke r → geP g z = Reduced.decode (v.uncurry z)

/-- Linearized extension. -/
structure DMantle (r : ℝ) (u v : RunG) (dg : Fabric) (du dv : RunG) : Prop where
  i (z) : sp z ∈ ki → gi dg z = fderiv ℝ Reduced.decode (u.uncurry z) (du.uncurry z)
  e (z) : sp z ∈ ke r → geP dg z = fderiv ℝ Reduced.decode (v.uncurry z) (dv.uncurry z)

namespace Mantle

/-- Vanishes at zero. Around the transition runs from one to zero. -/
def mask (a b : ℝ) : X₄ → ℝ :=
  X.indicator fun x => Real.smoothTransition ((cut b - lat x) / (cut b - cut a))

def west := mask 0.127 0.129
def east := X.indicator (fun _ => (1 : ℝ)) - west

/-- Glue two arbitrary chamber tensor fields via frames.
`f` gives the change-of-components matrix for physical to chamber. -/
def glue (f : Ch → X₄ → N) : (Fabric × Fabric) →ₗ[ℝ] Fabric where
  toFun h x := west x • ((f .i (toI x))⁻¹ *ᵥ h.1 (toI x)) +
               east x • ((f .f (toF x))⁻¹ *ᵥ h.2 (toF x))
  map_add' h h' := by
    funext x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mulVec_add, smul_add]
    exact add_add_add_comm ..
  map_smul' r h := by
    funext x
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, mulVec_smul]
    rw [smul_comm _ r, smul_comm (east x) r, smul_add]

def metricFrame (c : Ch) (z : X₄) : N := pullMat (frame c z)

def rescaled (u : RunG) : Fabric := fun z => ten (Reduced.decode (u.uncurry z))

def dRescaled (u : RunG) : RunG →ₗ[ℝ] Fabric where
  toFun du z := ten (fderiv ℝ Reduced.decode (u.uncurry z) (du.uncurry z))
  map_add' x y := by funext; simp [Ground.uncurry]
  map_smul' r x := by funext; simp [Ground.uncurry]

/-- Glued metric, not necessarily good away from the equation region. -/
def strip (u v : RunG) : Fabric :=
  glue metricFrame (rescaled u, rescaled v)

end Mantle

open Mantle

/-- Extension rule: add the increment to an ambient physical backdrop.
-/
def plant (g : Fabric) (u v u' v' : RunG) : Fabric :=
  g + (strip u' v' - strip u v)

def dPlant (u v : RunG) : (RunG × RunG) →ₗ[ℝ] Fabric :=
  glue metricFrame ∘ₗ LinearMap.prodMap (dRescaled u) (dRescaled v)

attribute [irreducible] plant dPlant

variable (g : Fabric) (u v u' v' u'' v'' : RunG)

@[simp] theorem plant_self : plant g u v u v = g := by simp [plant]

@[simp] theorem plant_plant : plant (plant g u v u' v') u' v' u'' v'' = plant g u v u'' v'' := by
  simp only [plant]
  abel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
