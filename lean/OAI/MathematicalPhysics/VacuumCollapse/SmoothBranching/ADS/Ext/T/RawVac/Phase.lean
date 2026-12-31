module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.SoftSize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ward.PatchWard
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Beam phases

See ADS `ttorus`, “From transverse states to a vacuum metric”.

All torus equations live locally in the common isothermal Atlas. We always
use ring units (`rZ`) for Z, and **cycles** for the phases ψ *after*
fiber translation but *before* adding the angular winding.

Atlas coordinates in compact units, including for all tensor components.
Time and azimuth here are physical (before choosing a computational
screw). In particular the wave numbers `freq` and `Round.axial` are
radians per BL time and radians per radian, respectively.

In frame direction i we use a detuning δ: the fast phase for wave i is
`nAct * ((1+h²δ) v - h²δ u)` (radians), where u is direction i and v is
direction i.rev. Thus the axial number is independent of detuning.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Request] [Design] [Block]

open scoped KArith

variable [Ridge] [Radii.Spec]

/-- Time frequency, radians. -/
def freq (j : Center) (δ : KV 2) (i : Hand) : K :=
  Round.axial j i *
    (-(1 + hZ ^ 2 * δ i) * Atlas.omega i + hZ ^ 2 * δ i * Atlas.omega i.rev)

/-- Phase shift matrix, cycles. -/
def slope (j : Center) (δ : KV 2) : KMat 2 2 :=
  Matrix.of fun i k => (Round.nAct j i / (2 * K.pi)) *
    if k = i then -(hZ ^ 2 * δ i) else 1 + hZ ^ 2 * δ i

def phase (j : Center) (δ : KV 2) (v : KV 2) : KV 2 :=
  slope j δ *ᵥ v

/-- Evaluate a Page around center j, in the Atlas. Extra shift φ in cycles. -/
def fill {A : Type} (j : Center) (δ : KV 2) (g : Ward.Sheet A) (φ : KV 2)
    (p : KV 4) : A :=
  g (pinpoint j (bot2 p)) (φ + phase j δ (top2 p))

def space (j : Center) (δ : KV 2) (D : Set (KV 2)) : Ward.Space where
  center := loc j
  wind := Round.wind
  slope := slope j δ
  region := D

lemma view_space {A : Type} (j : Center) (δ : KV 2) (D : Set (KV 2)) (g : Ward.Sheet A) :
    (space j δ D).view g = fill j δ g := rfl

lemma phase_apply (j : Center) (δ : KV 2) (v : KV 2) (i : Hand) :
    phase j δ v i =
      (Round.nAct j i / (2 * K.pi)) *
        ((1 + hZ ^ 2 * δ i) * v i.rev - hZ ^ 2 * δ i * v i) := by
  fin_cases i <;> simp [phase, slope, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> karith

lemma phase_eq (j : Center) (δ : KV 2) (v : KV 2) (i : Hand) :
    phase j δ v i =
      (freq j δ i * (Atlas.frame *ᵥ v) 0 + Round.axial j i * (Atlas.frame *ᵥ v) 1) /
      (2 * K.pi) := by
  rw [phase_apply, Round.nAct, Atlas.phaseFactor, div_inv_eq_mul]
  fin_cases i <;>
    simp [freq, Atlas.frame, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> karith

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
