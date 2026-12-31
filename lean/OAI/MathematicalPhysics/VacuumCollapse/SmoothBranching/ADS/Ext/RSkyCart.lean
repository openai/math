module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoBooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Mask

/-!
# Polar and Cartesian phase points

In the high-inclination band we can work in polar coordinates `(φ,r,y)`
(longitude, radius, latitude) with conjugate momenta. `Plate.toCart` is
the corresponding phase map into Cartesian coordinates. Like the
energy graphs of `Plate`, it includes time but not the time momentum.
Also provide the change of tuple layout `Plate.toTS`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

section Layout
variable {R : Type}

def G.TS.pt (z : G.TS R) : Plate.Pt R :=
  (Fin.cons z.1 z.2.1, z.2.2)

def Plate.toTS (z : Plate.Pt R) : G.TS R :=
  (z.1 0, fun i => z.1 i.succ, z.2)

@[simp] lemma G.TS.toTS_pt (z : G.TS R) : Plate.toTS z.pt = z := by
  simp [Plate.toTS, pt]

@[simp] lemma Plate.pt_toTS (z : Plate.Pt R) : (Plate.toTS z).pt = z := by
  unfold toTS G.TS.pt
  refine Prod.ext ?_ rfl
  funext i
  cases i using Fin.cases <;> simp

end Layout

namespace Plate

def toCartR (z : Pt ℝ) : Pt ℝ :=
  (Ax.polar z.1, sp ((Ax.polarJac z.1)⁻¹ᵀ *ᵥ tx 0 z.2))

def toPolarR (a : ℝ) (z : Pt ℝ) : Pt ℝ :=
  let x := Ax.polarInv a z.1
  (x, sp ((Ax.polarJac x)ᵀ *ᵥ tx 0 z.2))

variable [Zoom]

def toCart (z : Pt K) : Pt K :=
  (AxK.polar z.1, ksp ((AxK.polarJac z.1)⁻¹ᵀ *ᵥ ktx 0 z.2))

def toPolar (a : K) (z : Pt K) : Pt K :=
  let x := AxK.polarInv a z.1
  (x, ksp ((AxK.polarJac x)ᵀ *ᵥ ktx 0 z.2))

end Plate

section
variable [Zoom]

def G.TS.cart (z : G.TS K) : Plate.Pt K := Plate.toCart z.pt

def G.TS.cartR (z : G.TS ℝ) : Plate.Pt ℝ := Plate.toCartR z.pt

namespace RSky
open G Plate AxK

def phaseBelt : Set (Pt K) := {z | z.1 2 ∈ Set.Icc 1 5 ∧ |z.1 3| ≤ 1.55}

def phaseSide : Set (K × Pt K) :=
  {z | srad z.2.1 ≤ 6 ∧ 0.001 ≤ AxK.rot (-z.1) z.2.1 1}

structure PhasePolarLaws : Prop where
  models : ModelsOn toCart toCartR phaseBelt
  lifts : LiftsOn toCart phaseBelt
  hol (z) : z ∈ phaseBelt → Hol toCart (disc 0 z)
  inv_models : ModelsOn (Function.uncurry toPolar) (Function.uncurry toPolarR) phaseSide
  inv_lifts : LiftsOn (Function.uncurry toPolar) phaseSide
  inv_hol (z) : z ∈ phaseSide → Hol (Function.uncurry toPolar) (disc 0 z)

  left (a z) : z.1 ∈ polarPatch a → toPolar a (toCart z) = z
  right (a z) : z.1 ∈ polarTarget a → toCart (toPolar a z) = z

  turns (z : Pt K) : z.1 ∈ polarDom → ∀ θ,
    toCart (shiftZ θ z.1, z.2) = Plate.rot θ (toCart z)
  shifts (t z) : toCart (Plate.shift t z) = Plate.shift t (toCart z)
  zooms (r z) : toCart (Plate.zoom r z) = Plate.zoom r (toCart z)

  /-- The canonical one-form. -/
  contact (z) : z ∈ phaseBelt → ∀ v,
    (toCart z).2 ⬝ᵥ ksp (difZ toCart z v).1 = z.2 ⬝ᵥ ksp v.1
  root (z : Pt K) : z.1 ∈ polarDom → ∀ g : KMat 4 4,
    OpticK.root g (toCart z).2 =
      OpticK.root ((polarJac z.1)ᵀ * g * polarJac z.1) z.2

  angular (z : Pt K) : z.1 ∈ polarDom →
    (toCart z).1 1 * (toCart z).2 1 - (toCart z).1 2 * (toCart z).2 0 = z.2 0
  radial (z : Pt K) : z.1 ∈ polarDom →
    ksp (toCart z).1 ⬝ᵥ (toCart z).2 = z.1 2 * z.2 1
  norm_sq (z : Pt K) : z.1 ∈ polarDom →
    (toCart z).2 ⬝ᵥ (toCart z).2 = z.2 1 ^ 2 + ((Plate.toTS z).I / z.1 2) ^ 2
  band (z : Pt K) : z ∈ phaseBelt → (toCart z ∈ Plate.band ↔ z ∈ Plate.band)

end RSky
end

class RSky.CartTheory : Prop where
  laws [Zoom] : RSky.PhasePolarLaws

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
