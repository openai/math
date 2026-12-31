module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.WavesKitchen

/-!
# The linear operators for the high inverses
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

/-- Spacetime -/
abbrev X := Fin 4 → K

/-- Complex vectors/covectors -/
abbrev V := Fin 4 → KC

/-- Complex matrices -/
abbrev M := Matrix (Fin 4) (Fin 4) KC

/-! ## Exterior

Physical (not compactified); covariant tensors for equations too.
-/

section

open EE.Spot

/-- Symmetrising. -/
def sym (h : M) : M := (EE.half : KC) • (h+hᵀ)

/-- Slice, contracting first slot. -/
def slice (T : V) (h : M) : V := T ᵥ* h

variable (g : X → M) (T : X → V)

/-- Jump injection. -/
def jump (v : X → V) (x : X) : M :=
  EE.sym (g x *ᵥ T x) (v x)

/-- The augmented system for the projected Einstein equation. Unknowns are
an arbitrary covariant two-tensor and a covector. -/
def Aug (w : X → M × V) (x : X) : M × V :=
  let h := fun y => sym (w y).1
  (linEinstein (-3) g h x + ((w x).1 - h x) + jump g T (fun y => (w y).2) x,
    slice (T x) (h x))

/-- Divergence on the jump tensors. -/
def Rack (v : X → V) : X → V := divCov g (jump g T v)

/-- Lie gauge action on slice. -/
def Axle (v : X → V) (x : X) : V := slice (T x) (deform g v x)

end

/-! ## Collar -/

section

open Cal (D)

/-- General non-divergence-form wave system in components. For real or complex
coefficients and field values. -/
def Yrow {F J : Type} [CommRing F] [SMul K F] [Prices F] [Arcs F]
    (g : X → Matrix (Fin 4) (Fin 4) F) (j : Fin 4 → J → J → X → F)
    (k : J → J → X → F) (v : J → X → F) (i : J) (x : X) : F :=
  (∑ a, ∑ b, g x a b * D a (D b (v i)) x) +
  (∑ a, ∑ᶠ l, j a i l x * D a (v l) x) +
  (∑ᶠ l, k i l x * v l x)

variable {A : Type} [Bins A]

/-- The collar system, with complex field values. -/
def YY (g : X → M) (j : Fin 4 → Belt A → Belt A → X → KC)
    (k : Belt A → Belt A → X → KC)
    (y : X → A) (x : X) : A :=
  rebin (fun i => Yrow g j k (fun l z => bin l (y z)) i x)

end

/-! ## Exterior transport -/

section

open EE.Spot

variable (g : X → M) (θ : X → V)

/-- Divergence of a covector. -/
def expand (x : X) : KC :=
  ∑ i, ∑ j, (g x)⁻¹ i j * nablaCov g θ x i j

/-- Transport on covectors. -/
def trV (a : X → V) (x : X) : V :=
  expand g θ x • a x +
    (2:KC) • ∑ i, ∑ j, ((g x)⁻¹ i j * θ x i) • nablaCov g a x j

/-- Transport on covariant rank-2 tensors. -/
def trM (h : X → M) (x : X) : M :=
  expand g θ x • h x +
    (2:KC) • ∑ i, ∑ j, ((g x)⁻¹ i j * θ x i) • nabla g h x j

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves
