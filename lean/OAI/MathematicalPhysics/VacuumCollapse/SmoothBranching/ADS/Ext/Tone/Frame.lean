module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec

/-!
# An orthonormal frame for the pencil construction

We normalize directions and covectors using a frame of covectors
for the nominal metric, with time measured by the normal to the
Cartesian slice. The spatial axes don't matter (the prescription
is equivariant under changes); for smoothness we can just use
Gram-Schmidt.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

/-- Unit future temporal covector. -/
def temp (g : KMat 4 4) : KV 4 := ktx (-(K.sqrt (-g⁻¹ 0 0))⁻¹) 0

/-- Orthonormal frame (columns are covectors). -/
structure Tetrad (g F : KMat 4 4) : Prop where
  healthy : Healthy g
  ortho : Fᵀ * g⁻¹ * F = keta 4
  time : F *ᵥ ktx 1 0 = temp g
  price : Price 0 F
  inv_price : Price 0 F⁻¹
  det_low : Low 0 F.det

/-- Contract for the temporal frame choice through all healthy metrics. -/
class FrameTheory : Prop where
  family : ∀ [Zoom], ∃ F : KMat 4 4 → KMat 4 4,
    (∀ g, Healthy g → Tetrad g (F g)) ∧ Hol F {g | Healthy g} ∧ LiftsOn F {g | Healthy g}

theorem FrameTheory.exists_tetrad [FrameTheory] {g : KMat 4 4} (hg : Healthy g) :
    ∃ F, Tetrad g F := by
  obtain ⟨_, h, _⟩ := FrameTheory.family
  exact ⟨_, h _ hg⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
