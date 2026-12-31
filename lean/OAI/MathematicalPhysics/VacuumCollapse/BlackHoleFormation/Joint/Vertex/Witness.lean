module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIJointTipEscape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip.Defs

/-!
# Chamber contract and workspace use for the visible emitters

Stronger than needed: conformal non-accumulation of the whole end `Tip.endI`,
in any development even just locally containing that end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching

open SmoothBranching.World

/-- The conformal-extension analogue of `Tip.Obstruction`. -/
def Test (gi : V 4 → Mat 4 4) : Prop :=
  ∀ ⦃S⦄, S ∈ Tip.endI → (Lor.ofSlice gi).ConEscape S Tip.endI

class Ready [Chambers] : Prop where
  ready : ∀ᶠ n in atTop, Test (Chambers.gi n)

/-- Cf. `Tip.Engine.escapes`. -/
theorem Test.escape {gi : V 4 → Mat 4 4} (h : Test gi)
    {w : Workspace} (hw : w.Frame) (hm : BoxMatchGerm w.g w.ic iCoords gi)
    {U : Set w.N} (ho : IsOpen U) (hi : U ∈ Tip.approach w.ic) :
    w.g.ConEscape U (Tip.approach w.ic) := by
  let S := w.ic.target ∩ w.ic.symm ⁻¹' U ∩
    interior {p | (w.g.inChart w.ic).cone p = (Lor.ofSlice gi).cone p}
  have hs : S ∈ Tip.endI := mem_of_superset (inter_mem Tip.iCoords_endI (mem_map.mp hi)) fun p hp =>
    ⟨⟨hw.ibox.target hp.1, hp.2⟩, mem_interior_iff_mem_nhds.mpr (hm p hp.1)⟩
  have he : (w.g.inChart w.ic).IsoEmb w.g 0 S U w.ic.symm :=
    (w.g.isoEmb_chart_symm₁ (hw.ibox.chart.of_le (by decide))).mono
      ((w.ic.symm.isOpen_inter_preimage ho).inter isOpen_interior)
      (fun _ hp => hp.1.1) (fun _ hp => hp.1.2)
  have he' : (Lor.ofSlice gi).IsoEmb w.g 0 S U w.ic.symm :=
    he.congr_cone (fun _ hp => by have e := interior_subset hp.2; exact Eq.symm e) (fun _ _ => rfl)
  exact (h hs).map he'.conEmb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
