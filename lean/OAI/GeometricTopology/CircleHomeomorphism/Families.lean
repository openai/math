module

public import OAI.GeometricTopology.RadialCoordinates.Scaling
public import OAI.GeometricTopology.TorusSubdivision.BeltCoordinates
public import OAI.GeometricTopology.BallPair.Basic

namespace OAI

@[expose] public section

/-!
For continuous families of self-homeomorphisms of the square boundary, evaluation of the
inverses is jointly continuous.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology

open TorusSubdivision

abbrev CircleHomeomorphism:=SquareBoundary ≃ₜ SquareBoundary
namespace CircleHomeomorphism

def toContinuousMap (f : CircleHomeomorphism) : C(SquareBoundary, SquareBoundary) :=
    ⟨f, f.continuous⟩
scoped instance topology : TopologicalSpace CircleHomeomorphism := induced toContinuousMap inferInstance
scoped instance : ContinuousEval CircleHomeomorphism SquareBoundary SquareBoundary where
  continuous_eval := (continuous_induced_dom (f := toContinuousMap)|>.comp continuous_fst).eval continuous_snd

theorem continuous_of_uncurry {X : Type}[TopologicalSpace X] {f : X → CircleHomeomorphism}
    (h : Continuous fun p : X×SquareBoundary => f p.1 p.2) : Continuous f :=
 continuous_induced_rng.mpr (ContinuousMap.continuous_of_continuous_uncurry _ h)

@[fun_prop] lemma continuous_trans : Continuous fun p : CircleHomeomorphism×CircleHomeomorphism => p.1.trans p.2 := by
 apply continuous_of_uncurry
 exact continuous_fst.snd.eval (continuous_fst.fst.eval continuous_snd)

@[fun_prop] lemma continuous_symm : Continuous fun b : CircleHomeomorphism => b.symm := by
 apply continuous_of_uncurry
 rw[continuous_iff_isClosed]
 intro s h
 let K := {z : (CircleHomeomorphism×SquareBoundary)×SquareBoundary | z.2 ∈ s ∧ z.1.1 z.2 = z.1.2}
 have m : IsClosed K := (h.preimage continuous_snd).inter (isClosed_eq
    (continuous_fst.fst.eval continuous_snd) continuous_fst.snd)
 convert! isClosedMap_fst_of_compactSpace _ m using 1
 ext ⟨b, x⟩
 constructor
 · intro a; exact ⟨((b, x), b.symm x), ⟨a, b.apply_symm_apply _⟩, rfl⟩
 rintro ⟨⟨z, y⟩, ⟨a, h⟩, (rfl : z = _)⟩
 change b.symm x ∈ s; rwa [←show b y = x from h, b.symm_apply_apply]
end CircleHomeomorphism
open scoped CircleHomeomorphism

/-- Drive the planar coordinate by a change of angle. -/
def radialExtension (b:CircleHomeomorphism) : Plane ≃ₜ Plane:=
 RadialCoordinates.radialHomeomorph ((boundaryEquivSphere.symm.trans b).trans boundaryEquivSphere)

@[simp] lemma radialExtension_symm (b : CircleHomeomorphism) : (radialExtension b).symm = radialExtension b.symm := rfl
@[simp] lemma norm_radialExtension (b : CircleHomeomorphism) (x : Plane) : ‖radialExtension b x‖=‖x‖ := RadialCoordinates.norm_cone ..
@[simp] lemma radialExtension_circlePoint (b : CircleHomeomorphism) (x : SquareBoundary) : radialExtension b (circlePoint x) = circlePoint (b x) :=
 RadialCoordinates.cone_dir _ (boundaryEquivSphere x)
lemma radialExtension_smul (b : CircleHomeomorphism) (x : SquareBoundary) (r : ℝ) (k : 0 ≤ r) :
    radialExtension b (r • circlePoint x) = r • circlePoint (b x) :=
 RadialCoordinates.cone_s _ (boundaryEquivSphere x) r k
@[simp] lemma radialExtension_refl (x : Plane) : radialExtension (Homeomorph.refl _) x = x := by
 rcases eq_or_ne x 0 with rfl|n
 · exact RadialCoordinates.zero _
 rw [radialExtension, RadialCoordinates.show_dir n, RadialCoordinates.cone_s _ _ _ (norm_nonneg _)]
 rfl
@[fun_prop] lemma continuous_radialExtension : Continuous fun p : CircleHomeomorphism×Plane => radialExtension p.1 p.2 := by
 unfold radialExtension
 exact RadialCoordinates.continuous_radialHomeomorph (g := fun b : CircleHomeomorphism => (boundaryEquivSphere.symm.trans b).trans boundaryEquivSphere) (boundaryEquivSphere.continuous.comp (continuous_fst.eval (boundaryEquivSphere.symm.continuous.comp continuous_snd)))

end GeometricTopology

end

end

end OAI
