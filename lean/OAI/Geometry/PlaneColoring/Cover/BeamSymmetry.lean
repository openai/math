module

public import OAI.Geometry.PlaneColoring.Cover.BeamDefinitions
public import OAI.Geometry.PlaneColoring.Reflection

/-!
# Solidity under symmetries
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

open scoped ComplexConjugate

variable (H) (σ : Equiv.Perm Color)

@[simp] theorem throughTangent_relabel (x : ℂ) (a : Color) (t : ℝ) :
    (H.relabel σ).ThroughTangent x a t ↔ H.ThroughTangent x (σ.symm a) t := Iff.rfl

@[simp] theorem solid_relabel (x : ℂ) (a : Color) :
    (H.relabel σ).Solid x a ↔ H.Solid x (σ.symm a) := Iff.rfl

private theorem mem_component_reflect (hy : y ∈ connectedComponentIn (H.reflect a) x) :
    conj y ∈ connectedComponentIn (H a) (conj x) := by
  have hx := connectedComponentIn_nonempty_iff.mp ⟨_,hy⟩
  exact (isPreconnected_connectedComponentIn.image _ Complex.continuous_conj.continuousOn)
    |>.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx))
      (image_subset_iff.mpr (connectedComponentIn_subset _ _)) (mem_image_of_mem _ hy)

@[simp] theorem component_reflect (x y : ℂ) (a : Color) :
    y ∈ connectedComponentIn (H.reflect a) x ↔
      conj y ∈ connectedComponentIn (H a) (conj x) := by
  refine ⟨H.mem_component_reflect, ?_⟩
  simpa using H.reflect.mem_component_reflect (x := conj x) (y := conj y) (a := a)

@[simp] theorem throughTangent_reflect (x : ℂ) (a : Color) (t : ℝ) :
    H.reflect.ThroughTangent x a t ↔ H.ThroughTangent (conj x) a (-t) := by
  simp only [ThroughTangent, component_reflect, ← map_conj_beam, frequently_map]

@[simp] theorem solid_reflect (x : ℂ) (a : Color) :
    H.reflect.Solid x a ↔ H.Solid (conj x) a := by
  unfold Solid
  conv_rhs =>
    rw [neg_surjective.exists]
    enter [1, t]
    rw [neg_surjective.exists]
  simp only [throughTangent_reflect, ray_neg, ← map_neg, ne_eq,
    Complex.isometry_conj.injective.eq_iff]

end OAI.Geometry.PlaneColoring.Cover
