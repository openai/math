module

public import OAI.NumberTheory.Langlands.DG.Shape.Marks.Refine

/-!
# Killing a set of vertices
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Limits

lemma PreShape.arrow_zero (K : PreShape) (i j : K.Obj) :
    K.Arrow (0 : K.edge i j) :=
  ⟨Deg.zero .., map_zero _, map_zero _, by
    simp only [LinearMap.map_zero, LinearMap.zero_apply, add_zero]⟩

lemma DGCat.Obj.arm_zero {K : Shape} {D : DGCat} (f : Diag K D) (i j : K.Obj) :
    f.arm (K.arrow_zero i j) = 0 := by
  have z : f.armZ (K.arrow_zero i j) = 0 := Subtype.ext (map_zero f.on)
  rw [arm, z, map_zero]

namespace Shape

variable (K : Shape) (P : K.Obj → Prop)

/-- Invert zero arrows among chosen vertices. -/
@[instance_reducible]
def zeros : K.Marks where
  mark {i j} a := P i ∧ P j ∧ a = 0
  arrow := by
    rintro i j _ ⟨_, _, rfl⟩
    exact K.arrow_zero _ _

/-- Kill a set of vertices. -/
abbrev kill : Shape := (K.zeros P).add

variable {D : DGCat}

lemma holds_zeros (f : Diag K D) :
    (K.zeros P).Holds f ↔ ∀ i, P i → IsZero (f.ob i) := by
  constructor
  · intro h i hi
    have := h (0 : K.edge i i) ⟨hi, hi, rfl⟩
    rw [f.arm_zero] at this
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← cancel_epi (0 : f.ob i ⟶ f.ob i), zero_comp, zero_comp]
  · rintro h i j a ⟨hi,hj,_⟩
    exact ⟨0, (h i hi).eq_of_src _ _, (h j hj).eq_of_src _ _⟩

variable {K P}

lemma killed (f : Diag (K.kill P) D) (i) (hi : P i) : IsZero (f.ob i) :=
  (K.holds_zeros _ _).mp ((K.zeros P).holds f) i hi

/-- Descend a shape map. -/
abbrev liftKill {L : Shape} (r : K.Hom L)
    (h : ∀ {D : DGCat.{0}} (f : Diag L D), ∀ i, P i → IsZero (f.ob (r.obj i))) :
    (K.kill P).Hom L :=
  (K.zeros P).lift r (fun f => (K.holds_zeros _ _).mpr (h f))

/-- Descend a diagram. -/
abbrev promoteKill (f : Diag K D) (h : ∀ i, P i → IsZero (f.ob i)) :
    Diag (K.kill P) D :=
  (K.zeros P).promote f ((K.holds_zeros _ _).mpr h)

end Shape
end OAI.NumberTheory.Langlands.DG
