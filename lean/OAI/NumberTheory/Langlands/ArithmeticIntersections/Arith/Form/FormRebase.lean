module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormComponent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-! Reframing and changing base in a component. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

variable {R : Arith} {P Q : R.G} {L L' : Form P} {M : Form Q}

def reframeIso (e : IsoA P Q) : Form P ≃o Form Q where
  toFun L := L.reframe e
  invFun M := M.reframe e.symm
  left_inv L := by simp [← reframe_trans]
  right_inv M := by simp [← reframe_trans]
  map_rel_iff' := by
    intro L L'
    refine ⟨fun h => ?_, fun h => reframe_mono h e⟩
    change L.reframe e ≤ L'.reframe e at h
    simpa [← reframe_trans] using reframe_mono h e.symm

namespace Component

/-- Change of origin within a component. -/
def change (h : edist L L' < ⊤) : L.Component ≃o L'.Component where
  toFun X := ⟨X.val, (edist_triangle ..).trans_lt (ENNReal.add_lt_top.mpr ⟨X.finite, h⟩)⟩
  invFun Y := ⟨Y.val, (edist_triangle_right ..).trans_lt (ENNReal.add_lt_top.mpr ⟨Y.finite, h⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem val_change (h : edist L L' < ⊤) (X : L.Component) :
    (change h X).val = X.val := rfl

variable (e : IsoA P Q) (h : edist (L.reframe e) M < ⊤)

/-- Carrying by a rational isomorphism between components. -/
def reframe (h : edist (L.reframe e) M < ⊤) : L.Component ≃o M.Component where
  toFun X := ⟨X.val.reframe e, by
    refine (edist_triangle _ (L.reframe e) _).trans_lt ?_
    rw [edist_reframe]; exact ENNReal.add_lt_top.mpr ⟨X.finite, h⟩⟩
  invFun Y := ⟨Y.val.reframe e.symm, by
    rw [← edist_reframe _ _ e]
    simp only [← reframe_trans, IsoA.symm_trans_self, reframe_refl]
    exact (edist_triangle_right ..).trans_lt (ENNReal.add_lt_top.mpr ⟨Y.finite, h⟩)⟩
  left_inv X := Component.ext ((reframeIso e).symm_apply_apply X.val)
  right_inv Y := Component.ext ((reframeIso e).apply_symm_apply Y.val)
  map_rel_iff' := fun {X Y} => (reframeIso e).le_iff_le (x := X.val) (y := Y.val)

@[simp] theorem val_reframe (X : L.Component) :
    (reframe e h X).val = X.val.reframe e := rfl

@[simp] theorem val_reframe_symm (Y : M.Component) :
    ((reframe e h).symm Y).val = Y.val.reframe e.symm := rfl

@[simp] theorem deg_reframe (X : L.Component) :
    (reframe e h X).deg = X.deg :=
  Form.deg_reframe ..

end Component
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
