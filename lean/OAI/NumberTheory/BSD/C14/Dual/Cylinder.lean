module

public import OAI.NumberTheory.BSD.C14.Dual.TensorFlat
public import OAI.NumberTheory.BSD.C09.Rect

/-!
# Dual cylinders as complete lattice homomorphisms

Continuity and complete meets/joins.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

open scoped HeckeWeil.AR.DualLen

variable {C : Stage} [C.Tensor] [C.TensorVol] [C.Full]

/-- Cylinder from the left. -/
def dcylL (X Y : C.Obj) : CompleteLatticeHom X.DCut (X ⊗ₒ Y).DCut :=
  (X.drect Y).leftCL

/-- Cylinder from the right. -/
def dcylR (X Y : C.Obj) : CompleteLatticeHom Y.DCut (X ⊗ₒ Y).DCut :=
  (X.drect Y).rightCL

theorem dcylL_apply (X Y : C.Obj) (U : X.DCut) : X.dcylL Y U = U ⊗ᵈ ⊤ := rfl

theorem dcylR_apply (X Y : C.Obj) (V : Y.DCut) : X.dcylR Y V = ⊤ ⊗ᵈ V := rfl

@[fun_prop] theorem continuous_dcylL (X Y : C.Obj) : Continuous (X.dcylL Y) :=
  (X.drect Y).continuous_left

@[fun_prop] theorem continuous_dcylR (X Y : C.Obj) : Continuous (X.dcylR Y) :=
  (X.drect Y).continuous_right

namespace DCut

variable {α : Sort*} {T : Type*} [TopologicalSpace T]

variable {X Y : C.Obj} {f : T → X.DCut} {g : T → Y.DCut}

@[fun_prop] theorem continuous_tens (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => f x ⊗ᵈ g x :=
  (X.drect Y).continuous_box_comp hf hg

@[fun_prop] theorem continuous_cross (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (f x).cross (g x) :=
  by simpa only [drect_cross] using (X.drect Y).continuous_cross_comp hf hg

theorem iSup_tens (U : α → X.DCut) (V : Y.DCut) :
    (⨆ a, U a) ⊗ᵈ V = ⨆ a, U a ⊗ᵈ V :=
  (X.drect Y).box_iSup_left U V

theorem tens_iSup (U : X.DCut) (V : α → Y.DCut) :
    U ⊗ᵈ (⨆ a, V a) = ⨆ a, U ⊗ᵈ V a :=
  (X.drect Y).box_iSup_right U V

theorem tens_iInf_iInf (U : α → X.DCut) (V : α → Y.DCut) :
    (⨅ a, U a) ⊗ᵈ (⨅ a, V a) = ⨅ a, U a ⊗ᵈ V a :=
  (X.drect Y).box_iInf U V

theorem iInf_cross (U : α → X.DCut) (V : Y.DCut) :
    (⨅ a, U a).cross V = ⨅ a, (U a).cross V :=
  by simpa only [drect_cross] using (X.drect Y).cross_iInf_left U V

theorem cross_iInf (U : X.DCut) (V : α → Y.DCut) :
    U.cross (⨅ a, V a) = ⨅ a, U.cross (V a) :=
  by simpa only [drect_cross] using (X.drect Y).cross_iInf_right U V

theorem cross_iSup_iSup (U : α → X.DCut) (V : α → Y.DCut) :
    (⨆ a, U a).cross (⨆ a, V a) = ⨆ a, (U a).cross (V a) :=
  by simpa only [drect_cross] using (X.drect Y).cross_iSup U V

end DCut
end OAI.NumberTheory.ShaFiniteness.Stage.Obj
