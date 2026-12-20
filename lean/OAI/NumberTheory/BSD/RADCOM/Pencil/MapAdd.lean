module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic

/-! Additivity and linearity of the pencil action. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen.Act

open Sheet

variable {T : Tower} {C : Sheet} {F : Pen T C} (h : F.Act)
variable {u v : HMat ℕ} {s t : T.A}

section Add

variable (hu : u ∈ F.dom) (hv : v ∈ F.dom)
include h hu hv

/-- Action from u to v as an additive map. -/
def addHom : T.H (v-u) →+ (F.obj u).Hom (F.obj v) :=
  AddMonoidHom.mk' (fun x => ⟨F.map u v x, F.map_on ..⟩)
    fun x y => Ob.Hom.ext (h.map_add hu hv x.property y.property)

@[simp] theorem arr_addHom (x : T.H (v-u)) :
    (h.addHom hu hv x).arr = F.map u v x :=
  rfl

theorem map_zero : F.map u v 0 = (F.obj u).zero (F.obj v) :=
  congrArg Ob.Hom.arr ((h.addHom hu hv).map_zero)

theorem map_neg (hs : s ∈ T.H (v-u)) : F.map u v (-s) = -F.map u v s :=
  congrArg Ob.Hom.arr ((h.addHom hu hv).map_neg ⟨s, hs⟩)

theorem map_sub (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v-u)) :
    F.map u v (s-t) = F.map u v s - F.map u v t :=
  congrArg Ob.Hom.arr ((h.addHom hu hv).map_sub ⟨s, hs⟩ ⟨t, ht⟩)

end Add

variable [T.BasicLaws] [C.Linear KB] (hl : F.Linear)
variable (hu : u ∈ F.dom) (hv : v ∈ F.dom)
include h hl hu hv

theorem map_smul (hs : s ∈ T.H (v-u)) (a : KB) :
    F.map u v (a • s) = a • F.map u v s := by
  have ha : algebraMap KB T.A a ∈ T.H (v-v) := by rw [sub_self]; exact T.scalar_mem a
  rw [Algebra.smul_def, ← h.map_comp hu hv hv hs ha, hl.map_sca hv, Arr.sca_comp a (tgt_map ..)]

/-- Action as a KB-linear map. -/
def linearMap : T.H (v-u) →ₗ[KB] (F.obj u).Hom (F.obj v) where
  __ := h.addHom hu hv
  map_smul' a x := Ob.Hom.ext (h.map_smul hl hu hv x.property a)

@[simp] theorem arr_linearMap (x : T.H (v-u)) :
    (h.linearMap hl hu hv x).arr = F.map u v x :=
  rfl

end OAI.NumberTheory.BSD.RADCOM.Pen.Act
