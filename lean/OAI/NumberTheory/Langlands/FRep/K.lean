module

public import OAI.NumberTheory.Langlands.FRep.KBase
import OAI.NumberTheory.Langlands.FRep.Char

/-!
# Operations on K-group and character criterion
-/

@[expose] public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

namespace K

variable (a : Class k G) (i : Irr k G) (x : K k G) (f : H →* G)

/-- Virtual dimension. -/
def dim : K k G →+* ℤ :=
  liftRing (fun X => X.dim) (fun e => by rw [e.dim, Nat.cast_add]) (by simp) (by simp)

/-- Virtual character. -/
def char : K k G →+* (G → k) :=
  liftRing FRep.char SES.char char_one char_tensor

def dual : K k G →+* K k G :=
  liftRing (fun X => X.dual.Kcl) (fun e => e.dual.Kcl.trans (add_comm ..)) dual_one.Kcl
    (fun X Y => (X.dual_tensor Y).Kcl.trans (Kcl_tensor ..))

def comp : K k G →+* K k H :=
  liftRing (fun X => (X.comp f).Kcl) (fun e => (e.comp f).Kcl)
    (by rw [comp_one, Kcl_one]) (by intros; rw [comp_tensor, Kcl_tensor])

@[simp] theorem dim_Kcl : X.Kcl.dim = X.dim := by simp only [dim, liftRing_Kcl]
@[simp] theorem dim_class : a.Kcl.dim = a.dim := dim_Kcl _
@[simp] theorem dim_of : (of i).dim = i.val.dim := by rw [← Class.Kcl_irr, dim_class]

@[simp] theorem char_Kcl : X.Kcl.char = X.char := by simp only [char, liftRing_Kcl]
@[simp] theorem char_class : a.Kcl.char = a.char := char_Kcl _
@[simp] theorem char_of : (of i).char = i.val.char := by rw [← Class.Kcl_irr, char_class]

@[simp] theorem dual_Kcl : X.Kcl.dual = X.dual.Kcl := by simp only [dual, liftRing_Kcl]

@[simp] theorem dual_class : a.Kcl.dual = a.dual.Kcl := by
  cases a; simp only [← cl_dual, Class.Kcl_cl, dual_Kcl]

@[simp] theorem dual_of : (of i).dual = of i.dual := by
  rw [← Class.Kcl_irr, dual_class, ← Class.Kcl_irr]
  rfl

@[simp] theorem comp_Kcl : X.Kcl.comp f = (X.comp f).Kcl := by simp only [comp, liftRing_Kcl]

@[simp] theorem comp_class : a.Kcl.comp f = (a.comp f).Kcl := by
  cases a; simp only [← cl_comp, Class.Kcl_cl, comp_Kcl]

@[simp] theorem comp_of : (of i).comp f = (i.val.comp f).Kcl := by
  rw [← Class.Kcl_irr, comp_class]

@[simp] theorem char_one_group : x.char 1 = x.dim := by
  obtain ⟨X, Y, rfl⟩ := x.exists_sub
  simp

instance : CharZero (K k G) := ⟨fun _ _ h => by simpa using congrArg dim h⟩

theorem char_injective [CharZero k] : Function.Injective (@char k G _ _) := by
  rw [injective_iff_map_eq_zero char]
  intro x
  obtain ⟨X, Y, rfl⟩ := x.exists_sub
  rw [map_sub, sub_eq_zero, sub_eq_zero, char_Kcl, char_Kcl, Kcl_eq_iff, factors_eq_iff_char_eq]
  exact id

@[simp] theorem dual_dual : x.dual.dual = x := by
  obtain ⟨X, Y, rfl⟩ := x.exists_sub
  rw [map_sub, map_sub, dual_Kcl, dual_Kcl, dual_Kcl, dual_Kcl, X.dual_dual.Kcl, Y.dual_dual.Kcl]

@[simp] theorem dim_dual : x.dual.dim = x.dim := by
  obtain ⟨X, Y, rfl⟩ := x.exists_sub
  simp

@[simp] theorem char_dual (g : G) : x.dual.char g = x.char g⁻¹ := by
  obtain ⟨X, Y, rfl⟩ := x.exists_sub
  simp

@[simp] theorem dim_comp : (x.comp f).dim = x.dim := by
  obtain ⟨X, Y, rfl⟩ := x.exists_sub
  simp

@[simp] theorem char_comp (h : H) : (x.comp f).char h = x.char (f h) := by
  obtain ⟨X, Y, rfl⟩ := x.exists_sub
  simp

theorem comp_dual : x.dual.comp f = (x.comp f).dual := by
  obtain ⟨X, Y, rfl⟩ := x.exists_sub
  simp [FRep.comp_dual]

@[simp] theorem comp_id : x.comp (.id G) = x := by
  obtain ⟨X, Y, rfl⟩ := x.exists_sub
  simp [FRep.comp_id]

theorem comp_comp {I : Type*} [Group I] (j : I →* H) :
    (x.comp f).comp j = x.comp (f.comp j) := by
  obtain ⟨X, Y, rfl⟩ := x.exists_sub
  simp [FRep.comp_comp]

variable {f} in
theorem comp_injective (hf : Function.Surjective f) :
    Function.Injective (comp f : K k G →+* _) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨X, Y, rfl⟩ := x.exists_sub
  rw [map_sub, sub_eq_zero, sub_eq_zero, comp_Kcl, comp_Kcl, Kcl_eq_iff, Kcl_eq_iff,
    factors_comp_of_surjective _ hf, factors_comp_of_surjective _ hf]
  exact fun h => Multiset.map_injective (f := fun i => Irr.comp i hf)
    (fun _ _ e => Irr.ext (Class.comp_injective hf (congrArg Irr.val e))) h

end K
end OAI.NumberTheory.Langlands.FRep
