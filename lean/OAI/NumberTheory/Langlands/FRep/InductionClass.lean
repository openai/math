module

public import OAI.NumberTheory.Langlands.FRep.FRepClass
public import OAI.NumberTheory.Langlands.FRep.Class.ClassDefs
public import OAI.RepresentationTheory.Langlands.InductionCosetSection
public import OAI.GroupTheory.Langlands.InductionIndex
public import OAI.RepresentationTheory.Langlands.MackeyCondition.Mackey
import OAI.NumberTheory.Langlands.FRep.InductionCharacter
import OAI.NumberTheory.Langlands.FRep.Operations
import OAI.NumberTheory.Langlands.FRep.InductionRestriction
import OAI.NumberTheory.Langlands.FRep.InductionScalar

/-!
# Induction of classes: properties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands

variable {k l : Type} [Field k] [Field l] {G H B : Type*} [Group G] [Group H] [Group B]
variable (f : H →* G) [f.range.FiniteIndex]

@[simp]
theorem cl_ind (X : FRep k H) : (X.ind f).cl = X.cl.ind f :=
  (X.out_cl.symm.ind f).cl

namespace Class

open RepresentationTheory.Langlands

variable (x y : Class k H) (v : Class k G)

@[simp]
theorem ind_zero : (0 : Class k H).ind f = 0 := by
  rw [← cl_zero, ← cl_ind, (FRep.ind_zero _).cl, cl_zero]

@[simp]
theorem ind_add : (x + y).ind f = x.ind f + y.ind f := by
  cases x; cases y
  simp only [← cl_prod, ← cl_ind]
  exact (ind_prod ..).cl

def indHom : Class k H →+ Class k G where
  toFun x := x.ind f
  map_zero' := ind_zero _
  map_add' := ind_add _

@[simp] theorem indHom_apply : indHom f x = x.ind f := rfl

@[simp]
theorem ind_nsmul (n : ℕ) : (n • x).ind f = n • x.ind f :=
  map_nsmul (indHom f) _ _

@[simp]
theorem ind_sum {ι : Type*} (s : Finset ι) (x : ι → Class k H) :
    (∑ i ∈ s, x i).ind f = ∑ i ∈ s, (x i).ind f :=
  map_sum (indHom f) x s

theorem mul_ind : v * x.ind f = (v.comp f * x).ind f := by
  cases x; cases v
  simp only [← cl_ind, ← cl_tensor, ← cl_comp]
  exact (tensor_ind ..).cl

theorem ind_mul : x.ind f * v = (x * v.comp f).ind f := by
  rw [mul_comm, mul_ind, mul_comm]

theorem ind_comp : (v.comp f).ind f = v * (1 : Class k H).ind f := by
  rw [mul_ind, mul_one]

theorem homDim_ind : v.homDim (x.ind f) = (v.comp f).homDim x := by
  cases x; cases v
  simp only [← cl_ind, ← cl_comp, homDim_cl, FRep.homDim_ind]

theorem ind_trans (g : G →* B) [g.range.FiniteIndex] :
    (x.ind f).ind g = x.ind (g.comp f) := by
  cases x
  simp only [← cl_ind]
  exact (FRep.ind_trans ..).cl

@[simp]
theorem ind_id : x.ind (.id H) = x := by
  cases x
  rw [← cl_ind, (FRep.ind_id _).cl]

variable {f}

theorem ind_conj {f' : H →* G} [f'.range.FiniteIndex] (r : G)
    (h : ∀ z, f' z * r = r * f z) : x.ind f = x.ind f' := by
  cases x
  rw [← cl_ind, ← cl_ind, (FRep.ind_conj _ r h).cl]

theorem ind_mackey {g : B →* G} {ι : Type} [Fintype ι] {A : ι → Type*} [∀ i, Group (A i)]
    {a : ∀ i, A i →* H} {b : ∀ i, A i →* B} {r : ι → G} [∀ i, (b i).range.FiniteIndex]
    (mc : MackeyCondition f g a b r) :
    (x.ind f).comp g = ∑ i, (x.comp (a i)).ind (b i) := by
  cases x
  rw [← cl_ind, ← cl_comp, (FRep.ind_mackey _ mc).cl, cl_pi]
  simp only [cl_ind, cl_comp]

variable (hf : Function.Injective f)

include hf

theorem dim_ind : (x.ind f).dim = f.range.index * x.dim := by
  cases x
  rw [← cl_ind, dim_cl, dim_cl, FRep.dim_ind _ hf]

theorem homDim_ind_left : (x.ind f).homDim v = x.homDim (v.comp f) := by
  cases x; cases v
  rw [← cl_ind, ← cl_comp, homDim_cl, homDim_cl, FRep.homDim_ind_left _ _ hf]

theorem dual_ind : (x.ind f).dual = x.dual.ind f := by
  cases x
  rw [← cl_ind, ← cl_dual, (FRep.dual_ind _ hf).cl, cl_ind, cl_dual]

theorem char_ind [Fintype (G ⧸ f.range)] [DecidableEq (G ⧸ f.range)]
    (s : CosetSection f) (g : G) :
    (x.ind f).char g = ∑ i, if g • i = i then x.char (s.cocycle g i) else 0 := by
  cases x
  rw [← cl_ind, char_cl, char_cl, FRep.char_ind _ hf s]

theorem map_ind (σ : k →+* l) : (x.ind f).map σ = (x.map σ).ind f := by
  have h : (x.ind f).out.Iso (x.out.ind f) := (x.out.ind f).out_cl
  rw [map, map, (h.map σ).cl, (FRep.map_ind _ σ hf).cl, cl_ind]

variable (l) in
theorem baseChange_ind [Algebra k l] : (x.ind f).baseChange l = (x.baseChange l).ind f := by
  have h : (x.ind f).out.Iso (x.out.ind f) := (x.out.ind f).out_cl
  rw [baseChange, baseChange, (h.baseChange l).cl, (FRep.baseChange_ind l _ hf).cl, cl_ind]

end Class
end OAI.NumberTheory.Langlands.FRep
