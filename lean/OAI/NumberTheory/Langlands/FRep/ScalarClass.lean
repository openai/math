module

public import OAI.NumberTheory.Langlands.FRep.FRepClass
import OAI.NumberTheory.Langlands.FRep.ScalarHom
import OAI.NumberTheory.Langlands.FRep.ScalarOp

/-!
# Scalar extension on isomorphism classes

On classes, `map` and `baseChange` are interchangeable (when mapping by
the designated algebra map), using `Class.map_algebraMap`. Most lemmas
are provided only for `map`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l m : Type} {G : Type*} [Field k] [Field l] [Field m] [Group G]
  (X : FRep k G)

variable (σ : k →+* l)

@[simp] theorem cl_map : (X.map σ).cl = X.cl.map σ :=
  (X.out_cl.symm.map σ).cl

variable (l) in
@[simp] theorem cl_baseChange [Algebra k l] : (X.baseChange l).cl = X.cl.baseChange l :=
  (X.out_cl.symm.baseChange l).cl

namespace Class

variable (x y : Class k G)

variable (l) in
theorem map_algebraMap [Algebra k l] :
    x.map (algebraMap k l) = x.baseChange l :=
  congrArg cl (x.out.map_algebraMap l)

@[simp] theorem map_zero_eq : (0 : Class k G).map σ = 0 := by
  rw [← cl_zero, ← cl_map]
  exact (map_zero_iso _).cl

@[simp] theorem map_one_eq : (1 : Class k G).map σ = 1 := by
  rw [← cl_one, ← cl_map]
  exact (map_one_iso _).cl

@[simp] theorem map_add_eq : (x + y).map σ = x.map σ + y.map σ := by
  cases x; cases y; simp only [← cl_prod, ← cl_map]
  exact (map_prod_iso ..).cl

@[simp] theorem map_mul_eq : (x * y).map σ = x.map σ * y.map σ := by
  cases x; cases y; simp only [← cl_tensor, ← cl_map]
  exact (map_tensor_iso ..).cl

/-- Scalar extension on classes as a semiring homomorphism. -/
def mapRingHom : Class k G →+* Class l G where
  toFun x := x.map σ
  map_zero' := map_zero_eq σ
  map_one' := map_one_eq σ
  map_add' := map_add_eq σ
  map_mul' := map_mul_eq σ

@[simp] theorem mapRingHom_apply : mapRingHom σ x = x.map σ := rfl

@[simp] theorem map_sum_eq {ι : Type*} (s : Finset ι) (x : ι → Class k G) :
    (∑ i ∈ s, x i).map σ = ∑ i ∈ s, (x i).map σ :=
  map_sum (mapRingHom σ) x s

@[simp] theorem map_nsmul_eq (n : ℕ) : (n • x).map σ = n • x.map σ :=
  map_nsmul (mapRingHom σ) _ _

@[simp] theorem map_pow_eq (n : ℕ) : (x ^ n).map σ = (x.map σ) ^ n :=
  map_pow (mapRingHom σ) _ _

theorem map_dual : x.dual.map σ = (x.map σ).dual := by
  cases x; simp only [← cl_dual, ← cl_map]
  exact (map_dual_iso ..).cl

theorem map_comp {H : Type*} [Group H] (f : H →* G) :
    (x.comp f).map σ = (x.map σ).comp f := by
  cases x; simp only [← cl_comp, ← cl_map, FRep.map_comp]

@[simp] theorem map_id : x.map (RingHom.id _) = x := by
  cases x; rw [← cl_map]
  exact (FRep.map_id _).cl

theorem map_map (τ : l →+* m) : (x.map σ).map τ = x.map (τ.comp σ) := by
  cases x; simp only [← cl_map]
  exact (FRep.map_map ..).cl

@[simp] theorem dim_map : (x.map σ).dim = x.dim := by
  cases x; rw [← cl_map, dim_cl, dim_cl, FRep.dim_map]

@[simp] theorem char_map (g : G) : (x.map σ).char g = σ (x.char g) := by
  cases x; rw [← cl_map, char_cl, char_cl, FRep.char_map]

@[simp] theorem det_map (g : G) : (x.map σ).det g = σ (x.det g) := by
  cases x; rw [← cl_map, det_cl, det_cl, FRep.det_map]

@[simp] theorem homDim_map : (x.map σ).homDim (y.map σ) = x.homDim y := by
  cases x; cases y; simp only [← cl_map, homDim_cl, FRep.homDim_map]

theorem injective_map [Infinite k] :
    Function.Injective (fun x : Class k G => x.map σ) := by
  intro x y
  cases x; cases y
  simp only [← cl_map, cl_eq_iff, iso_map_iff, imp_self]

@[simp] theorem map_inj [Infinite k] : x.map σ = y.map σ ↔ x = y :=
  (injective_map σ).eq_iff

end Class
end OAI.NumberTheory.Langlands.FRep
