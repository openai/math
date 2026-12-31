module

public import OAI.NumberTheory.Langlands.FRep.FRepClass
public import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Spectra on isomorphism classes
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H]

namespace Class

open Extensions

variable (X : FRep k G) (x y : Class k G) (g : G)

@[simp] theorem charpoly_cl : X.cl.charpoly = X.charpoly := X.out_cl.charpoly

@[simp] theorem charpoly_zero : (0 : Class k G).charpoly g = 1 := by
  rw [← cl_zero, charpoly_cl, FRep.charpoly_zero]

theorem charpoly_add : (x + y).charpoly g = x.charpoly g * y.charpoly g := by
  change (x.out.prod y.out).cl.charpoly g = _
  rw [charpoly_cl, FRep.charpoly_prod]
  rfl

@[simp] theorem charpoly_comp (f : H →* G) (a : H) :
    (x.comp f).charpoly a = x.charpoly (f a) :=
  congrFun (charpoly_cl _) a

theorem charpoly_sum {ι : Type*} (v : ι → Class k G) (s : Finset ι) :
    (∑ i ∈ s, v i).charpoly g = ∏ i ∈ s, (v i).charpoly g := by
  classical
  induction s using Finset.induction_on <;> simp [*, charpoly_add]

@[simp] theorem euler_cl : X.cl.euler = X.euler := X.out_cl.euler

@[simp] theorem euler_zero : (0 : Class k G).euler g = 1 := by
  rw [← cl_zero, euler_cl, FRep.euler_zero]

theorem euler_add : (x + y).euler g = x.euler g * y.euler g := by
  change (x.out.prod y.out).cl.euler g = _
  rw [euler_cl, FRep.euler_prod]
  rfl

@[simp] theorem euler_comp (f : H →* G) (a : H) :
    (x.comp f).euler a = x.euler (f a) :=
  congrFun (euler_cl _) a

theorem euler_sum {ι : Type*} (v : ι → Class k G) (s : Finset ι) :
    (∑ i ∈ s, v i).euler g = ∏ i ∈ s, (v i).euler g := by
  classical
  induction s using Finset.induction_on <;> simp [*, euler_add]

@[simp] theorem roots_cl : X.cl.roots = X.roots := X.out_cl.roots

@[simp] theorem roots_zero : (0 : Class k G).roots g = 0 := by
  rw [← cl_zero, roots_cl, FRep.roots_zero]

theorem roots_add : (x + y).roots g = x.roots g + y.roots g := by
  change (x.out.prod y.out).cl.roots g = _
  rw [roots_cl, FRep.roots_prod]
  rfl

@[simp] theorem roots_comp (f : H →* G) (a : H) :
    (x.comp f).roots a = x.roots (f a) :=
  congrFun (roots_cl _) a

theorem roots_sum {ι : Type*} (v : ι → Class k G) (s : Finset ι) :
    (∑ i ∈ s, v i).roots g = ∑ i ∈ s, (v i).roots g := by
  classical
  induction s using Finset.induction_on <;> simp [*, roots_add]

@[simp] theorem roots_one : (1 : Class k G).roots g = {1} := by
  rw [← cl_one, roots_cl, FRep.roots_one]

@[simp] theorem zero_notMem_roots : 0 ∉ x.roots g := x.out.zero_notMem_roots g

theorem roots_conj (h : G) : x.roots (g * h * g⁻¹) = x.roots h := x.out.roots_conj g h

variable [IsAlgClosed k]

theorem roots_mul : (x * y).roots g = (x.roots g).tensor (y.roots g) :=
  (congrFun (roots_cl _) g).trans (x.out.roots_tensor y.out g)

theorem roots_dual : x.dual.roots g = (x.roots g).map (·⁻¹) :=
  (congrFun (roots_cl _) g).trans (x.out.roots_dual g)

@[simp] theorem card_roots : (x.roots g).card = x.dim := x.out.card_roots g

@[simp] theorem sum_roots : (x.roots g).sum = x.char g := x.out.sum_roots g

@[simp] theorem prod_roots : (x.roots g).prod = x.det g := x.out.prod_roots g

end Class

variable {ι : Type} [Fintype ι] (X : ι → FRep k G) (g : G)

theorem charpoly_pi : (pi X).charpoly g = ∏ i, (X i).charpoly g := by
  rw [← Class.charpoly_cl, cl_pi, Class.charpoly_sum]
  simp only [Class.charpoly_cl]

theorem euler_pi : (pi X).euler g = ∏ i, (X i).euler g := by
  rw [← Class.euler_cl, cl_pi, Class.euler_sum]
  simp only [Class.euler_cl]

theorem roots_pi : (pi X).roots g = ∑ i, (X i).roots g := by
  rw [← Class.roots_cl, cl_pi, Class.roots_sum]
  simp only [Class.roots_cl]

end OAI.NumberTheory.Langlands.FRep
