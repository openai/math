module

public import OAI.NumberTheory.Langlands.FRep.ClassDefs
public import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
## Semiring of isomorphism classes
-/

@[expose] public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

variable (f : H →* G) (χ ψ : G →* k)

@[simp] theorem cl_zero : (0 : FRep k G).cl = 0 := rfl

@[simp] theorem cl_one : (1 : FRep k G).cl = 1 := rfl

@[simp] theorem cl_prod : (X.prod Y).cl = X.cl + Y.cl :=
  (X.out_cl.symm.prod Y.out_cl.symm).cl

@[simp] theorem cl_tensor : (X.tensor Y).cl = X.cl * Y.cl :=
  (X.out_cl.symm.tensor Y.out_cl.symm).cl

@[simp] theorem cl_comp : (X.comp f).cl = X.cl.comp f :=
  (X.out_cl.symm.comp f).cl

@[simp] theorem cl_dual : X.dual.cl = X.cl.dual :=
  X.out_cl.symm.dual.cl

instance : CommSemiring (Class k G) where
  add_assoc x y z := by
    cases x; cases y; cases z
    simp only [← cl_prod]
    exact (prod_assoc ..).cl
  add_zero x := by
    cases x
    rw [← cl_zero, ← cl_prod]
    exact (prod_zero ..).cl
  zero_add x := by
    cases x
    rw [← cl_zero, ← cl_prod]
    exact (zero_prod ..).cl
  add_comm x y := by
    cases x; cases y
    rw [← cl_prod, ← cl_prod]
    exact (prod_comm ..).cl
  nsmul := nsmulRec
  mul_assoc x y z := by
    cases x; cases y; cases z
    simp only [← cl_tensor]
    exact (tensor_assoc ..).cl
  zero_mul x := by
    cases x
    rw [← cl_zero, ← cl_tensor]
    exact (zero_tensor ..).cl
  mul_zero x := by
    cases x
    rw [← cl_zero, ← cl_tensor]
    exact (tensor_zero ..).cl
  one_mul x := by
    cases x
    rw [← cl_one, ← cl_tensor]
    exact (one_tensor ..).cl
  mul_one x := by
    cases x
    rw [← cl_one, ← cl_tensor]
    exact (tensor_one ..).cl
  mul_comm x y := by
    cases x; cases y
    rw [← cl_tensor, ← cl_tensor]
    exact (tensor_comm ..).cl
  left_distrib x y z := by
    cases x; cases y; cases z
    simp only [← cl_prod, ← cl_tensor]
    exact (tensor_prod ..).cl
  right_distrib x y z := by
    cases x; cases y; cases z
    simp only [← cl_prod, ← cl_tensor]
    exact (prod_tensor ..).cl

@[simp] theorem cl_pi {ι : Type} [t : Fintype ι] (X : ι → FRep k G) :
    (pi X).cl = ∑ i, (X i).cl := by
  suffices h : ∀ ι [Fintype ι], ∀ X : ι → FRep k G, (pi X).cl = ∑ i, (X i).cl by exact h _ X
  apply Fintype.induction_empty_option
  · intro α β _ e ih X
    let := Fintype.ofEquiv β e.symm
    rw [(pi_reindex X e).cl, ih]
    exact e.sum_comp fun i => (X i).cl
  · intro X; simp [(pi_empty X).cl]
  · intro α _ ih X
    rw [(pi_option X).cl, cl_prod, ih, Fintype.sum_option]

@[simp] theorem cl_copies (n : ℕ) : (X.copies n).cl = n • X.cl := by simp [copies]

theorem cl_twist : (X.twist χ).cl = X.cl * (line χ).cl := by
  rw [← (tensor_line ..).cl, cl_tensor]

@[simp] theorem cl_linHom : (X.linHom Y).cl = X.cl.dual * Y.cl := by
  rw [← (dual_tensor_hom ..).cl, cl_tensor, cl_dual]

namespace Class

variable (x y : Class k G)

@[simp] theorem dim_cl : X.cl.dim = X.dim := X.out_cl.dim

@[simp] theorem char_cl : X.cl.char = X.char := X.out_cl.char

@[simp] theorem det_cl : X.cl.det = X.det := X.out_cl.det

@[simp] theorem homDim_cl : X.cl.homDim Y.cl = X.homDim Y := X.out_cl.homDim Y.out_cl

@[simp] theorem dim_zero : (0 : Class k G).dim = 0 := by
  rw [← cl_zero, dim_cl, FRep.dim_zero]

@[simp] theorem dim_one : (1 : Class k G).dim = 1 := by
  rw [← cl_one, dim_cl, FRep.dim_one]

@[simp] theorem dim_add : (x + y).dim = x.dim + y.dim := by
  cases x; cases y; simp only [← cl_prod, dim_cl, dim_prod]

@[simp] theorem dim_mul : (x * y).dim = x.dim * y.dim := by
  cases x; cases y; simp only [← cl_tensor, dim_cl, dim_tensor]

def dimHom : Class k G →+* ℕ :=
  ⟨⟨⟨dim, dim_one⟩, dim_mul⟩, dim_zero, dim_add⟩

@[simp] theorem dimHom_apply : dimHom x = x.dim := rfl

@[simp] theorem dim_eq_zero : x.dim = 0 ↔ x = 0 := by
  cases x; rw [dim_cl, ← iso_zero_iff, ← cl_eq_iff]; rfl

@[simp] theorem char_zero : (0 : Class k G).char = 0 := by
  rw [← cl_zero, char_cl, FRep.char_zero]

@[simp] theorem char_one : (1 : Class k G).char = 1 := by
  rw [← cl_one, char_cl, FRep.char_one]

@[simp] theorem char_add : (x + y).char = x.char + y.char := by
  cases x; cases y; simp only [← cl_prod, char_cl, char_prod]

@[simp] theorem char_mul : (x * y).char = x.char * y.char := by
  cases x; cases y; simp only [← cl_tensor, char_cl, char_tensor]

def charHom : Class k G →+* (G → k) :=
  ⟨⟨⟨char, char_one⟩, char_mul⟩, char_zero, char_add⟩

@[simp] theorem charHom_apply : charHom x = x.char := rfl

@[simp] theorem char_one_group : x.char 1 = x.dim := by
  cases x; rw [dim_cl, char_cl, FRep.char_one_group]

theorem char_conj (g h : G) : x.char (g * h * g⁻¹) = x.char h :=
  x.out.char_conj _ _

@[simp] theorem det_zero : (0 : Class k G).det = 1 := by
  rw [← cl_zero, det_cl, FRep.det_zero]

@[simp] theorem det_one : (1 : Class k G).det = 1 := by
  rw [← cl_one, det_cl, FRep.det_one]

@[simp] theorem det_add : (x + y).det = x.det * y.det := by
  cases x; cases y; simp only [← cl_prod, det_cl, det_prod]

@[simp] theorem dual_zero : (0 : Class k G).dual = 0 := by
  rw [← cl_zero, ← cl_dual]
  exact FRep.dual_zero.cl

@[simp] theorem dual_one : (1 : Class k G).dual = 1 := by
  rw [← cl_one, ← cl_dual]
  exact FRep.dual_one.cl

@[simp] theorem dual_add : (x + y).dual = x.dual + y.dual := by
  cases x; cases y; simp only [← cl_prod, ← cl_dual]
  exact (dual_prod ..).cl

@[simp] theorem dual_mul : (x * y).dual = x.dual * y.dual := by
  cases x; cases y; simp only [← cl_tensor, ← cl_dual]
  exact (dual_tensor ..).cl

@[simp] theorem dual_dual : x.dual.dual = x := by
  cases x; simp only [← cl_dual]
  exact (FRep.dual_dual ..).cl

def dualHom : Class k G →+* Class k G :=
  ⟨⟨⟨dual, dual_one⟩, dual_mul⟩, dual_zero, dual_add⟩

@[simp] theorem dualHom_apply : dualHom x = x.dual := rfl

@[simp] theorem dim_dual : x.dual.dim = x.dim := by
  cases x; simp only [← cl_dual, dim_cl, FRep.dim_dual]

@[simp] theorem char_dual (g : G) : x.dual.char g = x.char g⁻¹ := by
  cases x; simp only [← cl_dual, char_cl, FRep.char_dual]

@[simp] theorem det_dual (g : G) : x.dual.det g = x.det g⁻¹ := by
  cases x; simp only [← cl_dual, det_cl, FRep.det_dual]

@[simp] theorem comp_zero : (0 : Class k G).comp f = 0 := by
  rw [← cl_zero, ← cl_zero, ← cl_comp, FRep.comp_zero]

@[simp] theorem comp_one : (1 : Class k G).comp f = 1 := by
  rw [← cl_one, ← cl_one, ← cl_comp, FRep.comp_one]

@[simp] theorem comp_add : (x + y).comp f = x.comp f + y.comp f := by
  cases x; cases y; simp only [← cl_prod, ← cl_comp, FRep.comp_prod]

@[simp] theorem comp_mul : (x * y).comp f = x.comp f * y.comp f := by
  cases x; cases y; simp only [← cl_tensor, ← cl_comp, FRep.comp_tensor]

def compHom : Class k G →+* Class k H :=
  ⟨⟨⟨fun x => x.comp f, comp_one _⟩, comp_mul _⟩, comp_zero _, comp_add _⟩

@[simp] theorem compHom_apply : compHom f x = x.comp f := rfl

@[simp] theorem dim_comp : (x.comp f).dim = x.dim := by
  cases x; simp only [← cl_comp, dim_cl, FRep.dim_comp]

@[simp] theorem char_comp (h : H) : (x.comp f).char h = x.char (f h) := by
  cases x; simp only [← cl_comp, char_cl, FRep.char_comp]

@[simp] theorem det_comp : (x.comp f).det = x.det.comp f := by
  cases x; simp only [← cl_comp, det_cl, FRep.det_comp]

theorem comp_dual : x.dual.comp f = (x.comp f).dual := by
  cases x; simp only [← cl_dual, ← cl_comp, FRep.comp_dual]

@[simp] theorem comp_id : x.comp (.id G) = x := by
  cases x; simp only [← cl_comp, FRep.comp_id]

theorem comp_comp {I : Type*} [Group I] (j : I →* H) :
    (x.comp f).comp j = x.comp (f.comp j) := by
  cases x; simp only [← cl_comp, FRep.comp_comp]

variable {ι : Type*} (s : Finset ι) (v : ι → Class k G)

@[simp] theorem dim_sum : (∑ i ∈ s, v i).dim = ∑ i ∈ s, (v i).dim :=
  map_sum dimHom v s

@[simp] theorem dim_nsmul (n : ℕ) : (n • x).dim = n • x.dim :=
  map_nsmul dimHom _ _

@[simp] theorem dim_pow (n : ℕ) : (x ^ n).dim = x.dim ^ n :=
  map_pow dimHom _ _

@[simp] theorem char_sum : (∑ i ∈ s, v i).char = ∑ i ∈ s, (v i).char :=
  map_sum charHom v s

@[simp] theorem char_nsmul (n : ℕ) : (n • x).char = n • x.char :=
  map_nsmul charHom _ _

@[simp] theorem char_pow (n : ℕ) : (x ^ n).char = x.char ^ n :=
  map_pow charHom _ _

@[simp] theorem dual_sum : (∑ i ∈ s, v i).dual = ∑ i ∈ s, (v i).dual :=
  map_sum dualHom v s

@[simp] theorem dual_nsmul (n : ℕ) : (n • x).dual = n • x.dual :=
  map_nsmul dualHom _ _

@[simp] theorem dual_pow (n : ℕ) : (x ^ n).dual = x.dual ^ n :=
  map_pow dualHom _ _

@[simp] theorem comp_sum : (∑ i ∈ s, v i).comp f = ∑ i ∈ s, (v i).comp f :=
  map_sum (compHom f) v s

@[simp] theorem comp_nsmul (n : ℕ) : (n • x).comp f = n • x.comp f :=
  map_nsmul (compHom f) _ _

@[simp] theorem comp_pow (n : ℕ) : (x ^ n).comp f = x.comp f ^ n :=
  map_pow (compHom f) _ _

instance : NoZeroDivisors (Class k G) :=
  ⟨fun {a b} h => by simpa using (dim_eq_zero (a * b)).mpr h⟩

instance : CharZero (Class k G) := by
  constructor
  intro a b h
  simpa only [map_natCast, Nat.cast_id] using congrArg dimHom h

end Class

theorem cl_line_mul : (line (χ * ψ)).cl = (line χ).cl * (line ψ).cl := by
  rw [← cl_tensor, (line_tensor_line χ ψ).cl]

end OAI.NumberTheory.Langlands.FRep
