module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Sensors
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import Mathlib.Data.Fintype.BigOperators

/-!
# Matrix notation

For the raw chart connectors (Paper 1, `realization:sec:F`). A space is a finite
alphabet with an attached port. We work explicitly with matrices of scalar
(i.e. underlying categorical) arrows. Convention as for ports: compositions
left-to-right; hence source labels rows. Product of spaces tensors ports;
`pad` is a padded direct sum (not generally itself a biproduct).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open scoped Ac Classical

structure Space (C : Ac.{0}) where
  abc : Abc
  port : C

variable {C : Ac.{0}}

instance [Tensor C] : One (Space C) :=
  ⟨⟨.unit, tUnit C⟩⟩

instance [Tensor C] : Mul (Space C) :=
  ⟨fun A B => ⟨A.abc.prod B.abc, A.port ⊗ₒ B.port⟩⟩

@[instance_reducible] def Space.pad (A B : Space C) : Space C :=
  ⟨A.abc.sum B.abc, bip A.port B.port⟩

def Mat (A B : Space C) := A.abc → B.abc → Mor A.port B.port

variable {A B D : Space C}

instance : AddCommGroup (Mat A B) := inferInstanceAs (AddCommGroup (_ → _ → _))

def Mat.seq (f : Mat A B) (g : Mat B D) : Mat A D :=
  fun x z => ∑ y, f x y ≫ₐ g y z

scoped infixr:80 " ≫ₛ " => Mat.seq

def Mat.tensor [Tensor C] {A' B' : Space C} (f : Mat A B) (g : Mat A' B') :
    Mat (A * A') (B * B') :=
  fun x y => f x.1 y.1 ⊗ₐ g x.2 y.2

scoped infixr:85 " ⊗ₛ " => Mat.tensor

namespace Mat

/-- Reindexing with a fixed port arrow. -/
def jump (σ : A.abc → B.abc) (f : Mor A.port B.port) : Mat A B :=
  fun x y => if σ x = y then f else 0

def id (A : Space C) : Mat A A := jump (fun x => x) (aid _)

def inl : Mat A (A.pad B) := jump Sum.inl bip.inl
def inr : Mat B (A.pad B) := jump Sum.inr bip.inr
def fst : Mat (A.pad B) A := fun x y => if x = Sum.inl y then bip.fst else 0
def snd : Mat (A.pad B) B := fun x y => if x = Sum.inr y then bip.snd else 0

variable {E : Space C}

def pad (f : Mat A B) (g : Mat D E) : Mat (A.pad D) (B.pad E) :=
  fst ≫ₛ f ≫ₛ inl + snd ≫ₛ g ≫ₛ inr

end Mat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

/-! ## MatrixBasic -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

theorem Abc.prod_carrier (a b : Abc) : (a.prod b).carrier = (a.carrier × b.carrier) := rfl

theorem Space.mul_abc {C : Ac.{0}} [Tensor C] (A B : Space C) :
    (A * B).abc = A.abc.prod B.abc := rfl

theorem Space.mul_port {C : Ac.{0}} [Tensor C] (A B : Space C) :
    (A * B).port = SemTensor.tObj A.port B.port := rfl

theorem Abc.sum_carrier (a b : Abc) : (a.sum b).carrier = (a.carrier ⊕ b.carrier) := rfl

theorem Space.pad_abc {C : Ac.{0}} (A B : Space C) :
    (A.pad B).abc = A.abc.sum B.abc := rfl

theorem Space.pad_port {C : Ac.{0}} (A B : Space C) :
    (A.pad B).port = bip A.port B.port := rfl

namespace Mat

open CategoryTheory.Langlands

open scoped Ac Classical

variable {C : Ac.{0}} {A B D E : Space C}

theorem ext {f g : Mat A B} (h : ∀ x y, f x y = g x y) : f = g :=
  funext fun x => funext (h x)

@[simp] theorem zero_apply (x y) : (0 : Mat A B) x y = 0 := rfl
@[simp] theorem add_apply (f g : Mat A B) (x y) : (f + g) x y = f x y + g x y := rfl

theorem seq_apply (f : Mat A B) (g : Mat B D) (x z) :
    (f ≫ₛ g) x z = ∑ y, f x y ≫ₐ g y z := rfl

@[simp] theorem zero_seq (g : Mat B D) : (0 : Mat A B) ≫ₛ g = 0 := by
  exact ext fun _ _ => by simp [seq_apply]

@[simp] theorem seq_zero (f : Mat A B) : f ≫ₛ (0 : Mat B D) = 0 := by
  exact ext fun _ _ => by simp [seq_apply]

theorem add_seq (f f' : Mat A B) (g : Mat B D) :
    (f + f') ≫ₛ g = f ≫ₛ g + f' ≫ₛ g := by
  exact ext fun _ _ => by simp [seq_apply, Mor.add_seq, Finset.sum_add_distrib]

theorem seq_add (f : Mat A B) (g g' : Mat B D) :
    f ≫ₛ (g + g') = f ≫ₛ g + f ≫ₛ g' := by
  exact ext fun _ _ => by simp [seq_apply, Mor.seq_add, Finset.sum_add_distrib]

@[simp] theorem seq_assoc (f : Mat A B) (g : Mat B D) (h : Mat D E) :
    (f ≫ₛ g) ≫ₛ h = f ≫ₛ g ≫ₛ h := by
  refine ext fun _ _ => ?_
  simp only [seq_apply, Mor.sum_seq, Mor.seq_sum, Mor.seq_assoc]
  rw [Finset.sum_comm]

variable {σ : A.abc → B.abc} {τ : B.abc → D.abc} {u : Mor A.port B.port}
variable {v : Mor B.port D.port}

theorem jump_seq_apply (f : Mat B D) (x z) :
    (jump σ u ≫ₛ f) x z = u ≫ₐ f (σ x) z := by
  simp only [seq_apply, jump]
  rw [Finset.sum_eq_single (σ x)]
  · simp
  · intro y _ h; simp [Ne.symm h]
  · simp

theorem seq_jump_apply (f : Mat A B) (h : Function.Injective τ) (x y) :
    (f ≫ₛ jump τ v) x (τ y) = f x y ≫ₐ v := by
  simp only [seq_apply, jump, h.eq_iff]
  rw [Finset.sum_eq_single y]
  · simp
  · intro y' _ h; simp [h]
  · simp

theorem jump_seq :
    jump σ u ≫ₛ jump τ v = jump (τ ∘ σ) (u ≫ₐ v) := by
  refine ext fun x z => ?_
  rw [jump_seq_apply]
  simp only [jump, Function.comp_apply]
  split
  · rfl
  · rw [Mor.seq_zero]

@[simp] theorem id_seq (f : Mat A B) : id A ≫ₛ f = f := by
  exact ext fun _ _ => by simp [id, jump_seq_apply]

@[simp] theorem seq_id (f : Mat A B) : f ≫ₛ id B = f := by
  exact ext fun x y => (seq_jump_apply f Function.injective_id x y).trans (Mor.seq_aid _)

section Tensor

variable [Tensor C] {A' B' D' : Space C}

theorem tensor_apply (f : Mat A B) (g : Mat A' B') (x y) :
    (f ⊗ₛ g) x y = f x.1 y.1 ⊗ₐ g x.2 y.2 := rfl

@[simp] theorem zero_tensor (g : Mat A' B') : (0 : Mat A B) ⊗ₛ g = 0 :=
  ext fun _ _ => by simp [tensor_apply]

@[simp] theorem tensor_zero (f : Mat A B) : f ⊗ₛ (0 : Mat A' B') = 0 :=
  ext fun _ _ => by simp [tensor_apply]

theorem add_tensor (f f' : Mat A B) (g : Mat A' B') :
    (f + f') ⊗ₛ g = f ⊗ₛ g + f' ⊗ₛ g :=
  ext fun _ _ => by simp [tensor_apply, add_tMap]

theorem tensor_add (f : Mat A B) (g g' : Mat A' B') :
    f ⊗ₛ (g + g') = f ⊗ₛ g + f ⊗ₛ g' :=
  ext fun _ _ => by simp [tensor_apply, tMap_add]

theorem jump_tensor {τ : A'.abc → B'.abc} {u' : Mor A'.port B'.port} :
    jump σ u ⊗ₛ jump τ u' = jump (Prod.map σ τ) (u ⊗ₐ u') := by
  refine ext fun ⟨x,x'⟩ ⟨y,y'⟩ => ?_
  simp only [tensor_apply, jump, Prod.map_apply, Space.mul_abc, Prod.mk.injEq]
  by_cases h : σ x = y <;> by_cases h' : τ x' = y' <;> simp [h, h']

@[simp] theorem id_tensor : id A ⊗ₛ id A' = id (A * A') := by
  simp only [id, jump_tensor, tMap_aid]
  rfl

theorem tensor_seq (f : Mat A B) (f' : Mat A' B') (g : Mat B D) (g' : Mat B' D') :
    f ⊗ₛ f' ≫ₛ g ⊗ₛ g' = (f ≫ₛ g) ⊗ₛ (f' ≫ₛ g') := by
  refine ext fun x z => ?_
  simp only [seq_apply, tensor_apply, tMap_seq_tMap, sum_tMap, tMap_sum]
  exact Fintype.sum_prod_type_right (fun y : B.abc × B'.abc =>
    (f x.1 y.1 ≫ₐ g y.1 z.1) ⊗ₐ (f' x.2 y.2 ≫ₐ g' y.2 z.2))

theorem tensor_seq_assoc (f : Mat A B) (f' : Mat A' B') (g : Mat B D)
    (g' : Mat B' D') (t : Mat (D * D') E) :
    f ⊗ₛ f' ≫ₛ g ⊗ₛ g' ≫ₛ t = (f ≫ₛ g) ⊗ₛ (f' ≫ₛ g') ≫ₛ t := by
  rw [← seq_assoc, tensor_seq]

end Tensor

attribute [local simp] Space.pad_abc Space.pad_port Abc.sum_carrier

@[simp] theorem inl_fst (A B : Space C) : (inl : Mat A (A.pad B)) ≫ₛ fst = id A := by
  refine ext fun x y => ?_
  rw [inl, jump_seq_apply]
  by_cases h : x = y <;> simp [fst, h, id, jump]

@[simp] theorem inl_snd (A B : Space C) : (inl : Mat A (A.pad B)) ≫ₛ snd = 0 := by
  refine ext fun x y => ?_
  rw [inl, jump_seq_apply]
  simp [snd]

@[simp] theorem inr_fst (A B : Space C) : (inr : Mat B (A.pad B)) ≫ₛ fst = 0 := by
  refine ext fun x y => ?_
  rw [inr, jump_seq_apply]
  simp [fst]

@[simp] theorem inr_snd (A B : Space C) : (inr : Mat B (A.pad B)) ≫ₛ snd = id B := by
  refine ext fun x y => ?_
  rw [inr, jump_seq_apply]
  by_cases h : x = y <;> simp [snd, h, id, jump]

@[simp] theorem inl_fst_seq (f : Mat A D) :
    (inl : Mat A (A.pad B)) ≫ₛ fst ≫ₛ f = f := by
  rw [← seq_assoc, inl_fst, id_seq]

@[simp] theorem inl_snd_seq (f : Mat B D) :
    (inl : Mat A (A.pad B)) ≫ₛ snd ≫ₛ f = 0 := by
  rw [← seq_assoc, inl_snd, zero_seq]

@[simp] theorem inr_snd_seq (f : Mat B D) :
    (inr : Mat B (A.pad B)) ≫ₛ snd ≫ₛ f = f := by
  rw [← seq_assoc, inr_snd, id_seq]

@[simp] theorem inr_fst_seq (f : Mat A D) :
    (inr : Mat B (A.pad B)) ≫ₛ fst ≫ₛ f = 0 := by
  rw [← seq_assoc, inr_fst, zero_seq]

@[simp] theorem inl_pad (f : Mat A B) (g : Mat D E) :
    inl ≫ₛ f.pad g = f ≫ₛ inl := by simp [pad, seq_add]

@[simp] theorem pad_fst (f : Mat A B) (g : Mat D E) :
    f.pad g ≫ₛ fst = fst ≫ₛ f := by simp [pad, add_seq]

@[simp] theorem inr_pad (f : Mat A B) (g : Mat D E) :
    inr ≫ₛ f.pad g = g ≫ₛ inr := by simp [pad, seq_add]

@[simp] theorem pad_snd (f : Mat A B) (g : Mat D E) :
    f.pad g ≫ₛ snd = snd ≫ₛ g := by simp [pad, add_seq]

theorem fst_seq_inl (f : Mat A D) (x : A.abc) (y : D.abc) :
    ((fst : Mat (A.pad B) A) ≫ₛ f) (Sum.inl x) y = bip.fst ≫ₐ f x y := by
  simp only [seq_apply, fst, Space.pad_abc, Sum.inl.injEq]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ h; simp [Ne.symm h]
  · simp

theorem fst_seq_inr (f : Mat A D) (x : B.abc) (y : D.abc) :
    ((fst : Mat (A.pad B) A) ≫ₛ f) (Sum.inr x) y = 0 := by
  simp [seq_apply, fst]

theorem seq_inl_inl (f : Mat D A) (x : D.abc) (y : A.abc) :
    (f ≫ₛ (inl : Mat A (A.pad B))) x (Sum.inl y) = f x y ≫ₐ bip.inl :=
  seq_jump_apply f Sum.inl_injective x y

theorem seq_inl_inr (f : Mat D A) (x : D.abc) (y : B.abc) :
    (f ≫ₛ (inl : Mat A (A.pad B))) x (Sum.inr y) = 0 := by
  simp [seq_apply, inl, jump]

theorem snd_seq_inr (f : Mat B D) (x : B.abc) (y : D.abc) :
    ((snd : Mat (A.pad B) B) ≫ₛ f) (Sum.inr x) y = bip.snd ≫ₐ f x y := by
  simp only [seq_apply, snd, Space.pad_abc, Sum.inr.injEq]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ h; simp [Ne.symm h]
  · simp

theorem snd_seq_inl (f : Mat B D) (x : A.abc) (y : D.abc) :
    ((snd : Mat (A.pad B) B) ≫ₛ f) (Sum.inl x) y = 0 := by
  simp [seq_apply, snd]

theorem seq_inr_inr (f : Mat D B) (x : D.abc) (y : B.abc) :
    (f ≫ₛ (inr : Mat B (A.pad B))) x (Sum.inr y) = f x y ≫ₐ bip.inr :=
  seq_jump_apply f Sum.inr_injective x y

theorem seq_inr_inl (f : Mat D B) (x : D.abc) (y : A.abc) :
    (f ≫ₛ (inr : Mat B (A.pad B))) x (Sum.inl y) = 0 := by
  simp [seq_apply, inr, jump]

theorem pad_inl_inl (f : Mat A B) (g : Mat D E) (x y) :
    f.pad g (.inl x) (.inl y) = bip.fst ≫ₐ f x y ≫ₐ bip.inl := by
  rw [pad, add_apply, fst_seq_inl, seq_inl_inl, snd_seq_inl, add_zero]

theorem pad_inl_inr (f : Mat A B) (g : Mat D E) (x y) :
    f.pad g (.inl x) (.inr y) = 0 := by
  rw [pad, add_apply, fst_seq_inl, seq_inl_inr, snd_seq_inl, Mor.seq_zero, add_zero]

theorem pad_inr_inr (f : Mat A B) (g : Mat D E) (x y) :
    f.pad g (.inr x) (.inr y) = bip.snd ≫ₐ g x y ≫ₐ bip.inr := by
  rw [pad, add_apply, snd_seq_inr, seq_inr_inr, fst_seq_inr, zero_add]

theorem pad_inr_inl (f : Mat A B) (g : Mat D E) (x y) :
    f.pad g (.inr x) (.inl y) = 0 := by
  rw [pad, add_apply, snd_seq_inr, seq_inr_inl, fst_seq_inr, Mor.seq_zero, zero_add]

theorem pad_seq (f : Mat A B) (g : Mat D E) {A' D' : Space C}
    (u : Mat B A') (v : Mat E D') :
    f.pad g ≫ₛ u.pad v = (f ≫ₛ u).pad (g ≫ₛ v) := by simp [pad, seq_add, add_seq]

end Mat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

/-! ## MatrixIso -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open scoped Ac Classical

variable {C : Ac.{0}}

/-- A joint relabelling and port isomorphism. -/
structure Space.Iso (A B : Space C) where
  re : A.abc ≃ B.abc
  port : IsoA A.port B.port

namespace Space.Iso

variable {A B D E : Space C}

def symm (e : A.Iso B) : B.Iso A := ⟨e.re.symm, e.port.symm⟩

def hom (e : A.Iso B) : Mat A B := Mat.jump e.re e.port.hom
def inv (e : A.Iso B) : Mat B A := e.symm.hom

@[simp] theorem symm_hom (e : A.Iso B) : e.symm.hom = e.inv := rfl
@[simp] theorem symm_inv (e : A.Iso B) : e.symm.inv = e.hom := rfl

@[simp] theorem hom_inv (e : A.Iso B) : e.hom ≫ₛ e.inv = .id A := by
  unfold inv hom symm
  simp [Mat.jump_seq, Mat.id, Function.comp_def, IsoA.symm]

@[simp] theorem inv_hom (e : A.Iso B) : e.inv ≫ₛ e.hom = .id B := e.symm.hom_inv

@[simp] theorem hom_inv_seq (e : A.Iso B) (f : Mat A D) : e.hom ≫ₛ e.inv ≫ₛ f = f := by
  rw [← Mat.seq_assoc, hom_inv, Mat.id_seq]

@[simp] theorem inv_hom_seq (e : A.Iso B) (f : Mat B D) : e.inv ≫ₛ e.hom ≫ₛ f = f :=
  e.symm.hom_inv_seq f

/-- Entrywise test for compatibility. -/
theorem square (e : A.Iso B) (d : D.Iso E) {f : Mat A D} {g : Mat B E}
    (h : ∀ x y, f x y ≫ₐ d.port.hom = e.port.hom ≫ₐ g (e.re x) (d.re y)) :
    f ≫ₛ d.hom = e.hom ≫ₛ g := by
  refine Mat.ext fun x y => ?_
  obtain ⟨y,rfl⟩ := d.re.surjective y
  rw [hom, hom, Mat.seq_jump_apply _ d.re.injective, Mat.jump_seq_apply, h]

variable [Tensor C]

def assoc (A B D : Space C) : (A * B * D).Iso (A * (B * D)) :=
  ⟨Equiv.prodAssoc .., tAssoc ..⟩

def braid (A B : Space C) : (A * B).Iso (B * A) :=
  ⟨Equiv.prodComm .., tBraid ..⟩

def lunit (A : Space C) : (1 * A).Iso A :=
  ⟨Equiv.punitProd .., tLUnit _⟩

def runit (A : Space C) : (A * 1).Iso A :=
  ⟨Equiv.prodPUnit .., tRUnit _⟩

variable {A' B' D' : Space C}

theorem assoc_nat (f : Mat A A') (g : Mat B B') (h : Mat D D') :
    (f ⊗ₛ g) ⊗ₛ h ≫ₛ (assoc ..).hom = (assoc ..).hom ≫ₛ f ⊗ₛ g ⊗ₛ h := by
  refine square _ _ fun x y => ?_
  exact tAssoc_nat (f x.1.1 y.1.1) (g x.1.2 y.1.2) (h x.2 y.2)

theorem braid_nat (f : Mat A A') (g : Mat B B') :
    f ⊗ₛ g ≫ₛ (braid ..).hom = (braid ..).hom ≫ₛ g ⊗ₛ f := by
  refine square _ _ fun x y => ?_
  exact tBraid_nat (f x.1 y.1) (g x.2 y.2)

theorem id_one_apply (x y) :
    Mat.id (1 : Space C) x y = aid (tUnit C) := by
  unfold Mat.id Mat.jump
  rw [ite_eq_left (show x = y from rfl)]
  rfl

theorem lunit_nat (f : Mat A A') :
    Mat.id 1 ⊗ₛ f ≫ₛ (lunit _).hom = (lunit _).hom ≫ₛ f := by
  refine square _ _ fun x y => ?_
  rw [Mat.tensor_apply, id_one_apply]
  exact tLUnit_nat (f x.2 y.2)

theorem runit_nat (f : Mat A A') :
    f ⊗ₛ Mat.id 1 ≫ₛ (runit _).hom = (runit _).hom ≫ₛ f := by
  refine square _ _ fun x y => ?_
  rw [Mat.tensor_apply, id_one_apply]
  exact tRUnit_nat (f x.1 y.1)

end Space.Iso
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
