module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Kit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.States.Works

/-!
# Closing a tensor family and its symmetric core
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix ComplexConjugate

variable {n : ℕ} {E : Type}

/-- Closed under the tensor operations and contains all intertwiners. -/
structure Envelopes (F : Family n E) : Prop where
  includes {A B f} : Intertwines f → f ∈ F A B
  mul {A B C} {f g} : f ∈ F B C → g ∈ F A B → f * g ∈ F A C
  tensor {A A' B B'} {f g} :
    f ∈ F A B → g ∈ F A' B' → tensor f g ∈ F (A ++ A') (B ++ B')

variable {A B C A' B' : Word n E}

namespace States
universe u
variable {O : Coordinate n E} {θ : Equiv.Perm E}
  {s : D n E ℂ} {S : Cycles.{u} n E θ} {Φ : S.space []}
  (t : States S Φ (O.point θ s))
  (σ : O.Fiber θ s →ₐ[ℂ] ℂ)

def image : Family n E := fun A B => {
  carrier := {f | ∃ v : Mat A B _, t.Works v ∧ v.map σ = f}
  zero_mem' :=
    ⟨_,t.works_extend intertwines_zero, by rw [map_extend,extend_self]⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,hx.add hy,Matrix.ext fun i j => map_add σ (x i j) (y i j)⟩
  smul_mem' := by
    rintro c _ ⟨x,hx,rfl⟩
    exact ⟨_,hx.smul c,Matrix.ext fun i j => map_smul σ c (x i j)⟩
}

lemma envelops_image : Envelopes (t.image σ) where
  includes h := ⟨_,t.works_extend h,by rw [map_extend,extend_self]⟩
  mul hx hy := by
    obtain ⟨_,x,rfl⟩ := hx
    obtain ⟨_,y,rfl⟩ := hy
    exact ⟨_,x.mul y,Matrix.map_mul ..⟩
  tensor hx hy := by
    obtain ⟨_,x,rfl⟩ := hx
    obtain ⟨_,y,rfl⟩ := hy
    exact ⟨_,x.tensor_right y,map_tensor ..⟩

lemma arrow_image : arrow θ A (mapD σ.toRingHom (O.point θ s)) ∈ t.image σ _ _ :=
  ⟨_,t.works_arrow,map_arrow ..⟩

end States

def realCore (F : Family n E) : Family n E := fun A B => {
  carrier := {f | f ∈ F A B ∧ f.map conj ∈ F A B}
  zero_mem' := ⟨(F _ _).zero_mem, by rw [Matrix.map_zero _ (map_zero _)]; exact (F _ _).zero_mem⟩
  add_mem' hx hy := ⟨(F _ _).add_mem hx.1 hy.1, by
    rw [Matrix.map_add _ (map_add _)]
    exact (F _ _).add_mem hx.2 hy.2⟩
  smul_mem' c x hx := ⟨(F _ _).smul_mem c hx.1, by
    rw [show (c • x).map conj = conj c • x.map conj from
      Matrix.ext fun i j => map_mul conj c (x i j)]
    exact (F _ _).smul_mem _ hx.2⟩
}

variable {F : Family n E}

lemma realCore_closed {x} (hx : x ∈ realCore F A B) : x.map conj ∈ realCore F A B := by
  refine ⟨hx.2,?_⟩
  rw [show (x.map conj).map conj = x from Matrix.ext fun _ _ => star_star _]
  exact hx.1

lemma Envelopes.real (h : Envelopes F) : Envelopes (realCore F) where
  includes hx := ⟨h.includes hx,h.includes (hx.map_equiv starRingAut)⟩
  mul hx hy := ⟨h.mul hx.1 hy.1,by rw [Matrix.map_mul]; exact h.mul hx.2 hy.2⟩
  tensor hx hy := ⟨h.tensor hx.1 hy.1,by rw [map_tensor]; exact h.tensor hx.2 hy.2⟩

def coreMaps (F : Family n E) : Family n E := fun A B => {
  carrier := {f | f ∈ realCore F A B ∧ fᵀ ∈ realCore F B A}
  zero_mem' := ⟨(realCore F _ _).zero_mem, (realCore F _ _).zero_mem⟩
  add_mem' hx hy := ⟨(realCore F _ _).add_mem hx.1 hy.1,(realCore F _ _).add_mem hx.2 hy.2⟩
  smul_mem' c _ hx := ⟨(realCore F _ _).smul_mem c hx.1,(realCore F _ _).smul_mem c hx.2⟩
}

private lemma trans_tensor (x : Mat A B ℂ) (y : Mat A' B' ℂ) :
    (tensor x y)ᵀ = tensor xᵀ yᵀ := by
  apply Matrix.ext
  intro i j
  obtain ⟨_,_,rfl⟩ := split i
  obtain ⟨_,_,rfl⟩ := split j
  rw [Matrix.transpose_apply,tensor_apply,tensor_apply]; rfl

lemma Envelopes.core (h : Envelopes F) : Envelopes (coreMaps F) where
  includes hx := ⟨h.real.includes hx,h.real.includes hx.transpose⟩
  mul hx hy := ⟨h.real.mul hx.1 hy.1,by rw [Matrix.transpose_mul]; exact h.real.mul hy.2 hx.2⟩
  tensor hx hy := ⟨h.real.tensor hx.1 hy.1,by rw [trans_tensor]; exact h.real.tensor hx.2 hy.2⟩

lemma Envelopes.kit [NeZero n] (h : Envelopes F) : TensorKit (coreMaps F) where
  one := h.core.includes intertwines_one
  mul := h.core.mul
  tensor := h.core.tensor
  transpose hx := ⟨hx.2,hx.1⟩
  conjugate hx := ⟨realCore_closed hx.1,realCore_closed hx.2⟩
  swap _ _ _ _ := h.core.includes intertwines_swap
  cup _ := h.core.includes intertwines_cup
  refineStep _ := h.core.includes (intertwines_refineStep _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
