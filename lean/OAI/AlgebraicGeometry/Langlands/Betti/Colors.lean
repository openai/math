module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Finite colors

Projection notation for a finite direct sum decomposition.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti

/-- Integer colors between 0 and k; e.g. Hodge types. -/
structure Colors (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  p : ℤ → Module.End ℂ V
  out (a : ℤ) (h : a ∉ Finset.Icc 0 (k:ℤ)) (x : V) : p a x = 0
  orth (a b : ℤ) (x : V) : p a (p b x) = if a = b then p b x else 0
  total (x : V) : ∑ a ∈ Finset.Icc 0 (k:ℤ), p a x = x

namespace Colors

variable {k l : ℕ} {V W : Type*}
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (C : Colors k V) (D : Colors l W)
  {a : ℤ} {x : V}

def sector (a : ℤ) : Submodule ℂ V := LinearMap.range (C.p a)

lemma p_mem (a : ℤ) (x : V) : C.p a x ∈ C.sector a := ⟨_,rfl⟩

lemma apply_sector (b : ℤ) (h : x ∈ C.sector a) : C.p b x = if b = a then x else 0 := by
  obtain ⟨y,rfl⟩ := h
  exact C.orth _ _ _

lemma fix (h : x ∈ C.sector a) : C.p a x = x := by rw [C.apply_sector _ h, ite_eq_left rfl]


lemma fix_iff : C.p a x = x ↔ x ∈ C.sector a := ⟨fun e => ⟨_,e⟩, C.fix⟩

lemma in_range (h : x ∈ C.sector a) (ne : x ≠ 0) : a ∈ Finset.Icc 0 (k:ℤ) := by
  by_contra hn
  exact ne ((C.fix h).symm.trans (C.out a hn x))

lemma eq_of_proj {y : V} (h : ∀ a, C.p a x = C.p a y) : x = y := by
  rw [← C.total x, ← C.total y]
  exact Finset.sum_congr rfl (fun _ _ => h _)

/-- Induction to single-color vectors. -/
@[elab_as_elim] lemma induction {motive : V → Prop} (x : V)
    (pure : ∀ a x, x ∈ C.sector a → motive x)
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  rw [← C.total x]
  exact Finset.sum_induction _ motive add
    (pure 0 0 (zero_mem _)) (fun a _ => pure a _ (C.p_mem ..))

lemma proj_map {r : ℤ → ℤ} (hinj : Function.Injective r) {F : Type*} [FunLike F V W]
    [AddMonoidHomClass F V W] (f : F)
    (h : ∀ a x, x ∈ C.sector a → f x ∈ D.sector (r a)) (a : ℤ) (x : V) :
    D.p (r a) (f x) = f (C.p a x) := by
  induction x using C.induction with
  | add => simp_all only [map_add]
  | pure b x hx =>
    rw [D.apply_sector _ (h b x hx), C.apply_sector _ hx]
    simp [hinj.eq_iff, apply_ite f]


def scale (d : ℤ → ℂ) : Module.End ℂ V :=
  ∑ a ∈ Finset.Icc 0 (k:ℤ), d a • C.p a

lemma scale_sector (d : ℤ → ℂ) (h : x ∈ C.sector a) : C.scale d x = d a • x := by
  by_cases hx : x = 0
  · simp [hx]
  simp [scale, LinearMap.sum_apply, C.apply_sector _ h, C.in_range h hx]

lemma scale_sector_mem (d : ℤ → ℂ) (h : x ∈ C.sector a) :
    C.scale d x ∈ C.sector a := by
  rw [C.scale_sector d h]
  exact Submodule.smul_mem _ _ h

lemma scale_one (x : V) : C.scale (fun _ => 1) x = x := by
  simp [scale, LinearMap.sum_apply, C.total]

lemma scale_scale (d e : ℤ → ℂ) (x : V) :
    C.scale d (C.scale e x) = C.scale (fun a => d a * e a) x := by
  induction x using C.induction with
  | add => simp_all only [map_add]
  | pure a x hx =>
    rw [C.scale_sector d (C.scale_sector_mem _ hx), C.scale_sector _ hx,
      C.scale_sector _ hx, smul_smul]

variable (S : Submodule ℂ V) (hS : ∀ a x, x ∈ S → C.p a x ∈ S)

def sub (hS : ∀ a x, x ∈ S → C.p a x ∈ S) : Colors k S where
  p a := (C.p a).restrict (fun {x} => hS a x)
  out a ha x := Subtype.ext (C.out a ha x)
  orth a b x := by
    apply Subtype.ext
    rw [apply_ite Subtype.val]
    exact C.orth a b x
  total x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact C.total x


lemma sub_sector {x : S} :
    x ∈ (C.sub S hS).sector a ↔ x.val ∈ C.sector a := by
  rw [← fix_iff, ← fix_iff, Subtype.ext_iff]
  rfl

variable {ι : Type*} {U : ι → Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]

def pi (c : ∀ i, Colors k (U i)) : Colors k (∀ i, U i) where
  p a := LinearMap.pi (fun i => (c i).p a ∘ₗ LinearMap.proj i)
  out a ha x := funext fun i => (c i).out a ha (x i)
  orth a b x := by
    funext i
    rw [ite_apply]
    exact (c i).orth a b (x i)
  total x := by
    funext i
    rw [Finset.sum_apply]
    exact (c i).total (x i)

lemma pi_sector (c : ∀ i, Colors k (U i)) {x : ∀ i, U i} :
    x ∈ (pi c).sector a ↔ ∀ i, x i ∈ (c i).sector a := by
  simp only [← fix_iff, funext_iff]
  rfl

open scoped TensorProduct

def tensorRight (W : Type*) [AddCommGroup W] [Module ℂ W] : Colors k (V ⊗[ℂ] W) where
  p a := (C.p a).rTensor W
  out a ha x := by
    rw [show C.p a = 0 from LinearMap.ext (C.out a ha)]
    simp
  orth a b x := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show C.p a ∘ₗ C.p b = if a = b then C.p b else 0 by
        exact LinearMap.ext (fun y => by rw [LinearMap.comp_apply, C.orth]; split <;> rfl)]
    split <;> simp

  total x := by
    induction x with
    | add x y hx hy => simp [Finset.sum_add_distrib,hx,hy]
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, ← TensorProduct.sum_tmul, C.total]

lemma tensor_p (a) : (C.tensorRight W).p a = (C.p a).rTensor W := rfl

lemma tensor_sector (a) :
    (C.tensorRight W).sector a =
    LinearMap.range ((C.sector a).subtype.rTensor W) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [tensor_p]
    exact ⟨((C.p a).rangeRestrict.rTensor W) x,
      by unfold sector; rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]; rfl⟩
  · rintro _ ⟨x,rfl⟩
    rw [← fix_iff, tensor_p, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show C.p a ∘ₗ (C.sector a).subtype = _ from LinearMap.ext (fun y => C.fix y.property)]

end Colors
end OAI.AlgebraicGeometry.Langlands.Betti
