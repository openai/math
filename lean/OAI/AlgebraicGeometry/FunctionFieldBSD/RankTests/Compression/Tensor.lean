module

public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tensor subspaces and matrices
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Compress
open PiTensorProduct
open scoped TensorProduct

variable {ι : Type}

section
variable {M N : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
  [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]

lemma dim_tensor [Fintype ι] [∀ i, FiniteDimensional k (M i)] :
    finrank k (⨂[k] i, M i) = ∏ i, finrank k (M i) := by
  classical
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct fun i => Module.finBasis k (M i)),
    Fintype.card_pi]; simp

lemma tensor_inj (f : ∀ i, M i →ₗ[k] N i) (h : ∀ i, Injective (f i)) :
    Injective (map f) := by
  choose g hg using fun i =>
    (f i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (h i))
  have e : map g ∘ₗ map f = LinearMap.id := by rw [← map_comp]; simp only [hg,map_id]
  exact Function.LeftInverse.injective (g := map g) (DFunLike.congr_fun e)
end

variable {R : Type} [CommRing R] [Algebra k R]

def box (s : ι → Submodule k R) : Submodule k (⨂[k] _ : ι, R) :=
  LinearMap.range (map fun i => (s i).subtype)

lemma box_mem {s : ι → Submodule k R} (x : ι → R) (h : ∀ i, x i ∈ s i) :
    tprod k x ∈ box s :=
  ⟨⨂ₜ[k] i, (⟨x i,h i⟩ : s i), map_tprod ..⟩


lemma box_le {s : ι → Submodule k R} {U : Submodule k (⨂[k] _ : ι, R)}
    (h : ∀ x : ι → R, (∀ i, x i ∈ s i) → tprod k x ∈ U) : box s ≤ U := by
  rintro _ ⟨x,rfl⟩
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul,map_tprod]
    exact U.smul_mem _ (h _ fun i => (x i).property)
  | add x y hx hy => rw [map_add]; exact U.add_mem hx hy

variable [Fintype ι]

lemma box_finrank [FiniteDimensional k R] (s : ι → Submodule k R) :
    finrank k (box s) = ∏ i, finrank k (s i) := by
  rw [box, LinearMap.finrank_range_of_inj, dim_tensor]
  exact tensor_inj _ (fun i => (s i).subtype_injective)

section
omit [Fintype ι]

lemma box_mul {s t : ι → Submodule k R} (a : ι → R)
    (maps : ∀ i, ∀ x ∈ s i, a i * x ∈ t i)
    {x} (hx : x ∈ box s) : tprod k a * x ∈ box t := by
  have h : box s ≤ (box t).comap (LinearMap.mulLeft k (tprod k a)) := by
    apply box_le
    intro y hy
    change tprod k a * tprod k y ∈ box t
    rw [tprod_mul_tprod]
    exact box_mem _ (fun i => maps i _ (hy i))
  exact h hx


lemma box_inj {s : ι → Submodule k R} (a : ι → R)
    (inj : ∀ i, ∀ x ∈ s i, a i * x = 0 → x = 0)
    (x) (hx : x ∈ box s) (zero : tprod k a * x = 0) : x = 0 := by
  obtain ⟨y,rfl⟩ := hx
  let f (i) := LinearMap.mulLeft k (a i) ∘ₗ (s i).subtype
  have hf := tensor_inj f (fun i => (injective_iff_map_eq_zero _).mpr
    (fun x h => Subtype.ext (inj i _ x.property h)))
  have eq (z) : tprod k a * map (fun i => (s i).subtype) z = map f z := by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod =>
      rw [map_smul,map_tprod,mul_smul_comm,tprod_mul_tprod,map_smul,map_tprod]
      rfl
    | add _ _ h₁ h₂ => rw [map_add,mul_add,h₁,h₂,map_add]
  rw [eq,← map_zero (map f)] at zero
  rw [hf zero,map_zero]

end

variable {S : Type} [CommRing S] [Algebra k S] (g : MultilinearMap k (fun _ : ι => R) S)
variable {B : Type}

def weave (T : ι → Matrix B B R) : Matrix (ι → B) (ι → B) S :=
  Matrix.of fun a b => g (fun i => T i (a i) (b i))

variable [DecidableEq ι]

lemma weave_mul [Fintype B] (mul : ∀ x y, g x * g y = g (x*y)) (T U : ι → Matrix B B R) :
    weave g T * weave g U = weave g (fun i => T i * U i) := by
  ext a b
  simp only [Matrix.mul_apply,weave,Matrix.of_apply,mul,g.map_sum]
  rfl

omit [DecidableEq ι] in
lemma weave_one [DecidableEq B] (one : g 1 = 1) :
    weave g (fun _ => (1 : Matrix B B R)) = 1 := by
  ext a b
  simp only [weave,Matrix.of_apply,Matrix.one_apply]
  split
  · subst b; simp only [↓reduceIte]; exact one
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact g.map_coord_zero i (ite_eq_right hi)

lemma weave_unit [Fintype B] [DecidableEq B] (one : g 1 = 1)
    (mul : ∀ x y, g x * g y = g (x*y)) (T : ι → Matrix B B R)
    (h : ∀ i, IsUnit (T i)) : IsUnit (weave g T) := by
  let U i : Matrix B B R := ↑(h i).unit⁻¹
  refine ⟨⟨weave g T,weave g U,?_,?_⟩,rfl⟩ <;>
    rw [weave_mul g mul,← weave_one g one] <;> congr 1 <;> funext i <;> simp [U]

end Compress
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
