module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageCocycle
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Horizontal frames for flat matrix cocycles

Generalizes `OAI.NumberTheory.Transcendence.FF.mul_section` to matrices. After flat base
extension the equations for horizontal vectors admit a solution matrix:
the transition matrix itself. By exactness the space of horizontal
vectors thus spans, and by multilinearity admits frames locally.
-/

namespace OAI.NumberTheory.Transcendence.FF

open scoped TensorProduct
open Matrix

variable {R B i : Type*} [CommRing R] [CommRing B] [Algebra R B]
variable [Fintype i] [DecidableEq i]

noncomputable section

omit [DecidableEq i] in
private def d (G : Matrix i i (B ⊗[R] B)) :
    (i → B) →ₗ[R] (i → (B ⊗[R] B)) where
  toFun v := l ∘ v - G *ᵥ (r ∘ v)
  map_add' v w := by ext; simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]; abel
  map_smul' t v := by ext; simp [mulVec, dotProduct, smul_sub, Finset.smul_sum]

local notation "P" => TensorProduct.piLeft R B

private lemma P_tmul {C : Type*} [AddCommGroup C] [Module R C]
    (v : i → C) (b : B) (j : i) :
    P (fun _ : i => C) (v ⊗ₜ b) j = v j ⊗ₜ b := rfl

variable (G : Matrix i i (B ⊗[R] B))

private lemma d_tensor (t : (i → B) ⊗[R] B) (k : i) :
    P (fun _ : i => (B ⊗[R] B)) ((d G).rTensor B t) k =
      p13 (P _ t k) - ∑ j, p12 (G k j) * p23 (P _ t j) := by
  induction t with
  | add _ _ h h' =>
    simp only [map_add, Pi.add_apply, h, h', mul_add, Finset.sum_add_distrib]
    abel
  | tmul v b =>
    simp only [LinearMap.rTensor_tmul, P_tmul]
    change (l (v k) - ∑ j, G k j * r (v j)) ⊗ₜ b = _
    simp [p13, p12, p23, TensorProduct.sub_tmul, TensorProduct.sum_tmul]

private lemma col_span [Module.Flat R B]
    (cocycle : G.map p12 * G.map p23 = G.map p13)
    (j : i) :
    (G.map (Algebra.TensorProduct.lmul'' R)).col j ∈
      Submodule.span B (LinearMap.ker (d G) : Set (i → B)) := by
  obtain ⟨t,e⟩ := (P (fun _ : i => B)).surjective (G.col j)
  have h : (d G).rTensor B t = 0 := by
    apply (P _).injective
    ext k
    rw [map_zero, Pi.zero_apply, d_tensor, e, sub_eq_zero]
    exact congrArg (fun M => M k j) cocycle.symm
  have hex : Function.Exact (LinearMap.ker (d G)).subtype (d G) := by intro v; simp
  obtain ⟨x,rfl⟩ := (Module.Flat.rTensor_exact B hex t).mp h
  rw [col_map, ← e]
  clear e h
  induction x with
  | add _ _ h h' =>
    rw [map_add, map_add]
    convert Submodule.add_mem _ h h' using 1
    exact funext fun _ => map_add _ _ _
  | tmul v b =>
    rw [LinearMap.rTensor_tmul]
    convert Submodule.smul_mem _ b (Submodule.subset_span v.property) using 1
    ext k; rw [Function.comp_apply, P_tmul]
    exact mul_comm _ _

lemma det_span {S : Set (i → B)} {I : Ideal B}
    (h : ∀ M : Matrix i i B, (∀ j, M.col j ∈ S) → M.det ∈ I)
    (M : Matrix i i B) (span : ∀ j, M.col j ∈ Submodule.span B S) :
    M.det ∈ I := by
  suffices ∀ t : Finset i, (∀ j ∉ t, M.col j ∈ S) → M.det ∈ I from this .univ (by simp)
  intro t
  induction t using Finset.induction_on generalizing M with
  | empty => simpa using h M
  | @insert j t _ ih =>
    intro ht
    rw [← updateCol_eq_self M j]
    refine Submodule.span_induction (p := fun x _ => (M.updateCol j x).det ∈ I) ?_ ?_ ?_ ?_ (span j)
    · intro x hx
      apply ih
      · intro k
        obtain rfl|ne := eq_or_ne k j
        · rw [show (M.updateCol k x).col k = x from funext fun _ => updateCol_self]
          exact Submodule.subset_span hx
        convert span k using 1
        exact funext fun _ => updateCol_ne ne
      · intro k hk
        obtain rfl|ne := eq_or_ne k j
        · convert hx using 1; exact funext fun _ => updateCol_self
        convert ht k (by simp [ne,hk]) using 1
        exact funext fun _ => updateCol_ne ne
    · rw [det_eq_zero_of_column_eq_zero j (by simp)]; exact I.zero_mem
    · intro _ _ _ _ a b; rw [det_updateCol_add]; exact I.add_mem a b
    · intro _ _ _ a; rw [det_updateCol_smul]; exact I.mul_mem_left _ a

public lemma matrix_section [Module.Flat R B] (unit : IsUnit G)
    (cocycle : G.map p12 * G.map p23 = G.map p13)
    {I : Ideal B} (hi : I ≠ ⊤) :
    ∃ M : Matrix i i B, M.det ∉ I ∧ M.map l = G * M.map r := by
  by_contra! hn
  apply hi
  apply Ideal.eq_top_of_isUnit_mem _ _ (unit.map detMonoidHom |>.map (Algebra.TensorProduct.lmul'' R))
  change (Algebra.TensorProduct.lmul'' R) G.det ∈ I
  rw [AlgHom.map_det]
  refine det_span ?_ _ (col_span G cocycle)
  intro M h
  by_contra hm
  apply hn M hm
  ext k j
  exact congrFun (sub_eq_zero.mp (show d G (M.col j) = 0 from h j)) k

end

end OAI.NumberTheory.Transcendence.FF
