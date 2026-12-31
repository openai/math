module

public import OAI.NumberTheory.Langlands.FRep.Action
public import OAI.NumberTheory.Langlands.FRepMatrix
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Linear

/-!
# Coordinates on period tensors over the base field

Immediate translation of admissibility into matrix terms, in
the case of no extra coefficients.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open Matrix Module
open scoped TensorProduct

variable {k G A i : Type} [Field k] [Group G] [CommRing A] [Algebra k A]

namespace Coords

open NumberTheory.Langlands

variable (X : FRep k G) [Fintype i] (b : Basis i k X)

variable (A) in
/-- Coordinates on period tensors. -/
def pt : PT k k X A ≃ₗ[k] (i → A) :=
  ((b.baseChange (k ⊗[k] A)).equivFun.restrictScalars k).trans
    (LinearEquiv.piCongrRight fun _ => (Algebra.TensorProduct.lid k A).toLinearEquiv)

theorem pt_apply (x : PT k k X A) (j) :
    pt A X b x j = (Algebra.TensorProduct.lid k A)
      ((b.baseChange (k ⊗[k] A)).equivFun x j) := rfl

theorem pt_smul (a : k ⊗[k] A) (x : PT k k X A) :
    pt A X b (a • x) = (Algebra.TensorProduct.lid k A a) • pt A X b x := by
  funext
  rw [pt_apply, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  rfl

theorem pt_tmul (x : X) (a : A) :
    pt A X b (PT.tmul k k x a) = a • (algebraMap k A ∘ b.equivFun x) := by
  funext j
  rw [pt_apply, Basis.equivFun_apply]
  change Algebra.TensorProduct.lid k A (((b.baseChange _).repr (((1 : k) ⊗ₜ[k] a) ⊗ₜ[k] x)) j) = _
  rw [Basis.baseChange_repr_tmul, map_smul, Algebra.TensorProduct.lid_tmul, one_smul,
    Algebra.smul_def, mul_comm]
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, Basis.equivFun_apply]

variable [DecidableEq i]

variable (A) in
/-- Matrices acting on periods, to be combined with scalar action. -/
def mat (g : G) : Matrix i i A :=
  (X.toMatrix b g).map (algebraMap k A)

theorem mat_mul (g) (x : X) :
    mat A X b g *ᵥ (algebraMap k A ∘ b.equivFun x) =
      algebraMap k A ∘ b.equivFun (X.ρ g x) := by
  rw [← X.mulVec_toMatrix]
  funext
  rw [Function.comp_apply, RingHom.map_mulVec]
  rfl

variable (ρ : Representation k G A)

theorem pt_diag (g) (σ : A →+* A) (hσ : ∀ x, ρ g x = σ x) (x : PT k k X A) :
    pt A X b (X.diag ρ g x) = mat A X b g *ᵥ (σ ∘ pt A X b x) := by
  induction x using PT.induction_on with
  | zero =>
    rw [map_zero, map_zero, show σ ∘ (0 : i → A) = 0 from funext fun _ => map_zero σ, mulVec_zero]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy, ← mulVec_add]
    congr 1
    exact funext fun _ => (map_add σ _ _).symm
  | tmul x a =>
    rw [FRep.diag_tmul, pt_tmul, pt_tmul, ← mat_mul, ← mulVec_smul]
    congr 1
    funext j
    rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, mul_comm,
      ← Algebra.smul_def, ← map_smul, hσ, Algebra.smul_def, mul_comm]
    rfl

variable (σ : G → (A →+* A)) (hσ : ∀ g x, ρ g x = σ g x)

include hσ in
theorem invariant_iff (x : PT k k X A) :
    x ∈ X.periods ρ ↔ ∀ g, mat A X b g *ᵥ (σ g ∘ pt A X b x) = pt A X b x := by
  rw [FRep.mem_periods]
  exact forall_congr' fun g => by rw [← pt_diag X b ρ g (σ g) (hσ g), EmbeddingLike.apply_eq_iff_eq]

include hσ in
/-- Admissibility iff invariant vectors span. -/
theorem adm_iff :
    X.Admissible ρ ↔
      Submodule.span A {x | ∀ g, mat A X b g *ᵥ (σ g ∘ x) = x} = ⊤ := by
  let V := Submodule.span (k ⊗[k] A) (X.periods ρ : Set (PT k k X A))
  let W := Submodule.span A {x | ∀ g, mat A X b g *ᵥ (σ g ∘ x) = x}
  let f := pt A X b
  change V = ⊤ ↔ W = ⊤
  constructor
  · intro h
    refine top_unique fun y hy => ?_
    clear hy
    obtain ⟨x,rfl⟩ := f.surjective y
    have hx : x ∈ V := h.ge trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ((invariant_iff X b ρ σ hσ x).mp hx)
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul a x _ hx =>
      unfold f
      rw [pt_smul]
      exact W.smul_mem _ hx
  · intro h
    refine top_unique fun y hy => ?_
    clear hy
    obtain ⟨x,rfl⟩ := f.symm.surjective y
    have hx : x ∈ W := h.ge trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      refine Submodule.subset_span ((invariant_iff X b ρ σ hσ _).mpr ?_)
      rw [f.apply_symm_apply]; exact hx
    | zero => rw [map_zero]; exact V.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul a x _ hx =>
      obtain ⟨a,rfl⟩ := (Algebra.TensorProduct.lid k A).surjective a
      convert V.smul_mem a hx using 1
      apply f.injective
      unfold f
      rw [pt_smul, f.apply_symm_apply, f.apply_symm_apply]

include hσ in
theorem adm_cols {j : Type} [Fintype j] {M : Matrix i j A} {N : Matrix j i A}
    (hu : M * N = 1) (hm : ∀ g, mat A X b g * M.map (σ g) = M) :
    X.Admissible ρ := by
  apply (adm_iff X b ρ σ hσ).mpr
  have hs : ⊤ ≤ LinearMap.range M.mulVecLin := by
    intro x _
    exact ⟨N *ᵥ x, by rw [mulVecLin_apply, mulVec_mulVec, hu, one_mulVec]⟩
  rw [range_mulVecLin] at hs
  refine top_unique (hs.trans (Submodule.span_mono ?_))
  rintro _ ⟨r,rfl⟩ g
  exact congrArg (fun m => m.col r) (hm g)

end Coords
end OAI.ArithmeticGeometry.Langlands.PeriodRR
