module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Level

/-!
# Archimedean sectors and real scalar extension

The realification of the algebraic numbers is the ring of locally constant,
i.e. finite-level, complex scalars on archimedean sectors.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped TensorProduct

namespace BSD.ArchSector

open Common Function
/-- Realification of the sector embedding map. -/
@[expose] public def tensor :
    ℝ ⊗[ℚ] AlgebraicClosure ℚ →ₐ[ℝ] LocallyConstant ArchSector ℂ :=
  AlgHom.liftEquiv _ _ _ _ eval

@[simp] public theorem tensor_tmul (r : ℝ) (x : AlgebraicClosure ℚ) :
    tensor (r ⊗ₜ x) = r • eval x :=
  AlgHom.liftEquiv_tmul _ _ _

section Proof

-- Specializations avoid a few expensive typeclass searches.
section
variable {A B : Type*} [Semiring A] [Semiring B] [Algebra ℝ A] [Algebra ℝ B]
private lemma alg_map_zero (f : A →ₐ[ℝ] B) : f 0 = 0 := map_zero f
private lemma alg_map_add (f : A →ₐ[ℝ] B) (x y : A) : f (x + y) = f x + f y := map_add f x y
end

open P2 NumberField Filter

/-- Interpolate at finitely many points. Compare
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.surj_pi_of_separates` (the same-algebra version). -/
private theorem interpolate {A K I : Type*} [CommRing A] [Field K] [Fintype I]
    (f : A →+* (I → K))
    (hconst : ∀ k, ∃ a, ∀ i, f a i = k)
    (hsep : ∀ i j, i ≠ j → ∃ a, f a i ≠ f a j) :
    Surjective f := by
  choose c hc using hconst
  have h (i j : I) : ∃ y, f y i = 1 ∧ (i ≠ j → f y j = 0) := by
    by_cases e : i = j
    · exact ⟨1, by simp, fun h => (h e).elim⟩
    obtain ⟨x, hx⟩ := hsep i j e
    exact ⟨(x - c (f x j)) * c (f x i - f x j)⁻¹,
      by simp [hc, sub_ne_zero.mpr hx], by simp [hc]⟩
  choose g hg hg' using h
  intro v
  refine ⟨∑ i, c (v i) * ∏ j, g i j, ?_⟩
  funext i
  simp only [map_sum, map_mul, map_prod, Finset.sum_apply, Pi.mul_apply, hc, Finset.prod_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [hg]
  intro j _ hji
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (f := fun k => f (g j k) i) (hg' j i hji), mul_zero]

private def tensorAt (F : Level) :
    ℝ ⊗[ℚ] F →ₐ[ℝ] (InfinitePlace F → ℂ) :=
  AlgHom.pi (fun w => AlgHom.liftEquiv _ _ _ _ (restr F (extend w)))

variable {F : Level}

private theorem tensorAt_tmul (r : ℝ) (x : F) (w : InfinitePlace F) :
    tensorAt F (r ⊗ₜ x) w = r • (extend w).emb x :=
  AlgHom.liftEquiv_tmul (restr F (extend w)) r x

private theorem surjAt (hi : iQbar ∈ F.toIntermediateField) :
    Surjective (tensorAt F) := by
  refine interpolate (A := ℝ ⊗[ℚ] F) (K := ℂ) (I := InfinitePlace F) (tensorAt F).toRingHom ?_ ?_
  · intro z
    refine ⟨z.re ⊗ₜ 1 + z.im ⊗ₜ ⟨_, hi⟩, fun w => ?_⟩
    change tensorAt F _ w = z
    rw [alg_map_add, Pi.add_apply, tensorAt_tmul, tensorAt_tmul]
    change z.re • (extend w).emb 1 + z.im • (extend w).emb iQbar = z
    rw [map_one, emb_I, Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  · intro w v hw
    by_contra! h
    apply hw
    refine InfinitePlace.ext _ _ fun x => ?_
    rw [← place_extend w, ← place_extend v, place_apply, place_apply]
    specialize h ((1 : ℝ) ⊗ₜ x)
    change tensorAt F _ _ = tensorAt F _ _ at h
    rw [tensorAt_tmul, tensorAt_tmul, one_smul, one_smul] at h
    rw [h]

private theorem injAt (hi : iQbar ∈ F.toIntermediateField) :
    Injective (tensorAt F) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (tensorAt F).toLinearMap) ?_).mpr (surjAt hi)
  rw [Module.finrank_baseChange, Module.finrank_pi_fintype, ← InfinitePlace.sum_mult_eq]
  simp

private def inc (F : Level) :
    ℝ ⊗[ℚ] F →ₐ[ℝ] ℝ ⊗[ℚ] Qbar :=
  Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) F.toIntermediateField.val

private theorem inc_tmul (r : ℝ) (x : F) :
    inc F (r ⊗ₜ x) = r ⊗ₜ (x : Qbar) :=
  Algebra.TensorProduct.map_tmul (AlgHom.id ℝ ℝ) F.toIntermediateField.val r x

private theorem inc_eval (hi : iQbar ∈ F.toIntermediateField)
    (x : ℝ ⊗[ℚ] F) (γ : ArchSector) :
    tensor (inc F x) γ = tensorAt F x (place F γ) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ ih ih' =>
    rw [alg_map_add, alg_map_add, alg_map_add, Pi.add_apply, LocallyConstant.add_apply, ih, ih']
  | tmul r x =>
    rw [inc_tmul, tensor_tmul, LocallyConstant.smul_apply, eval_apply, tensorAt_tmul,
      emb_eq_of_place hi (place_extend (place F γ)) x.property]

private theorem inc_surj (x : ℝ ⊗[ℚ] Qbar) :
    ∀ᶠ F in atTop, ∃ y, inc F y = x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ ih ih' =>
    filter_upwards [ih, ih'] with F ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [alg_map_add, hx, hy]⟩
  | tmul r x =>
    filter_upwards [eventually_mem x] with F h
    exact ⟨r ⊗ₜ ⟨x, h⟩, inc_tmul r ⟨x, h⟩⟩

public theorem tensor_injective : Injective tensor := by
  refine (injective_iff_map_eq_zero tensor).mpr ?_
  intro x hx
  obtain ⟨F, hi, y, rfl⟩ := ((eventually_mem iQbar).and (inc_surj x)).exists
  have : y = 0 := by
    apply injAt hi
    rw [alg_map_zero]
    funext w
    rw [← place_extend w, ← inc_eval hi, hx]
    rfl
  rw [this, alg_map_zero]

public theorem tensor_surjective : Surjective tensor := by
  intro f
  obtain ⟨F, hi, hf⟩ := ((eventually_mem iQbar).and (eventually_factors f)).exists
  obtain ⟨x, hx⟩ := surjAt hi (fun w => f (extend w))
  refine ⟨inc F x, LocallyConstant.ext fun γ => ?_⟩
  rw [inc_eval hi, hx]
  exact hf _ _ (place_extend _)

end Proof

/-- Realification of the sector embedding map as an algebra isomorphism. -/
@[expose] public def tensorEquiv :
    ℝ ⊗[ℚ] AlgebraicClosure ℚ ≃ₐ[ℝ] LocallyConstant ArchSector ℂ :=
  AlgEquiv.ofBijective tensor ⟨tensor_injective, tensor_surjective⟩

@[simp] public theorem tensorEquiv_apply (x) : tensorEquiv x = tensor x := rfl

end BSD.ArchSector


namespace BSD.ArchSector

local notation "Ω" => AlgebraicClosure ℚ

/-- Induction expressing that `eval` spans. -/
@[elab_as_elim] public lemma eval_induction {P : LocallyConstant ArchSector ℂ → Prop}
    (eval : ∀ x, P (eval x)) (smul : ∀ (r : ℝ) f, P f → P (r • f))
    (add : ∀ f g, P f → P g → P (f + g)) (f) : P f := by
  obtain ⟨t, rfl⟩ := tensor_surjective f
  induction t using _root_.TensorProduct.inductionOn with
  | tmul => rw [tensor_tmul]; exact smul _ _ (eval _)
  | add u v h k => rw [map_add]; exact add _ _ h k

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℚ R]
  (f : Ω →ₙₐ[ℚ] R)

private theorem exists_extend :
    ∃ g : LocallyConstant ArchSector ℂ →ₙₐ[ℝ] R, ∀ x, g (eval x) = f x := by
  let l : Ω →ₗ[ℚ] R := { toFun := f, map_add' := map_add f, map_smul' := map_smul f }
  let g := (l.liftBaseChange ℝ).comp tensorEquiv.symm.toLinearMap
  have hg x : g (eval x) = f x := by
    change l.liftBaseChange ℝ (tensorEquiv.symm (eval x)) = _
    have : tensorEquiv (1 ⊗ₜ x) = eval x := by rw [tensorEquiv_apply, tensor_tmul, one_smul]
    rw [← this, AlgEquiv.symm_apply_apply, LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  refine ⟨{ toFun := g
            map_zero' := map_zero _
            map_add' := map_add _
            map_smul' := map_smul _
            map_mul' := ?_ }, hg⟩
  intro u v
  induction u using eval_induction with
  | add _ _ h k => rw [add_mul, map_add, h, k, map_add, add_mul]
  | smul _ _ h => rw [smul_mul_assoc, map_smul, h, map_smul, smul_mul_assoc]
  | eval x =>
    induction v using eval_induction with
    | add _ _ h k => rw [mul_add, map_add, h, k, map_add, mul_add]
    | smul _ _ h => rw [mul_smul_comm, map_smul, h, map_smul, mul_smul_comm]
    | eval y => rw [← map_mul, hg, hg, hg, map_mul]

/-- Extend an action of the algebraic numbers to a real-linear
action of sector complex scalars. Works for non-unital actions (corner convention). -/
public def extendAction : LocallyConstant ArchSector ℂ →ₙₐ[ℝ] R :=
  (exists_extend f).choose

@[simp] public lemma extendAction_eval (x) : extendAction f (eval x) = f x :=
  (exists_extend f).choose_spec x

end BSD.ArchSector

end OAI.NumberTheory.BirchSwinnertonDyer
