module

public import OAI.NumberTheory.BSD.AG.QC.BC
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.FiveLemma
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Base change and exactness

Some tools for diagrams comparing complexes under base change. Vertical
maps are semilinear to minimize instance issues.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.BC
open Function TensorProduct

variable {R S M N P M' N' P' : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P']
  [Module R M] [Module R N] [Module R P]
  [Module S M'] [Module S N'] [Module S P']

section

variable [Algebra R S]

/-- The linear map on the tensor product induced by a semilinear map.
No scalar tower module structure on the target required. -/
def inflate (a : M →ₛₗ[algebraMap R S] M') : S ⊗[R] M →ₗ[S] M' :=
  letI := Module.compHom M' (algebraMap R S)
  haveI : IsScalarTower R S M' := ⟨fun _ _ _ ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  (linearize a).liftBaseChange S

@[simp]
theorem inflate_tmul (a : M →ₛₗ[algebraMap R S] M') (s : S) (x : M) :
    inflate a (s ⊗ₜ[R] x) = s • a x := by simp [inflate]

variable {a : M →ₛₗ[algebraMap R S] M'} {b : N →ₛₗ[algebraMap R S] N'}
  {c : P →ₛₗ[algebraMap R S] P'}

theorem iff_inflate : BC a ↔ Bijective (inflate a) := by
  have h := (semilin_iff (S := S) (TensorProduct.mk R S M 1)).mpr
    (TensorProduct.isBaseChange _ _ _)
  exact (h.comp_iff_of (inflate a) a (fun _ ↦ rfl) (by simp)).trans (linear_iff _)

theorem bijective_inflate (h : BC a) : Bijective (inflate a) := iff_inflate.mp h

def isoTensor (h : BC a) : S ⊗[R] M ≃ₗ[S] M' :=
  LinearEquiv.ofBijective _ h.bijective_inflate

@[simp]
theorem isoTensor_apply (h : BC a) (x : S ⊗[R] M) :
    h.isoTensor x = inflate a x := rfl

variable (f : M →ₗ[R] N) (g : N →ₗ[R] P) (f' : M' →ₗ[S] N') (g' : N' →ₗ[S] P')

theorem inflate_natural (hf : ∀ x, b (f x) = f' (a x)) :
    f' ∘ₗ inflate a = inflate b ∘ₗ f.baseChange S := by
  apply LinearMap.ext
  intro x
  induction x with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | tmul _ _ => simp [hf]

theorem exact_iff_baseChange (ha : BC a) (hb : BC b) (hc : BC c)
    (hf : ∀ x, b (f x) = f' (a x)) (hg : ∀ x, c (g x) = g' (b x)) :
    Exact f' g' ↔ Exact (f.baseChange S) (g.baseChange S) :=
  Exact.iff_of_ladder_linearEquiv (e₁ := ha.isoTensor) (e₂ := hb.isoTensor) (e₃ := hc.isoTensor)
    (inflate_natural _ _ hf) (inflate_natural _ _ hg)

theorem ker (hb : BC b) (hc : BC c)
    (hf : ∀ x, b (f x) = f' (a x)) (hg : ∀ x, c (g x) = g' (b x))
    (he : Exact (f.baseChange S) (g.baseChange S)) (hi : Injective (f.baseChange S))
    (he' : Exact f' g') (hi' : Injective f') : BC a :=
  iff_inflate.mpr <| LinearMap.bijective_of_bijective_of_injective_of_left_exact _ _ _ _ _ _ _
    (inflate_natural _ _ hf) (inflate_natural _ _ hg)
    he he' hb.bijective_inflate hc.bijective_inflate.1 hi hi'

end

variable {σ : R →+* S} {a : M →ₛₗ[σ] M'} {b : N →ₛₗ[σ] N'} {c : P →ₛₗ[σ] P'}

theorem coker (f : M →ₗ[R] N) (g : N →ₗ[R] P) (f' : M' →ₗ[S] N') (g' : N' →ₗ[S] P')
    (ha : BC a) (hb : BC b)
    (hf : ∀ x, b (f x) = f' (a x)) (hg : ∀ x, c (g x) = g' (b x))
    (he : Exact f g) (hs : Surjective g) (he' : Exact f' g') (hs' : Surjective g') : BC c := by
  let := σ.toAlgebra
  refine (iff_inflate (a := c)).mpr <|
    LinearMap.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _ _ _ _
      (inflate_natural _ _ hf) (inflate_natural _ _ hg) ?_ he'
      ha.bijective_inflate.2 hb.bijective_inflate (LinearMap.baseChange_surjective S hs) hs'
  rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
  exact lTensor_exact S he hs

theorem subsingleton (h : BC a) (hM : Subsingleton M) : Subsingleton M' := by
  let := σ.toAlgebra
  exact h.bijective_inflate.2.subsingleton

theorem of_subsingleton (h : Subsingleton M) (h' : Subsingleton M') : BC a := by
  let := σ.toAlgebra
  exact (iff_inflate (a := a)).mpr ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0,h'.elim _ _⟩⟩

theorem finite (h : BC a) (hM : Module.Finite R M) : Module.Finite S M' := by
  let := σ.toAlgebra
  exact Module.Finite.equiv h.isoTensor

theorem projective (h : BC a) (hM : Module.Projective R M) : Module.Projective S M' := by
  let := σ.toAlgebra
  exact Module.Projective.of_equiv h.isoTensor

theorem transfer (ha : BC a)
    (f : M →ₗ[R] N) (f' : M' →ₗ[S] N')
    (hf : Bijective f) (hf' : Bijective f')
    (comm : ∀ x, b (f x) = f' (a x)) : BC b :=
  (((linear_iff _).mpr hf).comp_iff_of b (f'.comp a) (fun _ ↦ rfl) comm).mp
    (((linear_iff _).mpr hf').comp ha)

theorem transfer_iff (f : M →ₗ[R] N) (f' : M' →ₗ[S] N')
    (hf : Bijective f) (hf' : Bijective f')
    (comm : ∀ x, b (f x) = f' (a x)) : BC a ↔ BC b := by
  refine ⟨fun h ↦ transfer h f f' hf hf' comm, fun h ↦ ?_⟩
  let e := LinearEquiv.ofBijective f hf
  let e' := LinearEquiv.ofBijective f' hf'
  refine h.transfer e.symm e'.symm e.symm.bijective e'.symm.bijective (fun x ↦ ?_)
  exact e'.eq_symm_apply.mpr ((comm _).symm.trans (congrArg b (e.apply_symm_apply x)))

/-- Retracts of base change diagrams are base change diagrams. -/
theorem retract (hb : BC b) (i : M →ₗ[R] N) (r : N →ₗ[R] M)
    (i' : M' →ₗ[S] N') (r' : N' →ₗ[S] M')
    (hr : LeftInverse r i) (hr' : LeftInverse r' i')
    (hi : ∀ x, b (i x) = i' (a x)) (hc : ∀ x, a (r x) = r' (b x)) :
    BC a := by
  intro Q _ _ f
  obtain ⟨g,hg,hu⟩ := hb.lift_unique (f.comp r)
  refine ⟨g.comp i',fun x ↦ ?_,fun g' hg' ↦ ?_⟩
  · rw [LinearMap.comp_apply, ← hi, hg, LinearMap.comp_apply, hr]
  · have e := hu (g'.comp r') (fun x ↦ by rw [LinearMap.comp_apply, ← hc]; exact hg' _)
    ext x
    rw [← e, LinearMap.comp_apply, LinearMap.comp_apply, hr']

end OAI.NumberTheory.BSD.AG.BC
