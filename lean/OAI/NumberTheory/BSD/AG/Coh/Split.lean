module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Splitting criterion

Elementary algebra for cohomology and base change. For a complex of
finite projectives, vanishing of a single cohomology at every closed fiber
gives a contracting homotopy at that spot. We prove this over arbitrary
rings, by a Nakayama argument.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.Splitting
open Function TensorProduct

variable {A : Type*} [CommRing A]
  {M N P : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

/-- A contracting homotopy at a single spot. -/
def Contracts (f : M →ₗ[A] N) (g : N →ₗ[A] P) : Prop :=
  ∃ (u : N →ₗ[A] M) (v : P →ₗ[A] N), f ∘ₗ u + v ∘ₗ g = LinearMap.id

variable {f : M →ₗ[A] N} {g : N →ₗ[A] P}

theorem Contracts.exact (h : Contracts f g) (h₀ : g ∘ₗ f = 0) :
    Function.Exact f g := by
  obtain ⟨u,v,hu⟩ := h
  intro x
  constructor
  · intro hx
    exact ⟨u x, by simpa [hx] using LinearMap.congr_fun hu x⟩
  · rintro ⟨y, rfl⟩; exact LinearMap.congr_fun h₀ y

theorem Contracts.baseChange (h : Contracts f g) (B : Type*) [CommRing B] [Algebra A B] :
    Contracts (f.baseChange B) (g.baseChange B) := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨u.baseChange B, v.baseChange B, ?_⟩
  rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_add, h, LinearMap.baseChange_id]

theorem contracts_field {K : Type*} [Field K] [Module K M] [Module K N] [Module K P]
    {f : M →ₗ[K] N} {g : N →ₗ[K] P} (h : Function.Exact f g) : Contracts f g := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g.rangeRestrict .id
    g.surjective_rangeRestrict
  obtain ⟨t, ht⟩ := g.range.subtype.exists_leftInverse_of_injective g.range.ker_subtype
  let v := s ∘ₗ t
  have hv (x : N) : g (v (g x)) = g x := by
    have ht' : t (g x) = g.rangeRestrict x := LinearMap.congr_fun ht (g.rangeRestrict x)
    rw [show v (g x) = s (t (g x)) from rfl, ht']
    exact congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict x))
  let e : N →ₗ[K] f.range := (LinearMap.id - v ∘ₗ g).codRestrict _ fun x ↦
    (h _).mp (by simp [hv])
  obtain ⟨u, hu⟩ := Module.projective_lifting_property f.rangeRestrict e
    f.surjective_rangeRestrict
  exact ⟨u,v,LinearMap.ext fun x ↦ eq_sub_iff_add_eq.mp
    (congrArg Subtype.val (LinearMap.congr_fun hu x))⟩

private def ho (f : M →ₗ[A] N) (g : N →ₗ[A] P) : Submodule A (Module.End A N) where
  carrier := { y | ∃ (u : N →ₗ[A] M) (v : P →ₗ[A] N), f ∘ₗ u + v ∘ₗ g = y }
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨u,v,rfl⟩ ⟨u',v',rfl⟩
    exact ⟨u+u',v+v',by rw [LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm]⟩
  smul_mem' := by
    rintro a _ ⟨u,v,rfl⟩
    exact ⟨a • u,a • v,by rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_add]⟩

private theorem ho_mul (h₀ : g ∘ₗ f = 0) {x y : Module.End A N}
    (hx : x ∈ ho f g) (hy : y ∈ ho f g) : x * y ∈ ho f g := by
  obtain ⟨u,v,rfl⟩ := hx
  obtain ⟨u',v',rfl⟩ := hy
  refine ⟨u ∘ₗ (f ∘ₗ u' + v' ∘ₗ g), (v ∘ₗ g) ∘ₗ v', LinearMap.ext fun z ↦ ?_⟩
  have : g (f (u' z)) = 0 := LinearMap.congr_fun h₀ (u' z)
  simp [this]

open Polynomial

private theorem annih [Module.Finite A N] (I : Ideal A) (y : Module.End A N)
    (hy : ∀ x, x - y x ∈ I • (⊤ : Submodule A N)) :
    ∃ p : A[X], constantCoeff p - 1 ∈ I ∧ aeval y p = 0 := by
  let J : Ideal A[X] := I.comap constantCoeff
  let T : Submodule A[X] (Module.AEval' y) := ⊤
  let e := Module.AEval.of A N y
  have hT : T ≤ J • T := by
    rintro t -
    obtain ⟨x,rfl⟩ := e.surjective t
    have herr : ∀ z ∈ I • (⊤ : Submodule A N), e z ∈ J • T := by
      intro z hz
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro r hr x _
        rw [map_smul, ← Module.AEval.C_smul]
        exact Submodule.smul_mem_smul (show C r ∈ J by simpa [J]) Submodule.mem_top
      · intro x y hx hy
        rw [map_add]
        exact add_mem hx hy
    have := herr _ (hy x)
    rw [map_sub] at this
    apply (Submodule.sub_mem_iff_left _ ?_).mp this
    rw [show e (y x) = (X : A[X]) • e x from (Module.AEval.X_smul_of _ _).symm]
    exact Submodule.smul_mem_smul (show X ∈ J by simp [J]) Submodule.mem_top
  obtain ⟨p,hp,h⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J T
    Module.Finite.fg_top hT
  exact ⟨p, by simpa [J] using hp, LinearMap.ext fun x ↦ h (e x) Submodule.mem_top⟩

private theorem ho_poly (h₀ : g ∘ₗ f = 0) {y : Module.End A N} (hy : y ∈ ho f g)
    (p : A[X]) : constantCoeff p • 1 - aeval y p ∈ ho f g := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_smul, add_sub_add_comm]
    exact add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    cases n with
    | zero => simp [Algebra.algebraMap_eq_smul_one]
    | succ n =>
      have hpow : y ^ (n+1) ∈ ho f g := by
        induction n with
        | zero => simpa
        | succ n ih => rw [pow_succ]; exact ho_mul h₀ ih hy
      simpa [← Algebra.smul_def] using (ho f g).neg_mem ((ho f g).smul_mem a hpow)

private theorem quo_surj (I : Ideal A) :
    Surjective (TensorProduct.mk A (A ⧸ I) M 1) := by
  intro y
  obtain ⟨x,hx⟩ := Submodule.mkQ_surjective _ (quotTensorEquivQuotSMul M I y)
  exact ⟨x, (quotTensorEquivQuotSMul M I).injective
    ((quotTensorEquivQuotSMul_mk_one_tmul I x).trans hx)⟩

section
variable [Module.Projective A N] [Module.Projective A P] [Module.Finite A N]

/-- If exact on one closed fiber, the complex has a contracting homotopy
up to a scalar invertible near the point. -/
theorem near (h₀ : g ∘ₗ f = 0) (I : Ideal A) [I.IsMaximal]
    (h : Function.Exact (f.baseChange (A ⧸ I)) (g.baseChange (A ⧸ I))) :
    ∃ r : A, r - 1 ∈ I ∧
      ∃ (u : N →ₗ[A] M) (v : P →ₗ[A] N), f ∘ₗ u + v ∘ₗ g = r • LinearMap.id := by
  let := Ideal.Quotient.field I
  obtain ⟨u',v',h'⟩ := contracts_field h
  obtain ⟨u, hu⟩ := Module.projective_lifting_property _
    ((u'.restrictScalars A) ∘ₗ TensorProduct.mk _ _ _ 1) (quo_surj I)
  obtain ⟨v, hv⟩ := Module.projective_lifting_property _
    ((v'.restrictScalars A) ∘ₗ TensorProduct.mk _ _ _ 1) (quo_surj I)
  let y : Module.End A N := f ∘ₗ u + v ∘ₗ g
  have hy : ∀ x, x - y x ∈ I • (⊤ : Submodule A N) := by
    intro x
    have hu' : (1 : A ⧸ I) ⊗ₜ[A] u x = u' (1 ⊗ₜ[A] x) :=
      LinearMap.congr_fun hu x
    have hv' : (1 : A ⧸ I) ⊗ₜ[A] v (g x) = v' (1 ⊗ₜ[A] g x) :=
      LinearMap.congr_fun hv (g x)
    have hq : (1 : A ⧸ I) ⊗ₜ[A] (x - y x) = 0 := by
      change _ ⊗ₜ[A] (x - (f (u x) + v (g x))) = 0
      rw [tmul_sub, tmul_add, sub_eq_zero, hv',
        ← LinearMap.baseChange_tmul, hu', ← LinearMap.baseChange_tmul]
      exact (LinearMap.congr_fun h' _).symm
    apply (Submodule.Quotient.mk_eq_zero _).mp
    rw [← quotTensorEquivQuotSMul_mk_one_tmul, hq, map_zero]
  obtain ⟨p,hp,hpy⟩ := annih I y hy
  have hmem := ho_poly h₀ (y := y) ⟨u,v,rfl⟩ p
  rw [hpy, sub_zero] at hmem
  exact ⟨_,hp,hmem⟩

/-- Splitting criterion by testing closed fibers. -/
theorem of_fibers (h₀ : g ∘ₗ f = 0)
    (h : ∀ I : Ideal A, I.IsMaximal →
      Function.Exact (f.baseChange (A ⧸ I)) (g.baseChange (A ⧸ I))) :
    Contracts f g := by
  let J : Ideal A := (ho f g).comap (LinearMap.toSpanSingleton A _ 1)
  have hJ : J = ⊤ := by
    by_contra hn
    obtain ⟨I,hI,hJI⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨r,hr,h⟩ := near h₀ I (h I hI)
    have hr' : r ∈ I := hJI h
    exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr ((I.sub_mem_iff_right hr').mp hr))
  have hone : (1 : A) • 1 ∈ ho f g := show 1 ∈ J by simp [hJ]
  rw [one_smul] at hone
  exact hone

end

variable {L : Type*} [AddCommGroup L] [Module A L]

/-- The kernel before a contractible spot is split. -/
theorem Contracts.before (h : Contracts f g) (h₀ : g ∘ₗ f = 0)
    {i : L →ₗ[A] M} (hi : Injective i) (he : Function.Exact i f) :
    (∃ r : M →ₗ[A] L, LinearMap.comp r i = .id) ∧ Contracts i f := by
  obtain ⟨u,v,h⟩ := h
  let e : M →ₗ[A] i.range := (LinearMap.id - u ∘ₗ f).codRestrict _ fun x ↦ by
    have hfx : g (f x) = 0 := LinearMap.congr_fun h₀ x
    have hx : f (u (f x)) = f x := by simpa [hfx] using LinearMap.congr_fun h (f x)
    exact (he _).mp (by simp [hx])
  let j := LinearEquiv.ofInjective i hi
  let r := j.symm.toLinearMap ∘ₗ e
  have hr (x : M) : i (r x) = x - u (f x) := congrArg Subtype.val (j.apply_symm_apply (e x))
  exact ⟨⟨r, LinearMap.ext fun x ↦ hi (by simp [hr, he.apply_apply_eq_zero])⟩,
    r, u, LinearMap.ext fun x ↦ eq_sub_iff_add_eq.mp (hr x)⟩

/-- The cokernel after a contractible spot is split. -/
theorem Contracts.after (h : Contracts f g) (h₀ : g ∘ₗ f = 0)
    {π : P →ₗ[A] L} (hp : Surjective π) (he : Function.Exact g π) :
    (∃ s : L →ₗ[A] P, π.comp s = LinearMap.id) ∧ Contracts g π := by
  obtain ⟨u,v,h⟩ := h
  let e := π.ker.liftQ (LinearMap.id - g ∘ₗ v) (by
    intro x hx
    obtain ⟨y,rfl⟩ := (he x).mp hx
    have hfy : g (f (u y)) = 0 := LinearMap.congr_fun h₀ (u y)
    have hy : g (v (g y)) = g y := by
      simpa [hfy] using congrArg g (LinearMap.congr_fun h y)
    exact sub_eq_zero.mpr hy.symm)
  let s := e ∘ₗ (π.quotKerEquivOfSurjective hp).symm.toLinearMap
  have hs (x : P) : s (π x) = x - g (v x) := by
    rw [show s (π x) = e ((π.quotKerEquivOfSurjective hp).symm (π x)) from rfl,
      LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨⟨s, LinearMap.ext fun x ↦ ?_⟩, v,s,LinearMap.ext fun x ↦ by simp [hs]⟩
  obtain ⟨x,rfl⟩ := hp x
  simp [hs, he.apply_apply_eq_zero]

end OAI.NumberTheory.BSD.AG.Splitting
