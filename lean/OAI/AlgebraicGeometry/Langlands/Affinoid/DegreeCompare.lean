module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Degree

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Comparing degrees over an integral base

For a jointly injective family `B → C_i` of module maps between finite projective
modules of constant degrees over a domain, bound the degree of B by sum.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open scoped TensorProduct

section

variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
  {ι : Type} [Fintype ι] {C : ι → Type} [∀ i, CommRing (C i)] [∀ i, Algebra A (C i)]
  {n : ℕ} {m : ι → ℕ}

lemma DegreeAlg.le_sum (h : DegreeAlg A B n) (k : ∀ i, DegreeAlg A (C i) (m i))
    (t : B →ₗ[A] ∀ i, C i) (ht : Function.Injective t) : n ≤ ∑ i, m i := by
  let F := FractionRing A
  rw [← (h.baseChange F).finrank]
  classical
  have : ∀ i, Module.Finite A (C i) := fun i => (k i).finite
  have hi : Function.Injective (t.baseChange F) :=
    Module.Flat.lTensor_preserves_injective_linearMap t ht
  refine (LinearMap.finrank_le_finrank_of_injective hi).trans ?_
  rw [(TensorProduct.piRight A F F C).finrank_eq, Module.finrank_pi_fintype]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => ((k i).baseChange F).finrank)

end

section

variable {K A B : Type} [CommRing K] [CommRing A] [IsDomain A] [CommRing B]
  [Algebra K A] [Algebra K B]
  {ι : Type} [Fintype ι] {C : ι → Type} [∀ i, CommRing (C i)] [∀ i, Algebra K (C i)]
  {f : A →ₐ[K] B} {g : ∀ i, A →ₐ[K] C i} {n : ℕ} {m : ι → ℕ}

lemma Degree.le_sum (h : Degree f n) (k : ∀ i, Degree (g i) (m i))
    (t : ∀ i, B →ₐ[K] C i) (he : ∀ i, (t i).comp f = g i)
    (ht : ∀ b, (∀ i, t i b = 0) → b = 0) : n ≤ ∑ i, m i := by
  let := f.toAlgebra
  let := fun i => (g i).toAlgebra
  let t' (i) : B →ₐ[A] C i := { t i with commutes' := DFunLike.congr_fun (he i) }
  exact DegreeAlg.le_sum h k (LinearMap.pi fun i => (t' i).toLinearMap)
    ((injective_iff_map_eq_zero _).mpr fun b hb => ht b (congrFun hb))

end


section

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {n : ℕ}

/-- Fiber algebra over a point. -/
abbrev FiberAlg (f : A →ₐ[K] B) (x : A →ₐ[K] K) :=
  B ⧸ (RingHom.ker x).map f

abbrev PtFiber (f : A →ₐ[K] B) (x : A →ₐ[K] K) :=
  { y : B →ₐ[K] K // y.comp f = x }

lemma Degree.fiberAlg (h : Degree f n) (x : A →ₐ[K] K) :
    Module.Finite K (FiberAlg f x) ∧ Module.finrank K (FiberAlg f x) = n := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := x) (fun c => ⟨_,x.commutes c⟩)
  have := Module.Finite.equiv e.symm.toLinearEquiv
  obtain ⟨h₁,h₂⟩ := h.finrank_quotient (RingHom.ker x)
  exact ⟨h₁, by simpa [e.toLinearEquiv.finrank_eq] using h₂⟩

@[expose] noncomputable def fiberMap (f : A →ₐ[K] B) (x : A →ₐ[K] K) :
    B →ₐ[K] FiberAlg f x :=
  Ideal.Quotient.mkₐ K _

lemma fiberMap_surjective (f : A →ₐ[K] B) (x : A →ₐ[K] K) :
    Function.Surjective (fiberMap f x) :=
  Ideal.Quotient.mk_surjective

lemma fiberMap_apply (f : A →ₐ[K] B) (x : A →ₐ[K] K) (a : A) :
    fiberMap f x (f a) = algebraMap K _ (x a) := by
  have hw : a - algebraMap K A (x a) ∈ RingHom.ker x := by simp
  have h : fiberMap f x (f (a - algebraMap K A (x a))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hw)
  simpa [sub_eq_zero] using h

lemma fiberLift {R : Type} [CommRing R] [Algebra K R] (f : A →ₐ[K] B)
    (x : A →ₐ[K] K) (g : B →ₐ[K] R) (hg : ∀ a, g (f a) = algebraMap K _ (x a)) :
    ∃ u : FiberAlg f x →ₐ[K] R, u.comp (fiberMap f x) = g := by
  have h : (RingHom.ker x).map f ≤ RingHom.ker g := Ideal.map_le_iff_le_comap.mpr
    (fun a ha => by simp [hg, RingHom.mem_ker.mp ha])
  exact ⟨Ideal.Quotient.liftₐ _ g (fun _ ha => h ha), rfl⟩

lemma equiv_ptFiber (f : A →ₐ[K] B) (x : A →ₐ[K] K) :
    Nonempty ((FiberAlg f x →ₐ[K] K) ≃ PtFiber f x) := by
  refine ⟨Equiv.ofBijective (fun p => ⟨p.comp (fiberMap f x), by ext; simp [fiberMap_apply]⟩) ⟨?_,?_⟩⟩
  · intro p q he
    ext a
    obtain ⟨b,rfl⟩ := fiberMap_surjective f x a
    exact DFunLike.congr_fun (congrArg Subtype.val he) b
  · rintro ⟨y,hy⟩
    obtain ⟨p,hp⟩ := fiberLift f x y (DFunLike.congr_fun hy)
    exact ⟨p,Subtype.ext hp⟩

lemma Degree.finite_ptFiber (h : Degree f n) (x : A →ₐ[K] K) :
    Finite (PtFiber f x) := by
  have := (h.fiberAlg x).1
  obtain ⟨e⟩ := equiv_ptFiber f x
  exact Finite.of_equiv _ e

lemma Degree.card_ptFiber_le (h : Degree f n) (x : A →ₐ[K] K) :
    Nat.card (PtFiber f x) ≤ n := by
  obtain ⟨_,rfl⟩ := h.fiberAlg x
  obtain ⟨e⟩ := equiv_ptFiber f x
  rw [← Nat.card_congr e]
  exact card_algHom_le_finrank ..

end
end OAI.AlgebraicGeometry.Langlands.Affinoid
