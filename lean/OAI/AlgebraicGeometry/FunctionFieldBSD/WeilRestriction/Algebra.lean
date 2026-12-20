module
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.Module.Projective
import OAI.NumberTheory.Transcendence.PeriodRelations.Ogus.Tensor

/-!
## Restriction of scalars: polynomial construction for affines

We give the left adjoint of "tensor with S", for a finite projective S over R,
on finite type algebras.
-/

noncomputable section

open TensorProduct

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Res.Algebra

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

private abbrev lift (S : Type) [CommRing S] [Algebra R S] (φ : A →ₐ[R] B) :
    S ⊗[R] A →ₐ[S] S ⊗[R] B :=
  Algebra.TensorProduct.map (AlgHom.id S S) φ

private def coeff (b : S →ₗ[R] R) : S ⊗[R] A →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap.comp (b.rTensor A)

private lemma coeff_lift (φ : A →ₐ[R] B) (b : S →ₗ[R] R) (x : S ⊗[R] A) :
    coeff b (lift S φ x) = φ (coeff b x) := by
  induction x with
  | tmul => simp [coeff, lift]
  | add _ _ h k => simp [h,k]

variable {J : Type} [Fintype J] (a : J → S) (b : J → S →ₗ[R] R)

private lemma sum_coeff (hab : ∀ s, ∑ j, b j s • a j = s) (x : S ⊗[R] A) :
    ∑ j, a j ⊗ₜ[R] coeff (b j) x = x := by
  induction x with
  | tmul s x =>
    change ∑ j, a j ⊗ₜ[R] (b j s • x) = _
    simp only [← smul_tmul, ← sum_tmul, hab]
  | add _ _ h k => simp [tmul_add, Finset.sum_add_distrib, h, k]

open MvPolynomial

variable {D I : Type} [CommRing D] [Algebra S D]
  (q : MvPolynomial I S →ₐ[S] D)

local notation "P" => MvPolynomial (I × J) R

private def generic :
    MvPolynomial I S →ₐ[S] S ⊗[R] P :=
  aeval fun i => ∑ j, a j ⊗ₜ[R] X (i, j)

/-- Relations asserting that our coordinates define a genuine solution. -/
private def relations : Ideal P :=
  Ideal.span <|
    {z | ∃ t, q t = 0 ∧ ∃ j, z = coeff (b j) (generic (R := R) (I := I) a t)} ∪
    {z | ∃ i j, z = coeff (b j) (generic (R := R) (I := I) a (X i)) - X (i,j)}

private lemma solution (hab : ∀ s, ∑ j, b j s • a j = s)
    (hq : Function.Surjective q) (φ : P →ₐ[R] B)
    (h : relations a b q ≤ RingHom.ker φ) :
    ∃ z : D →ₐ[S] S ⊗[R] B, ∀ i j, coeff (b j) (z (q (X i))) = φ (X (i,j)) := by
  let g := (lift S φ).comp (generic (R := R) (I := I) a)
  have hg : RingHom.ker q.toRingHom ≤ RingHom.ker g.toRingHom := by
    intro t ht
    change lift S φ (generic (R := R) (I := I) a t) = 0
    refine (sum_coeff a b hab _).symm.trans ?_
    apply Finset.sum_eq_zero
    intro j _
    have hz : φ (coeff (b j) (generic (R := R) (I := I) a t)) = 0 :=
      h (Ideal.subset_span (Or.inl ⟨t,ht,j,rfl⟩))
    rw [coeff_lift, hz, tmul_zero]
  refine ⟨q.liftOfSurjective hq g hg, ?_⟩
  intro i j
  have hcomp := DFunLike.congr_fun (q.liftOfSurjective_comp hq g hg) (X i)
  change q.liftOfSurjective hq g hg (q (X i)) = g (X i) at hcomp
  rw [hcomp]
  have hz : φ (coeff (b j) (generic (R := R) (I := I) a (X i)) - X (i,j)) = 0 :=
    h (Ideal.subset_span (Or.inr ⟨i,j,rfl⟩))
  rw [map_sub, sub_eq_zero, ← coeff_lift] at hz
  exact hz

private lemma build (hab : ∀ s, ∑ j, b j s • a j = s)
    (z : D →ₐ[S] S ⊗[R] B) :
    ∃ φ : P →ₐ[R] B, (∀ i j, coeff (b j) (z (q (X i))) = φ (X (i,j))) ∧
      relations a b q ≤ RingHom.ker φ := by
  let φ : P →ₐ[R] B := aeval fun ij => coeff (b ij.2) (z (q (X ij.1)))
  refine ⟨φ, fun _ _ => by simp only [φ, aeval_X], Ideal.span_le.mpr ?_⟩
  have key : (lift S φ).comp (generic (R := R) (I := I) a) = z.comp q := by
    ext i
    simp only [AlgHom.comp_apply, generic, aeval_X, map_sum, lift,
      Algebra.TensorProduct.map_tmul, φ]
    exact sum_coeff a b hab _
  have hz (j : J) (t : MvPolynomial I S) :
      φ (coeff (b j) (generic (R := R) (I := I) a t)) = coeff (b j) (z (q t)) := by
    rw [← coeff_lift, ← AlgHom.comp_apply, key]; rfl
  intro w hw
  change φ w = 0
  rcases hw with ⟨t,ht,j,rfl⟩ | ⟨i,j,rfl⟩
  · simp only [hz, ht, map_zero]
  · rw [map_sub, sub_eq_zero, hz]; simp only [φ, aeval_X]

private lemma ext (hab : ∀ s, ∑ j, b j s • a j = s)
    (hq : Function.Surjective q) (z z' : D →ₐ[S] S ⊗[R] B)
    (h : ∀ i j, coeff (b j) (z (q (X i))) = coeff (b j) (z' (q (X i)))) :
    z = z' := by
  have : z.comp q = z'.comp q := by
    ext i
    rw [AlgHom.comp_apply, AlgHom.comp_apply,
        ← sum_coeff a b hab (z (q (X i))), ← sum_coeff a b hab (z' (q (X i)))]
    simp only [h]
  exact AlgHom.ext fun d => by
    obtain ⟨t,rfl⟩ := hq d
    exact DFunLike.congr_fun this t

private lemma universal (hab : ∀ s, ∑ j, b j s • a j = s) (hq : Function.Surjective q)
    (r : P →ₐ[R] A) (hr : Function.Surjective r) (he : RingHom.ker r = relations a b q)
    (u : D →ₐ[S] S ⊗[R] A) (hu : ∀ i j, coeff (b j) (u (q (X i))) = r (X (i,j)))
    (z : D →ₐ[S] S ⊗[R] B) :
    ∃! φ : A →ₐ[R] B, (lift S φ).comp u = z := by
  obtain ⟨ψ, hz, hk⟩ := build a b q hab z
  rw [← he] at hk
  let φ := r.liftOfSurjective hr ψ hk
  have hφ : ∀ w, φ (r w) = ψ w := DFunLike.congr_fun (r.liftOfSurjective_comp hr ψ hk)
  refine ⟨φ, ext a b q hab hq _ _ ?_, ?_⟩
  · intro i j
    rw [AlgHom.comp_apply, coeff_lift, hu, hz, hφ]
  · rintro y rfl
    have : y.comp r = φ.comp r := by
      ext ⟨i,j⟩
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hφ, ← hu, ← hz, AlgHom.comp_apply, coeff_lift]
    exact AlgHom.ext fun w => by
      obtain ⟨t,rfl⟩ := hr w
      exact DFunLike.congr_fun this t

/-- Universal algebra for restriction of scalars. -/
public theorem exists_universal (R S D : Type) [CommRing R] [CommRing S] [CommRing D]
    [Algebra R S] [Algebra S D]
    [Module.Finite R S] [Module.Projective R S] [Algebra.FiniteType S D] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.FiniteType R A)
      (u : D →ₐ[S] S ⊗[R] A),
      ∀ {B : Type} [CommRing B] [Algebra R B] (z : D →ₐ[S] S ⊗[R] B),
      ∃! φ : A →ₐ[R] B, (Algebra.TensorProduct.map (AlgHom.id S S) φ).comp u = z := by
  obtain ⟨n, a, b, hab⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.Ogus.dual_pair (R := R) (X := S)
  obtain ⟨i, hi, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType S D)
  let r := Ideal.Quotient.mkₐ R (relations a b q)
  have he : RingHom.ker r = relations a b q := Ideal.mk_ker
  obtain ⟨u, hu⟩ := solution a b q hab hq r he.ge
  exact ⟨_, _, _, inferInstance, u, fun z =>
    universal a b q hab hq r (Ideal.Quotient.mkₐ_surjective _ _) he u hu z⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Res.Algebra
