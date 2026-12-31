module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fppf.Bonfire
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# A freeness criterion for finite pieces over generic fiber points

Part of fppf refinement (to verify vertical topology conventions).
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fppf

open Function TensorProduct Module

variable {R P S : Type} [CommRing R] [CommRing P] [CommRing S]

section
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

private theorem quotient_test (f : M →ₗ[R] N) (I : Ideal R) :
    Injective (f.lTensor (R ⧸ I)) ↔
      ∀ x, f x ∈ I • (⊤ : Submodule R N) → x ∈ I • (⊤ : Submodule R M) := by
  have q {Z : Type} [AddCommGroup Z] [Module R Z] (x : Z) :
      (1 : R ⧸ I) ⊗ₜ[R] x = 0 ↔ x ∈ I • (⊤ : Submodule R Z) := by
    rw [← (quotTensorEquivQuotSMul _ I).map_eq_zero_iff, quotTensorEquivQuotSMul_mk_one_tmul,
      Submodule.Quotient.mk_eq_zero]
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    apply (q x).mp (h _ ?_)
    rw [LinearMap.lTensor_tmul, q]
    exact hx
  · intro h t
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (quotTensorEquivQuotSMul M I t)
    have e : (1 : R ⧸ I) ⊗ₜ[R] x = t := (quotTensorEquivQuotSMul _ I).injective
      ((quotTensorEquivQuotSMul_mk_one_tmul ..).trans hx)
    rw [← e, LinearMap.lTensor_tmul, q, q]
    exact h x

variable [Algebra R P]

private theorem propagate {f : M →ₗ[R] N}
    (h : Injective (f.lTensor P))
    (S : Type) [CommRing S] [Algebra R S] [Algebra P S] [IsScalarTower R P S] [Flat P S] :
    Injective (f.lTensor S) := by
  have h' : Injective ((f.baseChange P).baseChange S) :=
    Flat.lTensor_preserves_injective_linearMap _ h
  rwa [LinearMap.baseChange_baseChange, LinearMap.coe_comp, LinearMap.coe_comp,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, EquivLike.comp_injective,
    EquivLike.injective_comp] at h'

private theorem in_field [Module P M] [Module P N]
    [IsScalarTower R P M] [IsScalarTower R P N]
    (f : M →ₗ[P] N) (I : Ideal R)
    (h : Injective ((f.restrictScalars R).lTensor (R ⧸ I)))
    {K : Type} [Field K] [Algebra P K] (e : I.map (algebraMap R P) = RingHom.ker (algebraMap P K)) :
    Injective (f.lTensor K) := by
  let p := I.map (algebraMap R P)
  have q : Injective (f.lTensor (P ⧸ p)) := by
    rw [quotient_test] at h ⊢
    intro x
    rw [← Submodule.restrictScalars_mem R, Submodule.restrictScalars_map_smul_eq I,
        ← Submodule.restrictScalars_mem R (m := x), Submodule.restrictScalars_map_smul_eq I]
    exact h x
  change p = _ at e
  have hp : p.IsPrime := e.symm ▸ RingHom.ker_isPrime _
  have : Flat (P ⧸ p) p.ResidueField := IsLocalization.flat _ (nonZeroDivisors (P ⧸ p))
  let := (Ideal.ResidueField.lift p (algebraMap P K) e.le fun _ n =>
    isUnit_iff_ne_zero.mpr fun z => n (e.ge z)).toAlgebra
  have : IsScalarTower P p.ResidueField K := .of_algebraMap_eq fun _ =>
    (Ideal.ResidueField.lift_algebraMap ..).symm
  exact propagate (propagate q p.ResidueField) K

/-- Ascend on tensor coefficient via cancelling. -/
private theorem ascend [Module P M] [Module P N] (f : M →ₗ[P] N)
    [IsScalarTower R P M] [IsScalarTower R P N]
    (W : Type) [AddCommGroup W] [Module R W]
    (h : Injective ((f.restrictScalars R).lTensor W)) :
    Injective (f.lTensor (P ⊗[R] W)) := by
  rw [LinearMap.lTensor_inj_iff_rTensor_inj] at h ⊢
  let a := AlgebraTensorModule.cancelBaseChange R P P M W
  let b := AlgebraTensorModule.cancelBaseChange R P P N W
  have e (x : M ⊗[P] (P ⊗[R] W)) :
      ((f.restrictScalars R).rTensor W) (a x) = b (f.rTensor _ x) := by
    obtain ⟨x, rfl⟩ := a.symm.surjective x
    induction x with
    | tmul m w => simp [a, b]
    | add _ _ h k => simp only [map_add, h, k]
  intro x y eq
  apply a.injective
  apply h
  rw [e, e, eq]
end

variable {A : Type} [CommRing A] [Algebra R P] [Algebra R A] [Algebra P A]
    [IsScalarTower R P A] [Flat R A]

private theorem field_test (I : Ideal R) {K : Type} [Field K] [Algebra P K]
    (e : I.map (algebraMap R P) = RingHom.ker (algebraMap P K))
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module P M] [Module P N]
    (f : M →ₗ[P] N) (g : N →ₗ[P] K) (fi : Injective f)
    (ex : Exact f g) (sur : Surjective g) :
    Injective (f.lTensor A) := by
  suffices ∀ {V : Type} [AddCommGroup V] [Module P V] [Flat P V]
      [Module R V] [IsScalarTower R P V] (p : V →ₗ[P] A), Surjective p →
      Injective (f.lTensor A) by
    exact this (Finsupp.linearCombination P id) (fun x => ⟨Finsupp.single x 1, by simp⟩)
  intro V _ _ _ _ _ p s
  let j := (LinearMap.ker p).subtype
  have h : Exact j p := LinearMap.exact_subtype_ker_map _
  refine lTensor_injective_of_exact_of_exact_of_rTensor_injective
    (M₁ := LinearMap.ker p) (f₁ := j) (f₂ := p) (g₂ := g) h s ex sur ?_
    (Flat.lTensor_preserves_injective_linearMap _ fi)
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  exact in_field (M := LinearMap.ker p) j I
    (LinearMap.lTensor_injective_of_exact_of_flat (p.restrictScalars R)
      s _ Subtype.val_injective h _) e

variable [Algebra P S]
open IsLocalRing

private theorem max_test {L : Type} [CommRing L] [IsLocalRing L] [Algebra P L]
    (I : Ideal R) (e : I.map (algebraMap R P) = RingHom.ker (algebraMap P (ResidueField L))) :
    Injective (((maximalIdeal L).subtype.restrictScalars P).lTensor A) :=
  field_test I e _ ((maximalIdeal L).mkQ.restrictScalars P) Subtype.val_injective
    (LinearMap.exact_subtype_mkQ (maximalIdeal L)) (Submodule.mkQ_surjective (maximalIdeal L))

/-- At a prime of S contracting to an extended ideal, a finitely presented
S-module U flat over the tensor ring S ⊗ A is locally free (here U an algebra).

Proof: Resolve A by free P-module V with kernel J. Since A is R-flat,
J → V is still injective modulo I; hence after tensoring with κ(w)
(flat extension of P/IP). Thus Tor of A with κ(w) over P vanishes,
giving injectivity for m → S_w tensored with A over P. Use flatness of U. -/
private theorem free_fiber (I : Ideal R) (A : Type) [CommRing A] [Algebra R A]
    [Algebra P A] [IsScalarTower R P A] [Flat R A]
    (w : Ideal S) [w.IsPrime]
    (e : I.map (algebraMap R P) = w.comap (algebraMap P S))
    (U : Type) [CommRing U] [Algebra S U] [Module.FinitePresentation S U]
    [Algebra (S ⊗[P] A) U] [IsScalarTower S (S ⊗[P] A) U] [Flat (S ⊗[P] A) U] :
    Free (Localization.AtPrime w) (Localization.AtPrime w ⊗[S] U) := by
  let f := (maximalIdeal (Localization.AtPrime w)).subtype
  have e' : I.map (algebraMap R P) = RingHom.ker (algebraMap P w.ResidueField) := by
    rw [e]; ext
    rw [Ideal.mem_comap, RingHom.mem_ker, IsScalarTower.algebraMap_apply P S w.ResidueField,
      Ideal.algebraMap_residueField_eq_zero]
  apply Module.free_of_maximalIdeal_rTensor_injective
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  apply ascend f U
  refine propagate (P := S ⊗[P] A) ?_ U
  exact ascend (f.restrictScalars S) A (max_test I e')

end OAI.NumberTheory.Langlands.FundamentalCurve.Fppf

/-! Isolate a finite piece over the auxiliary polynomial ring. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fppf

open scoped TensorProduct
open Algebra.TensorProduct

variable {ι P A S : Type} [CommRing P] [CommRing A] [CommRing S]
    [Algebra P A] [Algebra P S]
variable {g : A}

/-- A Zariski main element for A over P. -/
@[expose] public def Wick (P : Type) [CommRing P] [Algebra P A] (g : A) : Prop :=
  IsIntegral P g ∧ ∀ x : A, ∃ n : ℕ, IsIntegral P (g^n * x)

private theorem exclude {x : S} {α : ι → S} {I : Finset ι} {y : S}
    (e : ∏ i ∈ I, (x - α i) = 0) (d : ∀ i ∈ I, IsUnit (α i - y)) : IsUnit (x - y) := by
  have h : IsCoprime (x-y) (∏ i ∈ I, (x - α i)) := by
    refine IsCoprime.prod_right fun i m => ?_
    obtain ⟨a, t⟩ := (d i m).exists_left_inv
    exact ⟨a, -a, by rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, sub_sub_sub_cancel_left, t]⟩
  exact h.isUnit_of_dvd (by rw [e]; exact dvd_zero _)

local notation "T" => S ⊗[P] A

private theorem divide {U : Type} [CommRing U] [Algebra S U] {J : Subalgebra S U}
    (x : J) (h : IsUnit x) (y : U) (m : x.val * y ∈ J) : y ∈ J := by
  obtain ⟨v, e⟩ := h.exists_left_inv
  have e' : v.val * x.val = 1 := congrArg Subtype.val e
  simpa only [← mul_assoc, e', one_mul] using J.mul_mem v.2 m

/-- Invert the product b of bad factors of g. Then g satisfies just
the good factors; in particular g and b are units even in the integral
closure of S inside U, so U is integral. -/
private theorem burn (wick : Wick P g)
    {I J : Finset ι} {α : ι → S}
    (u : ∀ i ∈ I, IsUnit (α i))
    (d : ∀ i ∈ I, ∀ j ∈ J, IsUnit (α i - α j))
    {b : T} (db : b = ∏ j ∈ J, (includeRight g - algebraMap S T (α j)))
    (e : (∏ i ∈ I, (includeRight g - algebraMap S T (α i))) * b = 0)
    (U : Type) [CommRing U] [Algebra S U] [Algebra (S ⊗[P] A) U] [IsScalarTower S T U]
    [IsLocalization.Away b U] :
    Algebra.IsIntegral S U := by
  let C := integralClosure S U
  let f := algebraMap T U
  have fp {a : A} (h : IsIntegral P a) : f (includeRight a) ∈ C :=
    show IsIntegral S ((IsScalarTower.toAlgHom S T U) (includeRight a)) from
      (show IsIntegral S (includeRight a : T) from (h.map (includeRight : A →ₐ[P] T)).tower_top).map
        (IsScalarTower.toAlgHom S T U)
  let x : C := ⟨_, fp wick.1⟩
  let w i := algebraMap S C (α i)
  have prod (s) : (∏ i ∈ s, (x - w i)).val =
      f (∏ i ∈ s, (includeRight g - algebraMap S T (α i))) := by
    rewrite [show Subtype.val = C.val from rfl]
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_sub, show f _ = _ from (IsScalarTower.algebraMap_apply S T U (α i)).symm]
    rfl
  have k : ∏ i ∈ I, (x - w i) = 0 := by
    refine Subtype.ext ((prod _).trans
      ((show IsUnit (f b) from IsLocalization.Away.algebraMap_isUnit b).mul_right_cancel ?_))
    rw [← map_mul, e, map_zero]; exact (zero_mul _).symm
  have xu : IsUnit x := by
    rw [← sub_zero x]
    exact exclude k (fun i m => by rw [sub_zero]; exact (u i m).map _)
  let z := ∏ i ∈ J, (x - w i)
  have zu : IsUnit z := IsUnit.prod_iff.mpr fun j m =>
    exclude k fun i t => by unfold w; rw [← map_sub]; exact (d i t j m).map _
  have zv : z.val = f b := (prod _).trans (congrArg f db.symm)

  have t (r : T) : f r ∈ C := by
    induction r with
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | tmul s a =>
      have hsa : s ⊗ₜ[P] a = algebraMap S T s * includeRight a := by
        change _ = (s ⊗ₜ[P] 1) * (1 ⊗ₜ[P] a); simp
      rw [hsa, map_mul]
      refine mul_mem ?_ ?_
      · simpa only [IsScalarTower.algebraMap_apply S T U s] using C.algebraMap_mem s
      obtain ⟨n, h⟩ := wick.2 a
      apply divide _ (xu.pow n)
      simpa only [map_mul, map_pow] using! fp h
  constructor
  intro v
  change v ∈ C
  obtain ⟨⟨s, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers b) v
  change v * f (b^n) = _ at h
  apply divide _ (zu.pow n)
  change z.val^n * v ∈ C
  rw [mul_comm, zv, ← map_pow, h]
  exact t _

variable {K R : Type} [Field K] [Algebra P K] [CommRing R] [Algebra R P] [Algebra R A]
  [IsScalarTower R P A] [Module.Flat R A] [Algebra.FinitePresentation P A]

omit [Algebra P K] in
private theorem witness
    {w : Ideal S} [w.IsPrime] (m : Ideal R)
    (e : m.map (algebraMap R P) = w.comap (algebraMap P S))
    (U : Type) [CommRing U] [Algebra S U] [Algebra (S ⊗[P] A) U] [IsScalarTower S T U]
    [Module.Flat T U] [Algebra.FinitePresentation T U] [Algebra.IsIntegral S U]
    (v : U →+* K) (vis : ∀ s ∉ w, v (algebraMap S U s) ≠ 0) :
    Warm (algebraMap R A) ((algebraMap P S).comp (algebraMap R P)) w := by
  have : Algebra.FinitePresentation S U := Algebra.FinitePresentation.trans S T U
  have : Module.Finite S U := Algebra.IsIntegral.finite
  have : Module.FinitePresentation S U :=
    Module.FinitePresentation.of_finite_of_finitePresentation ..
  refine Warm.of_free (free_fiber m A w e U) ?_
    ((algebraMap T U).comp includeRight.toRingHom) (fun x => ?_)
  · let := (v.comp (algebraMap S U)).toAlgebra
    let j : Localization.AtPrime w →ₐ[S] K :=
      IsLocalization.liftAlgHom (M := w.primeCompl)
        (f := Algebra.ofId _ _) (fun t => isUnit_iff_ne_zero.mpr (vis t t.2))
    exact (Algebra.TensorProduct.lift j (⟨v, fun _ => rfl⟩ : U →ₐ[S] K)
      (fun _ _ => Commute.all ..)).toRingHom.domain_nontrivial
  · rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply R P A]
    change algebraMap T U (includeRight _) = _
    rw [includeRight.commutes, IsScalarTower.algebraMap_apply P S T,
      ← IsScalarTower.algebraMap_apply S T U]

private theorem flare (m : Ideal R)
    (e : m.map (algebraMap R P) = RingHom.ker (algebraMap P K)) (wick : Wick P g)
    (x : A →ₐ[P] K) (z : x g ≠ 0)
    (y : S →ₐ[P] K)
    {I J : Finset ι} {α : ι → S}
    (u : ∀ i ∈ I, IsUnit (α i))
    (d : ∀ i ∈ I, ∀ j ∈ J, IsUnit (α i - α j))
    (n : ∀ j ∈ J, y (α j) = 0)
    (prod : (∏ i ∈ I, (includeRight g - algebraMap S T (α i))) *
      ∏ j ∈ J, (includeRight g - algebraMap S T (α j)) = 0) :
    Warm (algebraMap R A) ((algebraMap P S).comp (algebraMap R P)) (RingHom.ker y) := by
  let b := ∏ j ∈ J, (includeRight g - algebraMap S T (α j))
  let U := Localization.Away b
  let v : T →ₐ[P] K := Algebra.TensorProduct.lift y x (fun _ _ => Commute.all ..)
  have vy (s) : v (algebraMap S T s) = y s := by
    change v (s ⊗ₜ[P] 1) = _; simp [v]
  have vx : v (includeRight g) = x g := by simp [v, includeRight_apply]
  have vb : IsUnit (v.toRingHom b) := by
    change IsUnit (v _)
    rw [map_prod]
    refine IsUnit.prod_iff.mpr fun j a => ?_
    rw [map_sub, vy, n j a, vx, sub_zero]
    exact isUnit_iff_ne_zero.mpr z
  have := burn wick u d rfl prod U
  have := RingHom.ker_isPrime y
  have : Algebra.FinitePresentation T U := IsLocalization.Away.finitePresentation b
  refine witness m ?_ U (IsLocalization.Away.lift b vb) ?_
  · rw [e]
    ext; rw [RingHom.mem_ker, Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes]
  · intro s h
    rw [IsScalarTower.algebraMap_apply S T U, IsLocalization.Away.lift_eq]
    exact (vy s).trans_ne h

/-- Given a finite splitting list for g over S, at each pairing (x, y)
where g is live on x, find a positive finite free cover lifting to A
near y. -/
public theorem kindle (m : Ideal R)
    (e : m.map (algebraMap R P) = RingHom.ker (algebraMap P K)) (wick : Wick P g)
    (x : A →ₐ[P] K) (z : x g ≠ 0)
    (y : S →ₐ[P] K) (s : Finset ι) (α : ι → S)
    (split : ∀ {V : Type} [CommRing V] [Algebra P V] (p : A →ₐ[P] V) (q : S →ₐ[P] V),
      ∏ i ∈ s, (p g - q (α i)) = 0) :
    Warm (algebraMap R A) ((algebraMap P S).comp (algebraMap R P)) (RingHom.ker y) := by
  classical
  let f i := y (α i) ≠ 0
  let I := s.filter f
  let J := s.filter (fun i => ¬ f i)
  have bad j (hj : j ∈ J) : y (α j) = 0 := not_not.mp (Finset.mem_filter.mp hj).2
  have good i (hi : i ∈ I) : y (α i) ≠ 0 := (Finset.mem_filter.mp hi).2
  let r := ∏ i ∈ I, (α i * ∏ j ∈ J, (α i - α j))
  have n : y r ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [map_mul, map_prod]
    refine mul_ne_zero (good i hi) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    rw [map_sub, bad j hj, sub_zero]; exact good i hi
  let C := Localization.Away r
  let p := IsScalarTower.toAlgHom P S C
  let y' : C →ₐ[P] K := IsLocalization.liftAlgHom (M := Submonoid.powers r)
    (f := y) (by
      rintro ⟨_, k, rfl⟩; change IsUnit (y (r^k)); rw [map_pow]
      exact (isUnit_iff_ne_zero.mpr n).pow k)
  have eq (t) : y' (p t) = y t := IsLocalization.lift_eq _ _
  have iu : IsUnit (p r) := IsLocalization.Away.algebraMap_isUnit r
  simp only [r, map_prod, IsUnit.prod_iff, map_mul, map_sub, IsUnit.mul_iff] at iu

  have := RingHom.ker_isPrime y
  apply Warm.away (C := C) (b := r) n
  have u : (algebraMap S C).comp ((algebraMap P S).comp (algebraMap R P)) =
      (algebraMap P C).comp (algebraMap R P) :=
    RingHom.ext fun _ => (IsScalarTower.algebraMap_apply P S C _).symm
  have k : RingHom.ker y = (RingHom.ker y').under S := by
    ext t; change y t = 0 ↔ y' (p t) = 0; rw [eq]
  rw [u, k, IsLocalization.map_under (Submonoid.powers r)]
  refine flare m e wick x z y' (I := I) (J := J) (α := p ∘ α)
    (fun i h => (iu i h).1) (fun i h => (iu i h).2)
    (fun j h => (eq _).trans (bad j h)) ?_
  unfold I J
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact split (V := C ⊗[P] A) includeRight (includeLeft.comp p)

end OAI.NumberTheory.Langlands.FundamentalCurve.Fppf
