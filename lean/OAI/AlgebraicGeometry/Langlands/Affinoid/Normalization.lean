module

public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.DimDefs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import OAI.AlgebraicGeometry.Langlands.AffinoidFrobenius
import OAI.AlgebraicGeometry.Langlands.Japanese
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateFactorial
import OAI.AlgebraicGeometry.Langlands.FiniteModel
import OAI.AlgebraicGeometry.Langlands.Affinoid.Pure
import OAI.AlgebraicGeometry.Langlands.CurveCriteria
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients

/-!
# Finite normalization and finding curves above finite maps
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Function Berk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]

variable (K A) in
include K in
lemma finite_integralClosure [IsDomain A] (L : Type*) [Field L] [Algebra A L]
    [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L]
    [Module.Finite (FractionRing A) L] :
    Module.Finite A (integralClosure A L) := by
  obtain ⟨n, f, hf, hi⟩ := normalization K A
  let := f.toAlgebra
  have : Module.Finite (TateAlg (Fin n) K) A := hf
  have : FaithfulSMul (TateAlg (Fin n) K) A := (faithfulSMul_iff_algebraMap_injective ..).mpr hi
  have : ExpChar (TateAlg (Fin n) K) (ringExpChar K) := TateAlg.expChar _
  exact Japanese.finite_of_finite (TateAlg (Fin n) K) A L _ (TateAlg.frobenius_finite (ringExpChar K))

variable (K A) in
lemma exists_normal [IsDomain A] :
    ∃ (B : AffinoidAlg K) (f : A →ₐ[K] B), f.Finite ∧ Injective f ∧
      IsDomain B ∧ IsIntegrallyClosed B := by
  let B := integralClosure A (FractionRing A)
  have hf := finite_integralClosure K A (FractionRing A)
  let f := IsScalarTower.toAlgHom K A B
  have h : f.Finite := RingHom.finite_algebraMap.mpr hf
  obtain ⟨M⟩ := model_finite f h
  let := M.normed
  let := M.alg
  have := M.ultra
  have := M.complete
  have := M.aff
  exact ⟨.of K B, f, h, fun _ _ he => IsFractionRing.injective A (FractionRing A)
    (congrArg (fun b : B => (b : FractionRing A)) he), inferInstanceAs (IsDomain B),
    integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing A)⟩

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
lemma exists_pt_of_finite (f : A →ₐ[K] B) (hf : f.Finite)
    (x : A →ₐ[K] K) (h : RingHom.ker f ≤ RingHom.ker x) :
    ∃ y : B →ₐ[K] K, y.comp f = x := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  have := pt_ker_isMaximal x
  obtain ⟨Q, -, hQ, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (RingHom.ker x) (⊥ : Ideal B) h
  obtain ⟨m, hm, hQm⟩ := Ideal.exists_le_maximal Q hQ.ne_top
  obtain ⟨y, hy⟩ := exists_pt_of_maximal K m hm
  exact ⟨y, pt_ker_le (by rw [← he]; exact Ideal.comap_mono (hQm.trans hy.ge))⟩

/-- A curve through a given point, dominating a given component. -/
lemma exists_curve_quotient (x : A →ₐ[K] K) (p : Ideal A) [hp : p.IsPrime]
    (h : PureDim (A ⧸ p) 1) (hx : p ≤ RingHom.ker x) :
    ∃ (B : AffinoidAlg K) (f : A →ₐ[K] B), f.Finite ∧ RingHom.ker f = p ∧ IsCurve B ∧
      ∃ y : B →ₐ[K] K, y.comp f = x := by
  have := isClosed K p
  obtain ⟨B, g, hg, hi, hd, hn⟩ := exists_normal K (A ⧸ p)
  have := isNoetherianRing K B
  let f := g.comp (Ideal.Quotient.mkₐ K p)
  have hf : f.Finite := hg.comp (.of_surjective _ Ideal.Quotient.mk_surjective)
  have he : RingHom.ker f = p :=
    (RingHom.ker_comp_of_injective (Ideal.Quotient.mk p) (f := g.toRingHom) hi).trans
      (Ideal.mk_ker.trans rfl)
  exact ⟨B, f, hf, he, IsCurve.of_normal ((pureDim_finite_domain g hg hi 1).mp h),
    exists_pt_of_finite f hf x (he.le.trans hx)⟩

/-- If a component through `x` dominates the base curve. -/
lemma exists_curve_of_dominance (hc : IsCurve B)
    (f : B →ₐ[K] A) (hf : f.Finite) (x : A →ₐ[K] K)
    (h : ∃ p : Ideal A, p.IsPrime ∧ p ≤ RingHom.ker x ∧ p.comap f = ⊥) :
    ∃ (C : AffinoidAlg K) (g : A →ₐ[K] C), g.Finite ∧ Injective (g.comp f) ∧ IsCurve C ∧
      ∃ y : C →ₐ[K] K, y.comp g = x := by
  obtain ⟨p, hp, hx, he⟩ := h
  have := isClosed K p
  have := hc.1
  let i := (Ideal.Quotient.mkₐ K p).comp f
  have hi : Injective i := by
    rw [RingHom.injective_iff_ker_eq_bot]
    convert he using 1
    ext b
    exact Ideal.Quotient.eq_zero_iff_mem
  have hf' : i.Finite :=
    (RingHom.Finite.of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective).comp hf
  obtain ⟨C, g, hg, rfl, hC, h⟩ := exists_curve_quotient x p
    ((pureDim_finite_domain i hf' hi 1).mp hc.pure) hx
  refine ⟨C, g, hg, ?_, hC, h⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  exact he

lemma exists_curve_of_height (hc : IsCurve B)
    (f : B →ₐ[K] A) (hf : f.Finite) (x : A →ₐ[K] K)
    (h : (RingHom.ker x).height ≠ 0) :
    ∃ (C : AffinoidAlg K) (g : A →ₐ[K] C), g.Finite ∧ Injective (g.comp f) ∧ IsCurve C ∧
      ∃ y : C →ₐ[K] K, y.comp g = x := by
  have := hc.1
  let := f.toAlgebra
  have : Module.Finite B A := hf
  have hm := pt_ker_isMaximal x
  apply exists_curve_of_dominance hc f hf x
  by_contra! hn
  apply h
  refine Ideal.height_eq_zero_iff.mpr ⟨⟨hm.isPrime, bot_le⟩, ?_⟩
  intro p hp he
  have hp := hp.1
  have hmax : (p.comap (algebraMap B A)).IsMaximal :=
    (inferInstance : (p.comap (algebraMap B A)).IsPrime).isMaximal (hn p hp he)
  have hp' := Ideal.isMaximal_of_isIntegral_of_isMaximal_under p hmax
  exact (hp'.eq_of_le hm.ne_top he).ge

end OAI.AlgebraicGeometry.Langlands.Affinoid

