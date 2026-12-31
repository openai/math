module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Normalization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

import OAI.AlgebraicGeometry.Langlands.Affinoid.Pure
import OAI.AlgebraicGeometry.Langlands.CurveCriteria
import OAI.AlgebraicGeometry.Langlands.FiniteModel
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Slicing a finite morphism by a curve

If a point upstairs lies on a dominant component, one can pass a curve
above any mapped curve through its image. Here we assume a factorial
base to invoke going-down after polynomial extension.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Function Berk

section

variable {B A : Type} [CommRing B] [CommRing A]

open MvPolynomial

attribute [local instance] algebraMvPolynomial

variable [UniqueFactorizationMonoid B]

private lemma sliceRing {C K : Type} [CommRing C] [IsDomain C] [CommRing K] [IsDomain K]
    [IsDomain A] (f : B →+* A) (hf : f.Finite) (hi : Injective f)
    (g : B →+* C) (x : A →+* K) (y : C →+* K) (h : x.comp f = y.comp g) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D)
      (a : A →+* D) (c : C →+* D) (z : D →+* K),
      c.Finite ∧ Injective c ∧ a.comp f = c.comp g ∧ z.comp a = x ∧ z.comp c = y := by
  let := f.toAlgebra
  have : Module.Finite B A := hf
  let R := MvPolynomial C B
  let S := MvPolynomial C A
  have : Module.Finite R S :=
    Module.Finite.equiv (Algebra.IsPushout.equiv B R A S).toLinearEquiv
  have : FaithfulSMul R S :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (MvPolynomial.map_injective f hi)
  let p : R →+* C := eval₂Hom g id
  let q : S →+* K := eval₂Hom x y
  have hp : Surjective p := fun c => ⟨X c, by simp [p, R]⟩
  have hq : q.comp (algebraMap R S) = y.comp p := by
    change (eval₂Hom x y).comp (MvPolynomial.map f) = y.comp (eval₂Hom g id)
    ext
    · simpa using RingHom.congr_fun h _
    · simp
  have he : RingHom.ker p ≤ Ideal.under R (RingHom.ker q) := by
    intro b hb
    change (q.comp (algebraMap R S)) b = 0
    rw [hq, RingHom.comp_apply, RingHom.mem_ker.mp hb, map_zero]
  have : (RingHom.ker p).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, hpq, hP, hPe⟩ := Ideal.exists_ideal_le_liesOver_of_le (RingHom.ker q) he
  let c₀ := (Ideal.Quotient.mk P).comp (algebraMap R S)
  have hk : RingHom.ker p = RingHom.ker c₀ := by
    rw [Ideal.over_def P (RingHom.ker p)]
    ext b
    change algebraMap R S b ∈ P ↔ Ideal.Quotient.mk P (algebraMap R S b) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  let c := p.liftOfSurjective hp ⟨c₀,hk.le⟩
  have hc (b) : c (p b) = c₀ b :=
    RingHom.congr_fun (congrArg Subtype.val ((p.liftOfSurjective hp).symm_apply_apply
      ⟨c₀,hk.le⟩)) b
  refine ⟨S ⧸ P, _, inferInstance, (Ideal.Quotient.mk P).comp MvPolynomial.C, c,
    Ideal.Quotient.lift P q hpq, ?_, ?_, ?_, ?_, ?_⟩
  · apply RingHom.Finite.of_comp_finite (f := p)
    rw [show c.comp p = c₀ from RingHom.ext hc]
    exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp
      (RingHom.finite_algebraMap.mpr inferInstance)
  · rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨b,rfl⟩ := hp d
    exact hk.ge (show c₀ b = 0 from (hc b).symm.trans hd)
  · ext b
    have hv := hc (MvPolynomial.C b)
    change c (eval₂Hom g id (MvPolynomial.C b)) =
      Ideal.Quotient.mk P (MvPolynomial.map f (MvPolynomial.C b)) at hv
    simpa [S] using hv.symm
  · ext a
    change eval₂Hom x y (MvPolynomial.C a) = x a
    simp
  · ext d
    obtain ⟨b,rfl⟩ := hp d
    rw [RingHom.comp_apply, hc]
    exact RingHom.congr_fun hq b

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

lemma slice (hc : IsCurve C)
    (f : B →+* A) (hf : f.Finite) (g : B →+* C)
    (x : A →+* K) (y : C →ₐ[K] K) (h : x.comp f = y.toRingHom.comp g)
    (hdom : ∃ p : Ideal A, p.IsPrime ∧ p ≤ RingHom.ker x ∧ p.comap f = ⊥) :
    ∃ (D : AffinoidAlg K), IsCurve D ∧
      ∃ (a : A →+* D) (c : C →ₐ[K] D) (z : D →ₐ[K] K),
        c.Finite ∧ Injective c ∧ a.comp f = c.toRingHom.comp g ∧
        z.toRingHom.comp a = x ∧ z.comp c = y := by
  have := hc.1
  obtain ⟨p,hp,hx,he⟩ := hdom
  let π := Ideal.Quotient.mk p
  let f' := π.comp f
  have hf' : f'.Finite :=
    (RingHom.Finite.of_surjective π Ideal.Quotient.mk_surjective).comp hf
  have hi : Injective f' := by
    rw [RingHom.injective_iff_ker_eq_bot, ← he]
    ext b
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨D,hR,hD,a,c,z,hfD,hiD,ha,hza,hzc⟩ :=
    sliceRing f' hf' hi g (Ideal.Quotient.lift p x hx) y.toRingHom h
  let : Algebra K D := (c.comp (algebraMap K C)).toAlgebra
  let c' : C →ₐ[K] D := { c with commutes' := fun _ => rfl }
  let z' : D →ₐ[K] K :=
    { z with commutes' := fun r =>
        (RingHom.congr_fun hzc (algebraMap K C r)).trans (y.commutes r) }
  obtain ⟨M⟩ := model_finite c' hfD
  let := M.normed
  let := M.alg
  have := M.ultra
  have := M.complete
  have := M.aff
  obtain ⟨E,j,hj,hij,he,w,hw⟩ := exists_curve_of_dominance hc c' hfD z'
    ⟨⊥, inferInstance, bot_le, (RingHom.injective_iff_ker_eq_bot c).mp hiD⟩
  refine ⟨E, he, j.toRingHom.comp (a.comp π), j.comp c', w, hj.comp hfD, hij, ?_, ?_, ?_⟩
  · exact RingHom.ext fun b => congrArg j (RingHom.congr_fun ha b)
  · exact RingHom.ext fun r =>
      (DFunLike.congr_fun hw (a (π r))).trans (RingHom.congr_fun hza (π r))
  · exact AlgHom.ext fun r =>
      (DFunLike.congr_fun hw (c r)).trans (RingHom.congr_fun hzc r)

end

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]
variable [IsDomain B] [UniqueFactorizationMonoid B]

lemma PureDim.slice {d} (hb : PureDim B d) (ha : PureDim A d) (hc : IsCurve C)
    (f : B →ₐ[K] A) (hf : f.Finite) (g : B →ₐ[K] C)
    (x : A →ₐ[K] K) (y : C →ₐ[K] K) (h : x.comp f = y.comp g) :
    ∃ (D : AffinoidAlg K), IsCurve D ∧
      ∃ (a : A →ₐ[K] D) (c : C →ₐ[K] D) (z : D →ₐ[K] K),
        c.Finite ∧ Injective c ∧ a.comp f = c.comp g ∧ z.comp a = x ∧ z.comp c = y := by
  have : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x.toRingHom
  obtain ⟨p,hp,hle⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := RingHom.ker x))
  have hp' := hb.minimal_comap ha f hf p hp
  have he : p.comap f = ⊥ := bot_unique (hp'.2 ⟨inferInstance, le_rfl⟩ bot_le)
  obtain ⟨D,hd,a,c,z,hcf,hci,hac,hza,hzc⟩ :=
    Affinoid.slice hc f.toRingHom hf g.toRingHom x.toRingHom y (congrArg AlgHom.toRingHom h)
      ⟨p,hp.1.1,hle,he⟩
  refine ⟨D, hd, { a with commutes' := ?_ }, c, z, hcf, hci,
    AlgHom.ext (RingHom.congr_fun hac), AlgHom.ext (RingHom.congr_fun hza), hzc⟩
  intro r
  simpa using RingHom.congr_fun hac (algebraMap K B r)

end OAI.AlgebraicGeometry.Langlands.Affinoid

