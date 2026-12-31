module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Probe
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Field

/-!
Density-free infinitesimal probe for ambient reconstruction.

Start integral closure A of k[X] in an algebraic closure of k(X).
It has a point. Localize there for B. Then B fppf-local: any
positive finite-free extension maps into this field (extend on
integral algebras), hence into B by integral closedness.
To witness a nonzero differential of B, just go to this same
field: formally étale over k[X]. This supplies infinitesimally
different maps B→C into the square-zero thickening along the
diagonal, with a point still in no proper principal open.
This C needn't itself be fppf-local.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Polynomial Opposite Function

lemma extend {A B K : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    (hi : Injective (algebraMap A B)) [Field K] [IsAlgClosed K] (f : A →+* K) :
    ∃ g : B →+* K, ∀ a, g (algebraMap A B a) = f a := by
  let p := RingHom.ker f
  have : p.IsPrime := RingHom.ker_isPrime f
  obtain ⟨q,_,_,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal B)
    (fun a ha => by
      change algebraMap A B a = 0 at ha
      rw [(map_eq_zero_iff _ hi).mp ha]
      exact p.zero_mem)
  have : q.LiesOver p := ⟨e.symm⟩
  let u := f.quotientKerEquivRange
  let : Algebra (A ⧸ p) K := (f.range.subtype.comp u.toRingHom).toAlgebra
  have : Module.IsTorsionFree (A ⧸ p) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (Subtype.val_injective.comp u.injective)
  let g : (B ⧸ q) →ₐ[A ⧸ p] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk q), fun a => g.commutes (Ideal.Quotient.mk p a)⟩

lemma integral_retract {A B K : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Field K] [Algebra A K] [IsAlgClosed K] (hi : Injective (algebraMap A K))
    (h : ∀ x : K, IsIntegral A x → ∃ a, algebraMap A K a = x)
    {n : ℕ} (b : Module.Basis (Fin (n+1)) A B) : Nonempty (B →ₐ[A] A) := by
  have : Module.Finite A B := Module.Finite.of_basis b
  have hi' : Injective (algebraMap A B) := by
    intro x y e
    have e' : x • b 0 = y • b 0 := by rw [Algebra.smul_def, Algebra.smul_def, e]
    simpa using congrArg (b.coord 0) e'
  obtain ⟨u,hu⟩ := extend hi' (algebraMap A K)
  let v : B →ₐ[A] K := { u with commutes' := hu }
  let e := AlgEquiv.ofInjective (Algebra.ofId A K) hi
  exact ⟨e.symm.toAlgHom.comp (v.codRestrict _ fun x => h _ ((Algebra.IsIntegral.isIntegral x).map v))⟩

variable {k : Type} [Field k]

lemma retracts (S : Aff k) (K : Type) [Field K] [Algebra S.unop K] [IsAlgClosed K]
    (hi : Injective (algebraMap S.unop K))
    (h : ∀ x : K, IsIntegral S.unop x → ∃ a, algebraMap S.unop K a = x) :
    Retracts S := by
  intro T f hf
  let := (coeff f).toRingHom.toAlgebra
  obtain ⟨_,⟨b⟩⟩ := hf
  obtain ⟨u⟩ := integral_retract hi h b

  have : IsScalarTower k S.unop T.unop :=
    IsScalarTower.of_algebraMap_eq fun a => ((coeff f).commutes a).symm
  refine ⟨(CommAlgCat.ofHom (u.restrictScalars k)).op, ?_⟩
  apply Quiver.Hom.unop_inj
  ext x
  exact u.commutes _

public lemma retracts_base [IsAlgClosed k] : Retracts (op (CommAlgCat.of k k)) :=
  retracts _ k injective_id (fun x _ => ⟨x,rfl⟩)

open KaehlerDifferential
open scoped TensorProduct

lemma probe_of_diff (S : Aff k) (h : Minimal S) (hr : Retracts S)
    {t} (ht : D k S.unop t ≠ 0) : Probe k := by
  let I := ideal k S.unop
  let J := I ^ 2
  let m : S.unop ⊗[k] S.unop →ₐ[k] S.unop := Algebra.TensorProduct.lmul' k
  let q := Ideal.Quotient.mkₐ k J
  let a : S.unop →ₐ[k] S.unop ⊗[k] S.unop := Algebra.TensorProduct.includeLeft
  let b : S.unop →ₐ[k] S.unop ⊗[k] S.unop := Algebra.TensorProduct.includeRight
  have mul {x y} (hx : x ∈ I) (hy : y ∈ I) : q x * q y = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [show J = I*I from sq _]; exact Ideal.mul_mem_mul hx hy)
  refine ⟨S,op (CommAlgCat.of k (_ ⧸ J)),h,hr,?_,q.comp a,q.comp b,?_,?_⟩
  · obtain ⟨e,he⟩ := h
    have le : J ≤ I := Ideal.pow_le_self (by decide)
    let u := Ideal.Quotient.liftₐ J m (fun _ hx => le hx)
    refine ⟨e.comp u, fun y hy => ?_⟩
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k J y
    have hx : x - a (m x) ∈ I := by
      change m _ = 0
      rw [map_sub]
      simp [m, a]

    have hn : IsNilpotent (q x - q (a (m x))) := ⟨2, by rw [sq, ← map_sub]; exact mul hx hx⟩
    have hu := ((he (m x) hy).map a).map q
    simpa only [sub_add_cancel] using hn.isUnit_add_right_of_commute hu (Commute.all ..)
  · intro e
    have eq : q (b t - a t) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (DFunLike.congr_fun e t).symm
    apply ht
    exact (I.toCotangent_eq_zero _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  · intro x y
    change (q (b x) - q (a x)) * (q (b y) - q (a y)) = 0
    rw [← map_sub, ← map_sub]
    exact mul (one_smul_sub_smul_one_mem_ideal ..) (one_smul_sub_smul_one_mem_ideal ..)

variable {K : Type} [Field K] [Algebra k K]

lemma via_point [IsAlgClosed K] {A : Type} [CommRing A] [Algebra k A]
    [Algebra A K] [IsScalarTower k A K]
    (e : A →ₐ[k] k) (hi : Injective (algebraMap A K))
    (h : ∀ x : K, IsIntegral A x → ∃ a, algebraMap A K a = x)
    {t} (ht : D k K (algebraMap A K t) ≠ 0) :
    Probe k := by
  have := RingHom.ker_isPrime e
  let M := (RingHom.ker e).primeCompl
  have hemi (y : M) : IsUnit (e y) := isUnit_iff_ne_zero.mpr y.2
  have hk (y : M) : IsUnit (algebraMap A K y) :=
    isUnit_iff_ne_zero.mpr fun hy => (hemi y).ne_zero (by rw [(map_eq_zero_iff _ hi).mp hy, map_zero])
  let B := Localization M
  let : Algebra B K := (IsLocalization.lift hk).toAlgebra
  have heq (x) : algebraMap B K (algebraMap A B x) = algebraMap A K x :=
    IsLocalization.lift_eq hk x
  have : IsScalarTower A B K := .of_algebraMap_eq fun x => (heq x).symm
  have : IsScalarTower k B K := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k A B, heq, IsScalarTower.algebraMap_apply k A K]
  have ht' : D k B (algebraMap A B t) ≠ 0 := by
    intro eq
    exact ht (by rw [← heq, ← map_D k k, eq, map_zero])
  let S := op (CommAlgCat.of k B)
  refine probe_of_diff S ?_ (retracts S K ?_ ?_) ht'

  · let u : B →ₐ[k] k := IsLocalization.liftAlgHom hemi
    refine ⟨u, fun (x : B) hx => ?_⟩
    obtain ⟨⟨a,b⟩,hb⟩ := IsLocalization.surj M x
    have ha : a ∈ M := by
      have : e a ≠ 0 := by
        rw [← show u (algebraMap A B a) = e a from IsLocalization.lift_eq _ _, ← hb, map_mul]
        exact mul_ne_zero hx (((IsLocalization.map_units B b).map u).ne_zero)
      exact this
    exact isUnit_of_mul_isUnit_left (by rw [hb]; exact IsLocalization.map_units B ⟨a,ha⟩)
  · change Injective (algebraMap B K)
    refine (IsLocalization.lift_injective_iff hk).mpr fun x y => ?_
    exact ⟨fun he => by rw [← heq, he, heq], fun he => congrArg _ (hi he)⟩
  · change ∀ x : K, IsIntegral B x → _
    intro x hx
    obtain ⟨m,hm⟩ := hx.exists_multiple_integral_of_isLocalization M x
    obtain ⟨a,ha⟩ := h _ hm
    exact ⟨IsLocalization.mk' B a m, (IsLocalization.lift_mk'_spec hk a x m).mpr
      (ha.trans (Algebra.smul_def (m:A) x))⟩

lemma via_int [IsAlgClosed k] [IsAlgClosed K] {R : Type} [CommRing R] [Algebra k R]
    [Algebra R K] [IsScalarTower k R K]
    (e : R →ₐ[k] k) (hi : Injective (algebraMap R K))
    {t} (ht : D k K (algebraMap R K t) ≠ 0) :
    Probe k := by
  let A := integralClosure R K
  have hi' : Injective (algebraMap R A) :=
    fun _ _ h => hi (congrArg Subtype.val h)
  obtain ⟨g,hg⟩ := extend hi' e.toRingHom
  let u : A →ₐ[k] k := { g with
    commutes' := fun x => by
      rw [IsScalarTower.algebraMap_apply k R A]; exact (hg _).trans (e.commutes _) }
  refine via_point (K := K) (t := algebraMap R A t) u Subtype.val_injective ?_ ht
  intro x hx
  exact ⟨⟨x,isIntegral_trans x hx⟩,rfl⟩

lemma nonzero [Algebra k[X] K] [IsScalarTower k k[X] K] [Algebra.FormallyEtale k[X] K] :
    D k K (algebraMap k[X] K X) ≠ 0 := by
  intro h
  have z := tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k k[X] K X
  rw [h,map_zero] at z
  have z' := congrArg (fun x => TensorProduct.rid k[X] K
    (((polynomialEquiv k).toLinearMap.lTensor K) x)) z
  simp at z'

public theorem probe (k : Type) [Field k] [IsAlgClosed k] [CharZero k] : Probe k := by
  let F := FractionRing k[X]
  let K := AlgebraicClosure F
  have : Algebra.FormallyEtale k[X] F := .of_isLocalization (nonZeroDivisors k[X])
  have : Algebra.FormallyEtale F K := .of_isSeparable ..
  have : Algebra.FormallyEtale k[X] K := .comp _ F _
  have hi : Injective (algebraMap k[X] K) := by
    rw [IsScalarTower.algebraMap_eq k[X] F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective k[X] F)
  exact via_int (aeval 0) hi nonzero

end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
