module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Fresh
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Finite rational coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

open Polynomial

namespace Change

private lemma poly_eval (f : RatFunc k →ₐ[k] A) :
    f.toRingHom.comp (algebraMap k[X] _) = (aeval (f RatFunc.X)).toRingHom := by
  ext
  · simp
    exact f.commutes _
  · simp

private lemma aa (x y : A) (p : k[X][X]) :
    aevalAeval x y p = eval₂ (aeval x).toRingHom y p := by
  have : (aevalAeval x y).toRingHom = eval₂RingHom (aeval (R := k) x).toRingHom y := by
    ext <;> simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aevalAeval_C,
      aevalAeval_Y,coe_eval₂RingHom,eval₂_C,eval₂_X,RingHom.comp_apply]
  exact DFunLike.congr_fun this _

private lemma dep (f : RatFunc k →ₐ[k] A) (hf : f.toRingHom.Finite) (t : A) :
    ∃ p : k[X][X], p ≠ 0 ∧ aevalAeval (f RatFunc.X) t p = 0 := by
  let := f.toRingHom.toAlgebra
  have : Module.Finite (RatFunc k) A := hf
  obtain ⟨P,hP,e⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc k) t
  have e' := IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors k[X])
    f.toRingHom P (x := t) e
  rw [poly_eval] at e'
  rw [← aa] at e'
  refine ⟨_, ?_, e'⟩
  exact mt (IsLocalization.integerNormalization_eq_zero_iff le_rfl P).mp hP.ne_zero

lemma change_base (f g : RatFunc k →ₐ[k] A) (hf : f.toRingHom.Finite) :
    g.toRingHom.Finite := by
  let := g.toRingHom.toAlgebra
  let s := f RatFunc.X
  obtain ⟨p,hp,e⟩ := dep f hf (g RatFunc.X)
  have hint : IsAlgebraic (RatFunc k) s := by
    refine ⟨(Bivariate.swap p).map (algebraMap k[X] _), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective k[X] (RatFunc k))).mpr
        ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hp)
    · rw [aeval_def,eval₂_map]
      change eval₂ (g.toRingHom.comp _) _ _ = 0
      rw [poly_eval, ← aa,Bivariate.aevalAeval_swap]
      exact e
  let B := Algebra.adjoin (RatFunc k) ({s} : Set A)
  have : Module.Finite (RatFunc k) B := Algebra.finite_adjoin_simple_of_isIntegral hint.isIntegral
  have mem : ∀ z, f z ∈ B := by
    have hm (u) : f (algebraMap k[X] _ u) ∈ B := by
      have ex := DFunLike.congr_fun (poly_eval f) u
      change f _ = aeval s u at ex
      rw [ex]
      clear ex
      induction u using Polynomial.induction_on' with
      | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | monomial n a =>
        rw [aeval_monomial, ← g.commutes]
        exact B.mul_mem (B.algebraMap_mem (algebraMap k _ a))
          (B.pow_mem (Algebra.subset_adjoin rfl : s ∈ B) _)
    intro z
    obtain ⟨⟨u,v⟩,hz⟩ := IsLocalization.surj (nonZeroDivisors k[X]) z
    let b : B := ⟨_, hm v⟩
    have hu : IsUnit (b : A) := (IsLocalization.map_units (RatFunc k) v).map f
    have hi : Function.Injective (LinearMap.mulRight (RatFunc k) b) :=
      fun _ _ he => Subtype.ext (hu.mul_left_inj.mp (congrArg Subtype.val he))
    obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi ⟨_,hm u⟩
    have eq : f z = (x : A) := hu.mul_left_inj.mp
      ((map_mul f _ _).symm.trans ((congrArg f hz).trans (congrArg Subtype.val hx).symm))
    exact eq.symm ▸ x.property
  have hBA : (algebraMap B A).Finite :=
    RingHom.Finite.of_comp_finite (f := f.toRingHom.codRestrict B mem) hf
  have : Module.Finite B A := RingHom.finite_algebraMap.mp hBA
  exact (Module.Finite.trans B A : Module.Finite (RatFunc k) A)

end Change

lemma exists_rat_map [IsAlgClosed k] (s : A) (h : ∀ c, IsUnit (s - algebraMap k A c)) :
    ∃ f : RatFunc k →ₐ[k] A, f RatFunc.X = s := by
  have he (p : k[X]) (hp : p ≠ 0) : IsUnit (aeval s p) := by
    induction p using poly_ac_induction with
    | const c =>
      rw [aeval_C]
      exact (isUnit_iff_ne_zero.mpr (by simpa using hp : c ≠ 0)).map _
    | linear => rw [map_sub,aeval_X,aeval_C]; exact h _
    | mul _ _ hi hj =>
      rw [map_mul]
      exact (hi (left_ne_zero_of_mul hp)).mul (hj (right_ne_zero_of_mul hp))
  refine ⟨IsLocalization.liftAlgHom (fun p : nonZeroDivisors k[X] =>
    he _ (nonZeroDivisors.ne_zero p.property)), ?_⟩
  rw [← RatFunc.algebraMap_X, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X]

variable {L : Type} [CommRing L] [Algebra ℂ L]

/-- L is finite and reduced over the rational function field in coordinate s. -/
def Projects (s : L) : Prop :=
  IsReduced L ∧ ∃ f : RatFunc ℂ →ₐ[ℂ] L, f RatFunc.X = s ∧ f.toRingHom.Finite

variable {s t : L}

lemma Projects.of [Algebra (RatFunc ℂ) L] [IsScalarTower ℂ (RatFunc ℂ) L]
    [Module.Finite (RatFunc ℂ) L] [IsReduced L] :
    Projects (algebraMap (RatFunc ℂ) L RatFunc.X) :=
  ⟨inferInstance, IsScalarTower.toAlgHom _ _ _, rfl,
    RingHom.finite_algebraMap.mpr inferInstance⟩

lemma Projects.artin (p : Projects s) : IsArtinianRing L := by
  obtain ⟨f,-,hf⟩ := p.2
  let := f.toRingHom.toAlgebra
  have : Module.Finite (RatFunc ℂ) L := hf
  exact IsArtinianRing.of_finite (RatFunc ℂ) L

lemma Projects.change (p : Projects s) (ht : ∀ c, IsUnit (t - algebraMap ℂ L c)) : Projects t := by
  obtain ⟨g,hg⟩ := exists_rat_map t ht
  obtain ⟨f,-,hf⟩ := p.2
  exact ⟨p.1,g,hg,Change.change_base f g hf⟩

lemma Projects.unit (p : Projects s) (c) : IsUnit (s - algebraMap ℂ L c) := by
  obtain ⟨f,rfl,-⟩ := p.2
  rw [← f.commutes, ← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (trans_iff.mp
    RatFunc.transcendental_X _))).map _

lemma Projects.trans (p : Projects s) {F : Type*} [Field F] [Algebra ℂ F]
    (f : L →ₐ[ℂ] F) : Transcendental ℂ (f s) := by
  rw [trans_iff]
  intro c
  rw [← sub_ne_zero, ← f.commutes, ← map_sub]
  exact ((p.unit c).map f).ne_zero

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
