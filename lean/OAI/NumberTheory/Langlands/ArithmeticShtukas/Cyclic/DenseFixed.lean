module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Equivariance
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.DenseBasic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Vectors fixed by the centralizer

The centralizer comes from an open subset of a vector space
(cross-multiplication gives linear equations). An identity on its
complex points thus implies a universal identity by density.
For the proof we lift from a ring R to a localization of a polynomial
ring; linearity ensures we lift to an element still in the centralizer.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
open LatticeModifications Step

variable {n : ℕ} {E : Type} (θ : Equiv.Perm E) (s : D n E ℂ)
  {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]

private def condition (M : E → Sq n R) : Prop :=
  ∀ i, M (θ i) * (s i).val.map (algebraMap ℂ R) = (s i).val.map (algebraMap ℂ R) * M i

private lemma condition_iff (g : D n E R) :
    condition θ s (fun i => (g i).val) ↔
      twist θ g (mapD (algebraMap ℂ R) s) = mapD (algebraMap ℂ R) s := by
  rw [funext_iff]
  simp only [twist,mul_inv_eq_iff_eq_mul,Units.ext_iff]
  rfl

private lemma condition_map {M : E → Sq n R} (h : condition θ s M)
    (f : R →ₗ[ℂ] T) : condition θ s (fun i => (M i).map f) := by
  have e₁ a b : f (algebraMap ℂ R a * b) = algebraMap ℂ T a * f b := by
    rw [← Algebra.smul_def, map_smul,Algebra.smul_def]
  have e₂ a b : f (b * algebraMap ℂ R a) = f b * algebraMap ℂ T a := by
    rw [mul_comm,e₁,mul_comm]
  intro i
  refine Matrix.ext fun j k => ?_
  simpa only [Matrix.mul_apply,Matrix.map_apply,map_sum,e₁,e₂] using
    congrArg f (Matrix.ext_iff.mpr (h i) j k)

private lemma condition_mapD {g : D n E R} (h : condition θ s (fun i => (g i).val))
    (f : R →ₐ[ℂ] T) : condition θ s (fun i => (mapD f.toRingHom g i).val) :=
  condition_map θ s h f.toLinearMap

omit [Algebra ℂ R] [Algebra ℂ T] in
private lemma unit_criterion [Fintype E] (M : E → Sq n R) (f : R →+* T) :
    IsUnit (f (∏ i, (M i).det)) ↔ ∀ i, IsUnit ((M i).map f) := by
  simp only [map_prod,IsUnit.prod_univ_iff, RingHom.map_det, Matrix.isUnit_iff_isUnit_det]
  rfl

private lemma dense_lift [Finite E] [Nontrivial R] (g : D n E R)
    (hg : condition θ s (fun i => (g i).val)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (x : D n E B) (f : B →ₐ[ℂ] R),
      condition θ s (fun i => (x i).val) ∧ mapD f.toRingHom x = g ∧
      ∀ a b : B, (∀ p : B →ₐ[ℂ] ℂ, p a = p b) → a = b := by
  let P := MvPolynomial R ℂ
  let q : P →ₐ[ℂ] R := MvPolynomial.aeval id
  obtain ⟨L,hL⟩ := Module.projective_lifting_property q.toLinearMap LinearMap.id
    (fun r => ⟨MvPolynomial.X r,MvPolynomial.aeval_X ..⟩)
  let M (i) := (g i).val.map L
  let := Fintype.ofFinite E
  let d := ∏ i, (M i).det
  have val i a b : q (M i a b) = (g i).val a b := LinearMap.congr_fun hL _
  have hd : IsUnit (q d) := (unit_criterion M q.toRingHom).mpr fun i => by
    rw [show (M i).map q.toRingHom = _ from Matrix.ext (val i)]
    exact (g i).isUnit

  let B := Localization.Away d
  let f : B →ₐ[ℂ] R := IsLocalization.Away.liftAlgHom d hd
  have m := (unit_criterion M (algebraMap P B)).mp
    (IsLocalization.Away.algebraMap_isUnit d)
  refine ⟨B,inferInstance,inferInstance,fun i => (m i).unit, f,
    condition_map θ s (condition_map θ s hg L)
      (IsScalarTower.toAlgHom ℂ P B).toLinearMap, ?_,?_⟩
  · funext i
    refine Units.ext (Matrix.ext fun a b => ?_)
    change f (algebraMap P B (M i a b)) = _
    unfold f
    rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    exact val i a b
  · have nz : d ≠ 0 := fun e => hd.ne_zero (by rw [e,map_zero])
    exact fun _ _ => dense_open nz

public lemma fixedSpace_universal [Finite E] {A} {v} (hv : v ∈ fixedSpace θ s A)
    (g : D n E R) (hg : twist θ g (mapD (algebraMap ℂ R) s) = mapD (algebraMap ℂ R) s) :
    rho A g * extend R v = extend R v := by
  nontriviality R
  obtain ⟨B,_,_,x,f,hx,rfl,dense⟩ := dense_lift θ s g ((condition_iff ..).mpr hg)
  have e : rho A x * extend B v = extend B v := by
    refine Matrix.ext fun i j => dense _ _ fun p => ?_
    have t : (rho A x * extend B v).map p = (extend B v).map p := by
      rw [Matrix.map_mul,map_rho,map_extend,extend_self]
      exact hv _ ((condition_iff ..).mp (condition_mapD θ s hx p))
    exact Matrix.ext_iff.mpr t i j
  have t := congrArg (·.map f) e
  rw [Matrix.map_mul,map_rho,map_extend] at t
  exact t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
