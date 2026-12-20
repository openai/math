module

public import Mathlib.RingTheory.Finiteness.Prod
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.WC
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Test rings and interpolation
-/

@[expose] public section
noncomputable section

open Function DualNumber

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {p : ℕ}

lemma hausdorff_of_projective (h : IsHausdorff (powerIdeal p A) A)
    (B : Type) [CommRing B] [Algebra A B] [Module.Projective A B] :
    IsHausdorff (powerIdeal p B) B := by
  refine (ModPower.hausdorff_iff p).mpr fun x y e => ?_
  apply Module.eval_apply_injective A
  apply LinearMap.ext; intro f
  exact ModPower.ext p fun n => Digits.mk_apply p f (e n)

lemma WC.of_projective (h : WC p A) (B : Type) [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Projective A B] : WC p B :=
  h.of_finite_hom (algebraMap A B) (RingHom.finite_algebraMap.mpr inferInstance)
    (hausdorff_of_projective h.hausdorff B)

lemma regular_flat (h : IsRegular (p : A))
    (B : Type) [CommRing B] [Algebra A B] [Module.Flat A B] : IsRegular (p : B) := by
  rw [← map_natCast (algebraMap A B)]
  have h' : IsSMulRegular A (p : A) := h.left
  exact isLeftRegular_iff_isRegular.mp h'.of_flat

lemma WTest.regularFlat (h : WTest p A)
    (B : Type) [CommRing B] [Algebra A B] [Module.Flat A B] :
    (p : B) = 0 ∨ IsRegular (p : B) :=
  h.regular.imp (fun e => by rw [← map_natCast (algebraMap A B),e,map_zero])
    (fun r => regular_flat r B)

lemma WTest.of_projective (h : WTest p A) (B : Type) [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Projective A B] : WTest p B :=
  ⟨h.wc.of_projective B,h.regularFlat B⟩

local instance : Module.Finite A A[ε] := inferInstanceAs (Module.Finite A (A × A))
local instance : Module.Free A A[ε] := inferInstanceAs (Module.Free A (A × A))

lemma WC.dualNumber (h : WC p A) : WC p A[ε] := h.of_projective _
lemma WTest.dualNumber (h : WTest p A) : WTest p A[ε] := h.of_projective _

open DaggerRing

/-- Congruence modulo even a nonclosed ideal propagates from the dense subring.
Use the congruence subring of the product, integral hence again weakly complete. -/
lemma WC.hom_congr (hb : WC p B) (π : B →+* C) {f g : DaggerRing p A →+* B}
    (h : ∀ x, π (f (unit p A x)) = π (g (unit p A x))) :
    ∀ y, π (f y) = π (g y) := by
  let := π.toAlgebra
  let fst : B × B →ₐ[B] B := AlgHom.fst ..
  let snd : B × B →ₐ[B] B := AlgHom.snd ..
  let i := Algebra.ofId B C
  let D := (i.comp fst).equalizer (i.comp snd)
  have : Algebra.IsIntegral B D := .of_injective D.val Subtype.val_injective
  have hd : WC p D := hb.of_integral_hom (algebraMap B D)
    (algebraMap_isIntegral_iff.mpr inferInstance)
    (WC.hausdorff_of_injective D.val.toRingHom Subtype.val_injective
      (hausdorff_of_projective hb.hausdorff _))
  let u := f.prod g
  let v := hd.lift ((u.comp (unit p A)).codRestrict D h)
  have e : D.val.toRingHom.comp v = u := (hb.of_projective (B × B)).hom_ext fun x => by
    unfold v
    rw [RingHom.comp_apply,WC.lift_unit]
    rfl
  intro y
  have : u y ∈ D := by rw [← e]; exact (v y).2
  exact this

open Polynomial

lemma WTest.interpolation (h : WTest p A) :
    ∃ (S : Type) (_ : CommRing S) (_ : WTest p S) (i : A →+* S)
      (u : S) (δ : S →+* A[ε]),
      δ.comp i = algebraMap A A[ε] ∧ δ u = ε ∧
      (∀ x, δ x = 0 → u^2 ∣ x) ∧
      ∀ a : A, ∃ φ : S →+* A, φ.comp i = .id A ∧ φ u = a := by
  let S := DaggerRing p A[X]
  have hs : WTest p S := test (h.regularFlat _)
  let j := unit p A[X]
  let i := j.comp Polynomial.C
  let u := j X
  let δ := h.dualNumber.wc.lift (eval₂RingHom (algebraMap A A[ε]) ε)
  have hi : δ.comp i = algebraMap A A[ε] := RingHom.ext fun a => by
    simp [δ,i,j]
  have hu : δ u = ε := by simp [δ,u,j]
  refine ⟨S,_,hs,i,u,δ,hi,hu,?_,fun a =>
    ⟨h.wc.lift (evalRingHom a),RingHom.ext (fun x => (h.wc.lift_unit _ (Polynomial.C x)).trans
      (eval_C ..)), (h.wc.lift_unit _ X).trans (eval_X ..)⟩⟩
  let r := (TrivSqZeroExt.fstHom A A A).toRingHom
  let θ := i.comp (r.comp δ)
  let π := Ideal.Quotient.mk (Ideal.span {u})
  have e : π.comp j = π.comp (θ.comp j) := by
    apply Polynomial.ringHom_ext
    · intro a
      change π (i a) = π (i (r ((δ.comp i) a)))
      rw [hi]; rfl
    · change π u = π (i (r (δ u)))
      rw [hu,show r ε = 0 from rfl,map_zero,map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have dvd (x : S) (hx : r (δ x) = 0) : u ∣ x := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have e' := hs.wc.hom_congr π (f := .id S) (g := θ) (DFunLike.congr_fun e) x
    exact e'.trans (by change π (i (r (δ x))) = 0; rw [hx,map_zero,map_zero])
  intro x hx
  obtain ⟨y,rfl⟩ := dvd x (by rw [hx,map_zero])
  rw [map_mul,hu] at hx
  have h₀ := congrArg TrivSqZeroExt.snd hx
  have : r (δ y) = 0 := by
    change (δ y).fst = 0
    simpa using h₀
  rw [sq]
  exact mul_dvd_mul_left _ (dvd y this)

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
