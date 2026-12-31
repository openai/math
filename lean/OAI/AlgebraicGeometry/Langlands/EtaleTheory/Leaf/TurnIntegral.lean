module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Leaf.Turn
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-! # The polynomial change of coordinates preserves integrality -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Leaf

open Polynomial

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] (l : Leaf R)

private lemma int_x [Nontrivial R] (f : R →+* B) {x y : B}
    (e : l.q.eval₂ f x = y * l.p.eval₂ f x) :
    (eval₂RingHom f y).IsIntegralElem x := by
  refine ⟨l.q.map C - C X * l.p.map C, (l.monic.map _).sub_of_left (degree_lt_degree ?_), ?_⟩
  · rw [l.monic.natDegree_map]
    exact (natDegree_C_mul_le ..).trans_lt (natDegree_map_le.trans_lt l.degree)
  · rw [eval₂_sub,eval₂_mul,eval₂_C,eval₂_map,eval₂_map,eval₂RingHom_comp_C,e,
      show (eval₂RingHom f y) X = y by simp,sub_self]

private lemma p_unit (f : R →+* A) {x y : A}
    (e : l.q.eval₂ f x = y * l.p.eval₂ f x) :
    IsUnit (l.p.eval₂ f x) := by
  by_contra h
  obtain ⟨I,m,v⟩ := exists_max_ideal_of_mem_nonunits h
  let := Ideal.Quotient.field I
  let g := Ideal.Quotient.mk I
  have z : g (l.p.eval₂ f x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr v
  apply l.prime (g.comp f) (g x)
  · rw [← hom_eval₂,e,_root_.map_mul,z,mul_zero]
  · rwa [← hom_eval₂]

public lemma integral [Nontrivial R] [Algebra A B]
    (f : R →+* A) (x : A) (int : (eval₂RingHom f x).IsIntegral)
    [IsLocalization.Away (l.p.eval₂ f x) B]
    (y : B) (e : algebraMap A B (l.q.eval₂ f x) = y * algebraMap A B (l.p.eval₂ f x)) :
    (eval₂RingHom ((algebraMap A B).comp f) y).IsIntegral := by
  let := (eval₂RingHom f x).toAlgebra
  let i := algebraMap A B
  let := (eval₂RingHom (i.comp f) y).toAlgebra
  let D := integralClosure R[X] B
  have ex : i x ∈ D := int_x l _ (by rw [← hom_eval₂,← hom_eval₂]; exact e)
  let v := D.val.toRingHom
  let g := (algebraMap R[X] D).comp C
  have w : v.comp g = i.comp f := eval₂RingHom_comp_C _ y
  let z : D := ⟨i x,ex⟩
  have sq : v.comp (eval₂RingHom g z) = i.comp (eval₂RingHom f x) := by
    apply RingHom.ext; intro p
    change v (eval₂ g z _) = i (eval₂ f x _)
    rw [hom_eval₂,hom_eval₂,w]
    rfl
  have iz (a : A) : i a ∈ D :=
    isIntegral_trans _ (IsIntegral.map_of_comp_eq (eval₂RingHom g z) i sq (int a))
  let j := i.codRestrict D iz
  let u : D := algebraMap R[X] D X
  have uv : u.val = y := show eval₂ (i.comp f) y X = y by simp
  have eu : j (l.q.eval₂ f x) = u * j (l.p.eval₂ f x) := by
    apply Subtype.ext
    change i _ = u.val * i _
    rw [uv]
    exact e
  have unit : IsUnit (j (l.p.eval₂ f x)) := by
    rw [hom_eval₂,hom_eval₂] at eu
    rw [hom_eval₂]
    exact p_unit l _ eu
  let lift : B →+* D := IsLocalization.Away.lift _ unit
  have el : v.comp lift = RingHom.id B := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (l.p.eval₂ f x))
    exact RingHom.ext fun a => congrArg v (IsLocalization.Away.lift_eq _ unit a)
  intro b
  rw [← show v (lift b) = b from DFunLike.congr_fun el b]
  exact (lift b).prop

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Leaf
