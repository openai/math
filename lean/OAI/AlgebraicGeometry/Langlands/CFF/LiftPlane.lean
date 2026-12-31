module

import OAI.AlgebraicGeometry.Langlands.CFF.Scale
import OAI.ArithmeticGeometry.Langlands.NA.Ultra
public import OAI.AlgebraicGeometry.Langlands.Berk.FixLift
public import OAI.AlgebraicGeometry.Langlands.CFF.Plane

/-! # Approximating with a curve equation -/

@[expose] public section

noncomputable section
open Set Filter Topology Polynomial OAI.AlgebraicGeometry.Langlands.Berk

namespace OAI.AlgebraicGeometry.Langlands.CFF

open ArithmeticGeometry.Langlands

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
  [IsUltrametricDist L] {k F : Type} [Field k] [Field F] [Algebra k F]
  [Algebra k K] [Algebra k L] [IsScalarTower k K L] {S : Finset (Place k F)}

section
variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  (p : k[X][X]) (a : Fin 3 → A)

private def step : Polynomial A :=
  X - C (a 2) * ((p.map (aeval (a 0)).toRingHom).comp (C (a 1) + X))

private theorem eval_step (x : A) :
    (step p a).eval x = x - a 2 * aevalAeval (a 0) (a 1 + x) p := by
  rw [step,eval_sub,eval_X,eval_mul,eval_C,eval_comp,eval_add,eval_C,eval_X,eval_map,plane_eval]

private theorem step_first :
    (step p a).coeff 1 = 1 - a 2 * aevalAeval (a 0) (a 1) (derivative p) := by
  have he : (step p a).coeff 1 = (derivative (step p a)).coeff 0 := by simp [coeff_derivative]
  rw [he,coeff_zero_eq_eval_zero,step,derivative_sub,derivative_mul,derivative_C,derivative_comp,
    derivative_map,derivative_add,derivative_C,zero_add,derivative_X,zero_mul,zero_add,
    one_mul,eval_sub,eval_one,eval_mul,eval_C,eval_comp,eval_add,eval_C,eval_X,add_zero,
    eval_map,plane_eval]

private theorem step_map (f : A →ₐ[k] B) :
    (step p a).map f.toRingHom = step p (f ∘ a) := by
  have he : f.toRingHom.comp (aeval (a 0)).toRingHom =
      (aeval (f (a 0))).toRingHom :=
    RingHom.ext fun q => (aeval_algHom_apply f (a 0) q).symm
  simp only [AlgHom.toRingHom_eq_coe] at he
  simp [step,Polynomial.map_map,Polynomial.map_comp,he]

end

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
private theorem specialize (p : k[X][X]) (d : k[X]) {A : Type} [CommRing A] [Algebra k A]
    [Algebra K A] [IsScalarTower k K A] (a : Fin 3 → A) :
    let v := MvPolynomial.X (R := K) (σ := Fin 3)
    (step p v).map (MvPolynomial.aeval a).toRingHom = step p a ∧
    MvPolynomial.aeval a (aeval (v 0) d * v 2) = aeval (a 0) d * a 2 := by
  intro v
  let f := (MvPolynomial.aeval (R := K) a).restrictScalars k
  have hf i : f (v i) = a i := MvPolynomial.aeval_X ..
  refine ⟨(step_map p v f).trans (by rw [show f ∘ v = a from funext hf]), ?_⟩
  change f _ = _
  rw [_root_.map_mul,← aeval_algHom_apply,hf,hf]

theorem Plane.approx_lift (P : Plane S) (D : Dimmed K L)
    (φ : affine (S : Set (Place k F)) →ₐ[k] L)
    (hd : aeval (φ P.t) P.denom ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Dimmed K L) (e : affine (S : Set (Place k F)) →+* E.A),
      (∀ a : k, e (algebraMap k _ a) = algebraMap K E.A (algebraMap k K a)) ∧
      E.Ready (e P.t) ∧
      dist (E.val (e P.t)) (φ P.t) < ε ∧ dist (E.val (e P.u)) (φ P.u) < ε := by
  let d := aevalAeval (φ P.t) (φ P.u) (derivative P.eqn)
  have hn : d ≠ 0 := by
    refine ne_zero_of_dvd_ne_zero hd ?_
    unfold d
    rw [plane_nat,aeval_algHom_apply]
    exact map_dvd φ P.dvd
  let t : Fin 3 → L := ![φ P.t,φ P.u,d⁻¹]
  let v := MvPolynomial.X (R := K) (σ := Fin 3)
  have hcoeff i : MvPolynomial.aeval t ((step P.eqn v).coeff i) = (step P.eqn t).coeff i :=
    (coeff_map (MvPolynomial.aeval t).toRingHom i).symm.trans (by
      rw [(specialize (K := K) P.eqn P.denom t).1])
  obtain ⟨E,a,x,hr,he,hu,hf,hx⟩ := D.fix_lift t (aeval (v 0) P.denom * v 2)
    (step P.eqn v)
    (by rw [(specialize (K := K) P.eqn P.denom t).2]; exact mul_ne_zero hd (inv_ne_zero hn))
    (by
      rw [hcoeff,coeff_zero_eq_eval_zero,eval_step,add_zero]
      change _ - _ * aevalAeval (φ P.t) (φ P.u) _ = _
      rw [plane_nat,P.root]
      simp)
    (by
      rw [hcoeff,step_first]
      change 1 - d⁻¹ * d = 0
      rw [inv_mul_cancel₀ hn,sub_self])
    hε
  let : Algebra k E.A := Algebra.compHom E.A (algebraMap k K)
  have : IsScalarTower k K E.A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [(specialize (K := K) P.eqn P.denom a).2, IsUnit.mul_iff] at hu
  rw [(specialize (K := K) P.eqn P.denom a).1,eval_step, sub_eq_self] at hf
  have hzero : aevalAeval (a 0) (a 1 + x) P.eqn = 0 :=
    hu.2.mul_left_cancel (hf.trans (mul_zero _).symm)
  obtain ⟨e,het,heu⟩ := P.lift hzero hu.1
  refine ⟨E,e.toRingHom,e.commutes,?_,?_,?_⟩ <;>
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,het,heu]
  · exact hr _
  · exact he 0
  · rw [dist_eq_norm,_root_.map_add,add_sub_right_comm]
    exact NA.add_lt (by rw [← dist_eq_norm]; exact he 1) hx

end OAI.AlgebraicGeometry.Langlands.CFF
