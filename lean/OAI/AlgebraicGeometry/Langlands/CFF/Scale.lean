module

public import OAI.NumberTheory.Langlands.Study
public import Mathlib.Algebra.Polynomial.Bivariate

import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! # Scale a plane equation -/

@[expose] public section

noncomputable section
open Polynomial Set OAI.NumberTheory.Langlands.Study

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k K : Type*} [Field k] [NontriviallyNormedField K] [Algebra k K]

theorem plane_eval {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (t u : A)
    (p : R[X][X]) :
    aevalAeval t u p = p.eval₂ (aeval t).toRingHom u := by
  suffices (aevalAeval (R := R) t u).toRingHom = eval₂RingHom (aeval t).toRingHom u from
    DFunLike.congr_fun this p
  exact ringHom_ext (fun p => by simp only [AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, aevalAeval_C, coe_eval₂RingHom, eval₂_C]) (by simp)

theorem plane_base (t u : K) (p : K[X][X]) :
    (baseEval p t).eval u = aevalAeval t u p := by
  rw [baseEval,eval_map,plane_eval]
  congr 1

open Filter Topology

private theorem small_scale (p : K[X][X]) (hp : p.Monic) :
    ∃ b : K, b ≠ 0 ∧ ∀ i j, ‖((p.scaleRoots (C b)).coeff i).coeff j‖ ≤ 1 := by
  have : ∀ᶠ b : K in 𝓝 0, ∀ i ∈ Finset.range p.natDegree,
      ∀ j ∈ (p.coeff i).support, ‖(p.coeff i).coeff j * b ^ (p.natDegree - i)‖ ≤ 1 := by
    simp only [eventually_all_finset]
    simp only [Finset.mem_range]
    intro i hi j _
    have hc : Continuous fun b : K => ‖(p.coeff i).coeff j * b ^ (p.natDegree - i)‖ :=
      (continuous_const.mul (continuous_id.pow _)).norm
    exact hc.continuousAt.eventually (ge_mem_nhds (by simp [Nat.sub_ne_zero_of_lt hi]))
  obtain ⟨b,hb,he⟩ := ((show ∀ᶠ b in 𝓝[≠] (0:K), b ≠ 0 from self_mem_nhdsWithin).and (this.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ b in 𝓝[≠] (0:K), _).exists
  refine ⟨b,hb,fun i j => ?_⟩
  rw [coeff_scaleRoots, ← map_pow, coeff_mul_C]
  rcases lt_trichotomy i p.natDegree with h|rfl|h
  · by_cases h' : (p.coeff i).coeff j = 0
    · simp [h']
    exact he i (Finset.mem_range.mpr h) j (mem_support_iff.mpr h')
  · rw [hp.coeff_natDegree, coeff_one]
    split <;> simp
  · simp [coeff_eq_zero_of_natDegree_lt h]

structure Rescale (p : k[X][X]) (a : K) where
  b : K
  ne_zero : b ≠ 0
  eqn : K[X][X]
  coeff_le (i j) : ‖(eqn.coeff i).coeff j‖ ≤ 1
  monic : eqn.Monic
  degree : eqn.natDegree = p.natDegree
  eval (x y) : (baseEval eqn (a*x)).eval (b*y) = b ^ p.natDegree * aevalAeval x y p

theorem exists_rescale (p : k[X][X]) (hp : p.Monic) (a : K) (ha : a ≠ 0) :
    Nonempty (Rescale p a) := by
  let f := eval₂RingHom (C.comp (algebraMap k K)) (C a⁻¹ * X)
  obtain ⟨b,hb,he⟩ := small_scale _ (hp.map f)
  refine ⟨b,hb,_,he,(monic_scaleRoots_iff _).mpr (hp.map f),
    (natDegree_scaleRoots ..).trans (hp.natDegree_map f), fun x y => ?_⟩
  have eq : (evalRingHom (a*x)).comp f = (aeval (R := k) x).toRingHom :=
    ringHom_ext (by simp [f]) (by simp [f, inv_mul_cancel_left₀ ha])
  have e := scaleRoots_eval₂_mul (p := p.map f) (evalRingHom (a*x)) y (C b)
  rw [eval₂_map, eq, show evalRingHom (a*x) (C b) = b from eval_C, hp.natDegree_map] at e
  rwa [baseEval,eval_map,plane_eval]

theorem Rescale.deriv {p : k[X][X]} {a : K} (r : Rescale p a) (x y : K) :
    r.b * (derivative (baseEval r.eqn (a*x))).eval (r.b*y) =
      r.b ^ p.natDegree * aevalAeval x y (derivative p) := by
  have e : (baseEval r.eqn (a*x)).comp (C r.b * X) =
      C (r.b ^ p.natDegree) * p.map (aeval x).toRingHom := by
    apply Polynomial.funext
    intro z
    rw [eval_comp, eval_mul, eval_mul, eval_C, eval_C, eval_X, eval_map, r.eval, plane_eval]
  have d := congrArg derivative e
  rw [derivative_comp, derivative_C_mul, derivative_C_mul, derivative_map, derivative_X,
    mul_one] at d
  have h := congrArg (Polynomial.eval y) d
  rw [eval_mul,eval_mul,eval_comp,eval_mul,eval_C,eval_C,eval_X,eval_map] at h
  rwa [plane_eval]

end OAI.AlgebraicGeometry.Langlands.CFF
