module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Input
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Dir
import OAI.NumberTheory.BirchSwinnertonDyer.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Gauss

/-!
# Products over primitive roots: exact Gauss phase
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.BasicImpl

open BSD.Common
open BSD.P6.TwistMoment

private theorem quad_step {d : ℕ} (ψ : DirichletCharacter ℂ d)
    (hψ : ψ ≠ 1) (hsq : ∀ u : (ZMod d)ˣ, ψ u * ψ u = 1)
    (g : (ZMod d)ˣ) (hg : ∀ u, ∃ k : ℕ, g^k = u) :
    ψ g = -1 := by
  refine (sq_eq_one_iff.mp ((sq _).trans (hsq g))).resolve_left fun h => hψ ?_
  ext u
  obtain ⟨k,rfl⟩ := hg u
  rw [MulChar.one_apply (Units.isUnit _), Units.val_pow_eq_pow_val, map_pow, h, one_pow]

private theorem quad_nonneg {d : ℕ+} (hp : d.val.Prime) (ho : Odd d.val)
    (ψ : DirichletCharacter ℂ d)
    (hψ : ψ ≠ 1) (hsq : ∀ u : (ZMod d)ˣ, ψ u * ψ u = 1) :
    0 ≤ (gaussSum ψ ZMod.stdAddChar).re := by
  have hz : zchi d ≠ 1 := by
    intro h
    have h' : nchi d = 1 := by
      ext u
      rw [MulChar.one_apply u.isUnit]
      apply Int.cast_injective (α := ℂ)
      rw [← zchi_apply, h, MulChar.one_apply u.isUnit, Int.cast_one]
    exact hp.ne_one ((nchi_primitive ho hp.squarefree).symm.trans
      (DirichletCharacter.eq_one_iff_conductor_eq_one.mp h'))
  have : Fact d.val.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod d.val)ˣ)
  obtain rfl : ψ = zchi d := by
    ext u
    obtain ⟨i,rfl⟩ := hg u
    rw [Units.val_pow_eq_pow_val, map_pow, map_pow, quad_step _ hψ hsq _ hg,
      quad_step _ hz (fun v => zchi_sq_one v.isUnit) _ hg]
  have he := gauss ho hp.squarefree 1
  unfold tf eMod at he
  simp only [one_mul, map_one] at he
  rw [gaussSum, (div_eq_iff (by exact_mod_cast hp.ne_zero : (d.val : ℂ) ≠ 0)).mp he]
  rw [show - (ht d : ℂ) / 2 = ((-ht d / 2 : ℝ) : ℂ) by push_cast; rfl]
  unfold BSD.P6.TwistMoment.phase
  rw [← Complex.ofReal_exp]
  rw [Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  split <;> simp
  positivity

variable {q : Nat.Primes} {n : ℕ} (χ : Character q n)

private theorem prod_gauss (hn : 1 < n) :
    ∏ z ∈ primitiveRoots n ℂ, gaussSum (χ.dir z)⁻¹ ZMod.stdAddChar =
      ∏ _z ∈ primitiveRoots n ℂ, (Real.sqrt q.val : ℂ) := by
  have hp := q.prop.pos
  have hr : (Real.sqrt q.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hs : (Real.sqrt q.val : ℂ)^2 = q.val := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q.val)
  rw [← div_eq_one_iff_eq (Finset.prod_ne_zero_iff.mpr (fun _ _ => hr)),
    ← Finset.prod_div_distrib]
  refine Finset.prod_involution (fun z _ => z⁻¹) ?_ ?_ ?_ (fun z _ => inv_inv z)
    <;> simp only [mem_primitiveRoots χ.pos]
  · intro z hz
    rw [div_mul_div_comm, χ.dir_inv hz.pow_eq_one, inv_inv,
      χ.gauss_mul hz.pow_eq_one (hz.ne_one hn), ← sq, hs, div_self
        (by exact_mod_cast hp.ne' : (q.val : ℂ) ≠ 0)]
  · intro z hz h he
    have hψ := χ.dir_ne hz.pow_eq_one (hz.ne_one hn)
    have hi := (χ.dir_inv hz.pow_eq_one).symm
    rw [he] at hi
    have ho : Odd q.val := q.prop.odd_of_ne_two (by have := χ.lt; omega)
    have hsq (u : (ZMod q.val)ˣ) : χ.dir z u * χ.dir z u = 1 := by
      rw [← MulChar.mul_apply, show χ.dir z * χ.dir z = 1 from
        (by nth_rw 1 [← hi]; exact inv_mul_cancel _), MulChar.one_apply u.isUnit]
    have hpos : 0 ≤ (gaussSum (χ.dir z) ZMod.stdAddChar).re :=
      quad_nonneg (d := ⟨_,hp⟩) q.prop ho _ hψ hsq
    apply h
    rw [hi, div_eq_one_iff_eq hr]
    have e := χ.gauss_mul hz.pow_eq_one (hz.ne_one hn)
    rw [hi, ← sq, ← hs, sq_eq_sq_iff_eq_or_eq_neg] at e
    refine e.resolve_right fun h => ?_
    rw [h, Complex.neg_re, Complex.ofReal_re, neg_nonneg] at hpos
    exact (lt_irrefl (0:ℝ)) ((show 0 < Real.sqrt q.val by positivity).trans_le hpos)
  · exact fun _ hz => hz.inv

section

variable (A : AV ℚ)

theorem V_ne_iff :
    χ.V A.spec ≠ 0 ↔ ∀ z : ℂ, IsPrimitiveRoot z n → χ.L A.spec z ≠ 0 := by
  have hp := q.prop.pos
  have hr : (Real.sqrt q.val : ℂ)^A.spec.dim ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [V, Finset.prod_ne_zero_iff, A.spec_period]
  simp only [mem_primitiveRoots χ.pos, Ne, div_eq_zero_iff, mul_eq_zero, hr, false_or,
    Complex.ofReal_eq_zero, A.period_pos.ne', or_false]

theorem theta_eq_zero {z : ℂ} (hz : z^n = 1) (hz' : z ≠ 1) :
    χ.theta A.spec z = 0 ↔ χ.L A.spec z = 0 := by
  have h : gaussSum (χ.dir z)⁻¹ ZMod.stdAddChar ≠ 0 :=
    left_ne_zero_of_mul (by rw [χ.gauss_mul hz hz']; exact_mod_cast q.prop.ne_zero)
  rw [theta, A.spec_period, div_eq_zero_iff, Complex.ofReal_eq_zero,
    or_iff_left A.period_pos.ne', mul_eq_zero, or_iff_right h]

theorem prod_theta (hn : 1 < n) (hA : A.dim = 1) :
    ∏ z ∈ primitiveRoots n ℂ, χ.theta A.spec z = χ.V A.spec := by
  simp only [theta, V, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    prod_gauss χ hn, A.spec_dim, hA, pow_one]

end

variable (A : Abelian.Points ℚ)

theorem theta_lower {m : ℕ} (h : m ∣ n) {z : ℂ} (hz : z^m = 1) :
    (χ.lower h).theta A z = χ.theta A z := by
  rw [theta, theta, L, L, dir_lower _ _ hz, geo_lower _ _ hz]

variable {χ A} in
theorem IsTheta.lower {m : ℕ} {Θ : Polynomial ℤ} (hΘ : χ.IsTheta A Θ) (h : m ∣ n) :
    (χ.lower h).IsTheta A Θ := by
  refine ⟨hΘ.1, fun z hz hz' => ?_⟩
  rw [theta_lower χ A h hz, hΘ.2 z (pow_one_of_lower h hz) hz']

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.BasicImpl
