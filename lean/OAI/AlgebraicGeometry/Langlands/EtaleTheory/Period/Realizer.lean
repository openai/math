module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Quotients
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Jet
public import OAI.ArithmeticGeometry.Langlands.Sen.Zeta

/-! Interface to the prismatic period-ring input. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

open ArithmeticGeometry.Langlands.Sen

variable {p : ℕ} [Fact p.Prime]

def rot (g : Gp p) : Inte p →+* Inte p :=
  unitBall.map g.toRingEquiv.toRingHom fun x => by
    change ‖g • x‖ ≤ ‖x‖
    apply le_of_eq
    simpa only [smul_zero, dist_zero_right] using dist_smul g x 0

lemma rot_coeff (g : Gp p) (x) : rot g (coeff p x) = coeff p x := by
  apply Subtype.ext
  change g (coeff p x).val = _
  rw [coe_coeff, g.commutes]

lemma rot_one : rot (1 : Gp p) = RingHom.id _ := by ext; rfl

def root (p : ℕ) [Fact p.Prime] (n : ℕ) : Inte p :=
  ⟨zeta p n, by
    rw [mem_unitBall, ← pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one
      (pow_ne_zero n (Fact.out : p.Prime).ne_zero), ← norm_pow,
      (zeta_primitive ..).pow_eq_one, norm_one, one_pow]⟩

lemma root_pow (n : ℕ) : root p n ^ p ^ n = 1 :=
  Subtype.ext (zeta_primitive p n).pow_eq_one

variable [PeriodRings] [PeriodRingModel]

/-- A prism with a period-ring realization. -/
structure Realizer (p : ℕ) [Fact p.Prime] extends Prism p where
  complete : toPrism.Complete
  ι : B →+* BdRPlus p
  ι_σ (x : ℤ_[p]) : ι (σ x) = algebraMap ℚ_[p] _ x
  θ_ι (x) : BdRPlus.theta p (ι x) = (θ x).val
  act (g : Gp p) : B →+* B
  act_one : act 1 = RingHom.id _
  ι_act (g : Gp p) (x) : ι (act g x) = g • ι x
  μ : B
  associate : Associated (ι μ) (BdRPlus.t p)
  rootLift (n : ℕ) : ∃ x, θ x = inc p (root p n) ∧ x ^ p ^ n - 1 = μ

namespace Realizer

variable (r : Realizer p)

lemma act_σ (g : Gp p) (x) : r.act g (r.σ x) = r.σ x := by
  have := r.complete.adic
  refine Glass.ext p r.B (fun n => ?_)
  exact DFunLike.congr_fun
    (nil_ext ⟨_, Glass.power p r.B n⟩ ((Glass.mk p r.B n).comp ((r.act g).comp r.σ))
      ((Glass.mk ..).comp r.σ)) x

lemma θ_act (g : Gp p) (x) : (r.θ (r.act g x)).val = g • (r.θ x).val := by
  rw [← θ_ι, ι_act, BdRPlus.theta_smul, θ_ι]

lemma act_ξ (g : Gp p) : r.ξ ∣ r.act g r.ξ := by
  rw [← r.ker]
  apply Subtype.ext
  rw [θ_act, r.θ_ξ]
  exact smul_zero g

lemma ι_ξ : BdRPlus.t p ∣ r.ι r.ξ := by
  rw [← (BdRPlus.dvr p).eq_zero_iff, θ_ι, r.θ_ξ]
  rfl

open Inf

lemma theta_act (g : Gp p) {m n : ℕ} (h : m ≤ n) (x) :
    r.theta m (r.act g x) =
      Red.push _ _ (rot g) (rot_coeff g) (pow_dvd_pow _ h) (r.theta n x) := by
  let a : IntC p →+* IntC p :=
    unitBall.map (MulSemiringAction.toRingHom _ _ g) fun y => by
      change ‖g • y‖ ≤ ‖y‖
      apply le_of_eq
      simpa only [smul_zero, dist_zero_right] using dist_smul g y 0
  have e : (reduceC p m).comp a =
      (Red.push (coeff p) _ (rot g) (rot_coeff g) (pow_dvd_pow _ h)).comp (reduceC p n) := by
    refine inc_ext (red_nil m _) _ _ fun y => ?_
    have : a (inc p y) = inc p (rot g y) := Subtype.ext (Cp.smul_algebraMap p g _)
    rw [RingHom.comp_apply, this, reduce_inc, RingHom.comp_apply, reduce_inc]
    rfl
  rw [RingHom.comp_apply, show r.θ (r.act g x) = a (r.θ x) from Subtype.ext (r.θ_act g x)]
  exact DFunLike.congr_fun e _

abbrev rain {d e m n : ℕ} (h : e ≤ d) (l : m ≤ n) (g : Gp p) :
    r.Q d n →+* r.Q e m :=
  r.changeQ h l (r.act g) (r.act_ξ g)

lemma rain_q {d e m n : ℕ} (h : e ≤ d) (l : m ≤ n) (g : Gp p) (x) :
    r.rain h l g (r.q d n x) = r.q e m (r.act g x) :=
  r.change_q ..

lemma rain_step (d n : ℕ) :
    r.rain (le_refl d) (Nat.le_succ n) 1 = Glass.step p _ n := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x,rfl⟩ := r.q_surj d (n+1) x
  rw [rain_q, r.step_q, r.act_one, RingHom.id_apply]

def realize (d : ℕ) : r.Obj d →+* J p d :=
  r.objLift d ((J.mk p d).toRingHom.comp r.ι) (by
    change J.mk p d (r.ι r.ξ) ^ d = 0
    rw [← map_pow, J.mk_zero]
    exact pow_dvd_pow_of_dvd (ι_ξ r) _)

lemma realize_obj (d : ℕ) (x) : r.realize d (r.obj d x) = J.mk p d (r.ι x) :=
  r.lift_obj ..

lemma realize_σ (d : ℕ) (x : ℤ_[p]) :
    r.realize d (r.obj d (r.σ x)) = algebraMap ℚ_[p] _ x := by
  rw [realize_obj, ι_σ, AlgHom.commutes]

end Realizer
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
