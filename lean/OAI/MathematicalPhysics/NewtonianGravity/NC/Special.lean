module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

open scoped FastNormed

variable {κ α β A B E F : Type} {S : Late κ α} {T : Late κ β}
variable [Encode A] [Encode B]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

namespace Cheap

theorem lipschitz {x : α → E} (hx : Cheap S x) {f : E → F} {c : NNReal}
    (hl : LipschitzWith c f) (hn : NCOn f Set.univ) :
    Cheap S (fun a => f (x a)) := by
  have hm : S.Moderate (fun a => f (x a)) :=
    (.of_dist (.const (f 0)) ((Late.Moderate.const (c : ℝ)).mul hx.moderate.norm)
      (Eventually.of_forall fun a => by
        simpa only [dist_zero_left] using hl.dist_le_mul 0 (x a)))
  refine transfer (Free.const 0) hx hm fun _ he =>
    ⟨_, he.of_le_mul (.const (c : ℝ)) (Eventually.of_forall fun _ => hl.dist_le_mul ..),
      Eventually.of_forall fun _ _ _ _ h => hn h (Eventually.of_forall fun _ => trivial)⟩

variable {x : α → ℝ}

@[nc] theorem real_pi : Cheap S (fun _ => Real.pi) :=
  const (by intro _ _; exact RunsR.real_pi)

@[nc] theorem sin (hx : Cheap S x) : Cheap S (fun a => Real.sin (x a)) :=
  hx.lipschitz Real.lipschitzWith_sin (fun _ _ _ h _ => h.sin)

@[nc] theorem cos (hx : Cheap S x) : Cheap S (fun a => Real.cos (x a)) :=
  hx.lipschitz Real.lipschitzWith_cos (fun _ _ _ h _ => h.cos)

@[nc] theorem arctan (hx : Cheap S x) : Cheap S (fun a => Real.arctan (x a)) := by
  refine hx.lipschitz (c := 1) ?_ (fun _ _ _ h _ => h.arctan)
  refine lipschitzWith_of_nnnorm_deriv_le Real.differentiable_arctan (fun t => ?_)
  have h : 1 ≤ 1 + t ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  rw [Real.deriv_arctan]
  change ‖1 / (1 + t ^ 2)‖ ≤ 1
  rw [one_div, Real.norm_of_nonneg (inv_nonneg_of_nonneg (zero_le_one.trans h))]
  exact inv_le_one_of_one_le₀ h

private theorem sqrt_step {t u r : ℝ} (hr : 0 ≤ r) (h : t - u ≤ r ^ 2) :
    √t - √u ≤ r := by
  refine sub_le_iff_le_add'.mpr (Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) hr, ?_⟩)
  rw [add_sq, Real.sq_sqrt']
  exact (sub_le_iff_le_add'.mp h).trans (add_le_add
    ((le_max_left ..).trans (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hr))) le_rfl)

@[nc] theorem sqrt (hx : Cheap S x) : Cheap S (fun a => √(x a)) := by
  obtain ⟨_, hy, he⟩ := hx.shadow
  refine of_shadow ?_ (show FreeR _ _ from fun r hr => (hy r hr).mono fun _ h => h.sqrt) ?_
  · obtain ⟨d, hd⟩ := hx.moderate
    refine ⟨d / 2, hd.mono fun a h => ?_⟩
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨(S.pow_pos ..).le, (le_abs_self _).trans (h.trans ?_)⟩
    rw [sq, ← Real.rpow_add (S.L_pos a), add_halves]
  · intro p
    refine (he.bound (-p + -p)).mono fun a h => ?_
    rw [Real.rpow_add (S.L_pos a), ← sq, Real.dist_eq, abs_sub_le_iff] at h
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨sqrt_step (S.pow_pos ..).le h.1, sqrt_step (S.pow_pos ..).le h.2⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Coord V] [NCInner V]

@[nc 200] theorem norm {v : α → V} (hv : Cheap S v) : Cheap S (fun a => ‖v a‖) :=
  hv.norm_of_nc (fun _ _ _ h _ => h.norm)

@[nc] theorem innerL : Cheap S (fun _ => innerL V) :=
  const NCInner.inner

@[nc] theorem inner {v w : α → V} (hv : Cheap S v) (hw : Cheap S w) :
    Cheap S (fun a => inner ℝ (v a) (w a)) :=
  (innerL.clm_apply hv).clm_apply hw

end Cheap

/-! ## Exponential -/

variable {x y : α → ℝ}

private theorem exp_step {t u : ℝ} (h : dist t u ≤ 1) :
    dist (Real.exp t) (Real.exp u) ≤ (Real.exp t * 2) * dist t u := by
  have he : Real.exp u - Real.exp t = Real.exp t * (Real.exp (u - t) - 1) := by
    rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
  rw [dist_comm, Real.dist_eq, he, abs_mul, abs_of_pos (Real.exp_pos t), mul_assoc,
    dist_comm, Real.dist_eq]
  exact mul_le_mul_of_nonneg_left
    (Real.abs_exp_sub_one_le ((dist_comm ..).trans_le h)) (Real.exp_pos t).le

theorem Late.Near.exp (he : S.Near x y)
    (hm : S.Moderate (fun a => Real.exp (x a))) :
    S.Near (fun a => Real.exp (x a)) (fun a => Real.exp (y a)) :=
  he.of_le_mul (hm.mul (.const 2))
    ((he.le_safe (.const zero_lt_one)).mono fun _ h => exp_step h)

namespace Cheap

@[nc] theorem exp (hx : Cheap S x)
    (hm : S.Moderate (fun a => Real.exp (x a))) :
    Cheap S (fun a => Real.exp (x a)) := by
  obtain ⟨_, hy, he⟩ := hx.shadow
  have he' := he.exp hm
  exact of_shadow hm (fun r hr =>
    ((hy r hr).and (hm.near he').fiber).mono fun _ h => h.1.exp h.2) he'

@[nc 1100] theorem cexp_I (hx : Cheap S x) :
    Cheap S (fun a => Complex.exp (x a * Complex.I)) :=
  (hx.cos.ofReal.add (hx.sin.ofReal.mul I)).congr (Eventually.of_forall fun _ => by
    dsimp only; rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.exp_mul_I])

@[nc] theorem cexp {z : α → ℂ} (hz : Cheap S z)
    (hm : S.Moderate (fun a => Real.exp (z a).re)) :
    Cheap S (fun a => Complex.exp (z a)) :=
  ((hz.re.exp hm).ofReal.mul hz.im.cexp_I).congr (Eventually.of_forall fun _ => by
    dsimp only; rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im])

end Cheap

/-! ## Logarithm -/

private theorem log_bound {t : ℝ} (ht : 0 < t) : ‖Real.log t‖ ≤ t + t⁻¹ := by
  have hi := inv_pos.mpr ht
  have h₁ := Real.log_le_sub_one_of_pos ht
  have h₂ := Real.log_le_sub_one_of_pos hi
  rw [Real.log_inv] at h₂
  rw [Real.norm_eq_abs, abs_le, neg_le]
  exact ⟨h₂.trans ((sub_le_self _ zero_le_one).trans (le_add_of_nonneg_left ht.le)),
    h₁.trans ((sub_le_self _ zero_le_one).trans (le_add_of_nonneg_right hi.le))⟩

private theorem log_sub {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    Real.log t - Real.log u ≤ (u⁻¹ + t⁻¹) * dist t u := by
  rw [← Real.log_div ht.ne' hu.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ht hu)).trans ?_
  have he : t / u - 1 = u⁻¹ * (t - u) := by rw [mul_sub, inv_mul_cancel₀ hu.ne', div_eq_inv_mul]
  rw [he]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg_of_nonneg hu.le)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg_of_nonneg ht.le)) (abs_nonneg _))

private theorem log_step {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    dist (Real.log t) (Real.log u) ≤ (u⁻¹ + t⁻¹) * dist t u := by
  rw [Real.dist_eq, abs_sub_le_iff]
  refine ⟨log_sub ht hu, ?_⟩
  rw [add_comm, dist_comm]
  exact log_sub hu ht

theorem Late.Moderate.log_pos (hm : S.Moderate x) (hs : S.Safe x) :
    S.Moderate (fun a => Real.log (x a)) :=
  (hm.add hs.moderate_inv).of_le (hs.pos.mono fun _ h => log_bound h)

theorem Late.Near.log_pos (he : S.Near x y) (hs : S.Safe x) :
    S.Near (fun a => Real.log (x a)) (fun a => Real.log (y a)) := by
  have hs' := hs.near he
  exact he.of_le_mul (hs'.moderate_inv.add hs.moderate_inv)
    ((hs.pos.and hs'.pos).mono fun _ t => log_step t.1 t.2)

theorem Cheap.log_pos (hx : Cheap S x) (hs : S.Safe x) :
    Cheap S (fun a => Real.log (x a)) := by
  obtain ⟨_, hy, he⟩ := hx.shadow
  exact of_shadow (hx.moderate.log_pos hs)
    (fun r hr => ((hy r hr).and (hs.near he).fiber).mono fun _ t => t.1.log_pos t.2)
    (he.log_pos hs)

@[nc] theorem Cheap.log (hx : Cheap S x) (hs : S.Safe (fun a => |x a|)) :
    Cheap S (fun a => Real.log (x a)) :=
  (hx.abs.log_pos hs).congr (Eventually.of_forall fun _ => Real.log_abs _)

@[nc 1100] theorem Cheap.log_const {c : ℝ} (hc : Cheap S (fun _ => c)) :
    Cheap S (fun _ => Real.log c) := by
  by_cases h : c = 0
  · rw [h, Real.log_zero]
    exact zero
  exact hc.log (.const (abs_pos.mpr h))

/-! ## Real powers -/

theorem Late.Moderate.rpow_const (hm : S.Moderate x) (hs : S.Safe x) (c : ℝ) :
    S.Moderate (fun a => x a ^ c) := by
  rcases le_total 0 c with hc | hc
  · obtain ⟨d, hd⟩ := hm
    refine ⟨d * c, (hd.and hs.pos).mono fun a t => ?_⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg t.2.le _), Real.rpow_mul (S.L_pos a).le]
    exact Real.rpow_le_rpow t.2.le ((le_abs_self _).trans t.1) hc
  · obtain ⟨d, hd⟩ := hs
    refine ⟨d * c, hd.mono fun a t => ?_⟩
    have hp := S.pow_pos a d
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hp.le.trans t) _), Real.rpow_mul (S.L_pos a).le]
    exact Real.rpow_le_rpow_of_nonpos hp t hc

namespace Cheap

@[nc] theorem rpow (hx : Cheap S x) (hy : Cheap S y) (hs : S.Safe x)
    (hm : S.Moderate (fun a => x a ^ y a)) :
    Cheap S (fun a => x a ^ y a) := by
  have he : (fun a => x a ^ y a) =ᶠ[S.l] (fun a => Real.exp (Real.log (x a) * y a)) :=
    hs.pos.mono fun _ t => Real.rpow_def_of_pos t _
  exact (((hx.log_pos hs).mul hy).exp (hm.congr he)).congr he.symm

@[nc 1100] theorem rpow_const (hx : Cheap S x) {c : ℝ} (hc : Cheap S (fun _ => c))
    (hs : S.Safe x) : Cheap S (fun a => x a ^ c) :=
  hx.rpow hc hs (hx.moderate.rpow_const hs c)

theorem L_rpow (hy : Cheap S y) (c : ℝ) (h : ∀ᶠ a in S.l, y a ≤ c) :
    Cheap S (fun a => S.L a ^ y a) :=
  L.rpow hy ⟨0, Eventually.of_forall fun a =>
    (Real.rpow_zero _).trans_le (S.one_le_L a)⟩
    ⟨c, h.mono fun a ha =>
      (Real.norm_of_nonneg (S.pow_pos a _).le).trans_le (S.pow_mono a ha)⟩

end Cheap

@[nc] theorem Late.Safe.L : S.Safe S.L :=
  ⟨0, Eventually.of_forall fun a => (Real.rpow_zero _).trans_le (S.one_le_L a)⟩

end OAI.MathematicalPhysics.NewtonianGravity.NC
