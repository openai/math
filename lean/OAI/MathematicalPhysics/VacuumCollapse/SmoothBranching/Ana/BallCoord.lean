module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Ball
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Coordinate lemmas and Gaussian examples

For the real smooth and tube balls in the analytic correction (Zd4).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise ContDiff

variable {q r a : ℝ}

section Coordinates

variable {E E' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {ι : Type} [Fintype ι]

namespace CBall

variable {k : ℕ}

theorem fst {f : V 3 → E × E'} (h : CBall q k f a) :
    CBall q k (fun x => (f x).1) a :=
  h.clm₁ (.fst ℝ E E') (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    (norm_fst_le x).trans_eq (one_mul _).symm)

theorem snd {f : V 3 → E × E'} (h : CBall q k f a) :
    CBall q k (fun x => (f x).2) a :=
  h.clm₁ (.snd ℝ E E') (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    (norm_snd_le x).trans_eq (one_mul _).symm)

theorem apply {f : V 3 → ι → E} (h : CBall q k f a) (i : ι) :
    CBall q k (fun x => f x i) a :=
  h.clm₁ (.proj i) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    (norm_le_pi_norm x i).trans_eq (one_mul _).symm)

private theorem jle {f : V 3 → E} (h : CBall q k f a) (x) :
    jnorm k f x ≤ a / wt q x :=
  jnorm_le_iff.mpr fun _ hi => (le_div_iff₀' (wt_pos _ _)).mpr (h.bound _ hi x)

private theorem viaJ {f : V 3 → E} (hs : ContDiff ℝ ∞ f)
    (hb : ∀ x, ContDiffAt ℝ k f x → jnorm k f x ≤ a / wt q x) :
    CBall q k f a :=
  ⟨hs, fun _ hi x => (le_div_iff₀' (wt_pos _ _)).mp <|
    jnorm_le_iff.mp (hb x (hs.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))) _ hi⟩

theorem prod {f : V 3 → E} {g : V 3 → E'} (h : CBall q k f a) (h' : CBall q k g a) :
    CBall q k (fun x => (f x, g x)) a :=
  viaJ (h.smooth.prodMk h'.smooth) fun x hs =>
    (jnorm_prod hs).trans_le (max_le (h.jle x) (h'.jle x))

theorem pi [Nonempty ι] {f : V 3 → ι → E} (h : ∀ i, CBall q k (fun x => f x i) a) :
    CBall q k f a :=
  viaJ (contDiff_pi.mpr fun i => (h i).smooth) fun x hs =>
    (jnorm_pi_le_iff hs (div_nonneg (h (Classical.ofNonempty)).nonneg (wt_nonneg _ _))).mpr
      fun i => (h i).jle x

theorem entry {f : V 3 → Mat 3 3} (h : CBall q k f a) (i j : Fin 3) :
    CBall q k (fun x => f x i j) a :=
  let h' : CBall q k (fun x i j => f x i j) a := h
  (h'.apply i).apply j

theorem mat {f : V 3 → Mat 3 3} (h : ∀ i j, CBall q k (fun x => f x i j) a) :
    CBall q k f a :=
  show CBall q k (fun x i j => f x i j) a from pi fun i => pi (h i)

end CBall

variable {F F' : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
  {e : Emb E F} {e' : Emb E' F'}

namespace TBall

theorem fst {f : V 3 → E × E'} (h : TBall (e.prod e') q r f a) :
    TBall e q r (fun x => (f x).1) a :=
  h.clm₁ Prod.fst (.fst ℂ F F') (fun _ => rfl)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
      (norm_fst_le x).trans_eq (one_mul _).symm)

theorem snd {f : V 3 → E × E'} (h : TBall (e.prod e') q r f a) :
    TBall e' q r (fun x => (f x).2) a :=
  h.clm₁ Prod.snd (.snd ℂ F F') (fun _ => rfl)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
      (norm_snd_le x).trans_eq (one_mul _).symm)

theorem apply {f : V 3 → ι → E} (h : TBall (e.pi ι) q r f a) (i : ι) :
    TBall e q r (fun x => f x i) a :=
  h.clm₁ (· i) (.proj i) (fun _ => rfl)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
      (norm_le_pi_norm x i).trans_eq (one_mul _).symm)

theorem prod {f : V 3 → E} {g : V 3 → E'} (h : TBall e q r f a) (h' : TBall e' q r g a) :
    TBall (e.prod e') q r (fun x => (f x, g x)) a := by
  obtain ⟨u, hu, bu⟩ := h.ext
  obtain ⟨v, hv, bv⟩ := h'.ext
  refine ⟨h.pos, fun z => (u z, v z), ⟨fun x => Prod.ext (hu.eq x) (hv.eq x),
    hu.diff.prodMk hv.diff⟩, fun z hz => ?_⟩
  rw [← le_div_iff₀' (wt_pos _ _), Prod.norm_def]
  exact max_le ((le_div_iff₀' (wt_pos _ _)).mpr (bu z hz))
    ((le_div_iff₀' (wt_pos _ _)).mpr (bv z hz))

theorem pi [Nonempty ι] {f : V 3 → ι → E} (h : ∀ i, TBall e q r (fun x => f x i) a) :
    TBall (e.pi ι) q r f a := by
  choose u hu bu using fun i => (h i).ext
  have h₀ := h Classical.ofNonempty
  refine ⟨h₀.pos, fun z i => u i z, ⟨fun x => funext fun i => (hu i).eq x,
    differentiableOn_pi.mpr fun i => (hu i).diff⟩, fun z hz => ?_⟩
  rw [← le_div_iff₀' (wt_pos _ _)]
  exact (pi_norm_le_iff_of_nonneg (div_nonneg h₀.nonneg (wt_nonneg _ _))).mpr
    fun i => (le_div_iff₀' (wt_pos _ _)).mpr (bu i z hz)

theorem entry {f : V 3 → Mat 3 3} (h : TBall embMat q r f a) (i j : Fin 3) :
    TBall embR q r (fun x => f x i j) a :=
  let h' : TBall ((embR.pi _).pi _) q r (fun x i j => f x i j) a := h
  (h'.apply i).apply j

theorem mat {f : V 3 → Mat 3 3} (h : ∀ i j, TBall embR q r (fun x => f x i j) a) :
    TBall embMat q r f a :=
  show TBall ((embR.pi _).pi _) q r (fun x i j => f x i j) a from
    pi fun i => pi (h i)

end TBall

namespace TBound

theorem fst {f : V 3 → E × E'} (h : TBound (e.prod e') q f) :
    TBound e q (fun x => (f x).1) :=
  let ⟨_, _, h⟩ := h; h.fst.toTBound

theorem snd {f : V 3 → E × E'} (h : TBound (e.prod e') q f) :
    TBound e' q (fun x => (f x).2) :=
  let ⟨_, _, h⟩ := h; h.snd.toTBound

theorem apply {f : V 3 → ι → E} (h : TBound (e.pi ι) q f) (i : ι) :
    TBound e q (fun x => f x i) :=
  let ⟨_, _, h⟩ := h; (h.apply i).toTBound

theorem prod {f : V 3 → E} {g : V 3 → E'} (h : TBound e q f) (h' : TBound e' q g) :
    TBound (e.prod e') q (fun x => (f x, g x)) := by
  obtain ⟨_, ⟨_, h⟩, _, h'⟩ := (h.eventually_ball.and h'.eventually_ball).exists
  exact ((h.mono (le_max_left ..)).prod (h'.mono (le_max_right ..))).toTBound

open Filter
open scoped Topology

theorem pi {f : V 3 → ι → E} (h : ∀ i, TBound e q (fun x => f x i)) :
    TBound (e.pi ι) q f := by
  cases isEmpty_or_nonempty ι
  · rw [show f = 0 by ext x i; exact isEmptyElim i]
    exact zero
  · have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∃ a, TBall e q r (fun x => f x i) a :=
      eventually_all.mpr fun i => (h i).eventually_ball
    obtain ⟨r, hr⟩ := he.exists
    choose a ha using hr
    obtain ⟨b, hb⟩ := Finite.exists_le a
    exact ⟨r, b, TBall.pi fun i => (ha i).mono (hb i)⟩

theorem entry {f : V 3 → Mat 3 3} (h : TBound embMat q f) (i j : Fin 3) :
    TBound embR q (fun x => f x i j) :=
  let h' : TBound ((embR.pi _).pi _) q (fun x i j => f x i j) := h
  (h'.apply i).apply j

theorem mat {f : V 3 → Mat 3 3} (h : ∀ i j, TBound embR q (fun x => f x i j)) :
    TBound embMat q f :=
  show TBound ((embR.pi _).pi _) q (fun x i j => f x i j) from
    pi fun i => pi (h i)

end TBound

end Coordinates

/-! ## Gaussians -/

def cSq (z : Vc) : ℂ := ∑ i, z i ^ 2

def cwt (q : ℝ) (z : Vc) : ℂ := Complex.exp (q * cSq z)

theorem cSq_cpx (x) : cSq (cpx x) = rSq x := by
  simp [cSq, rSq, cpx_apply]

theorem re_cSq (z) : (cSq z).re = rSq (real z) - rSq (imag z) := by
  simp [cSq, rSq, real_apply, imag_apply, pow_two, Finset.sum_sub_distrib]

theorem cwt_cpx (q x) : cwt q (cpx x) = wt q x := by
  simp [cwt, wt, cSq_cpx]

theorem norm_cwt (q z) : ‖cwt q z‖ = Real.exp (q * (rSq (real z) - rSq (imag z))) := by
  simp [cwt, Complex.norm_exp, re_cSq]

theorem differentiable_cSq : Differentiable ℂ cSq := by
  unfold cSq
  simp only [pow_two]
  exact Differentiable.fun_sum fun i _ => (differentiable_apply i).mul (differentiable_apply i)

theorem differentiable_cwt (q) : Differentiable ℂ (cwt q) :=
  (differentiable_cSq.const_mul _).cexp

theorem rSq_imag_le {z} (hz : z ∈ tube r) : rSq (imag z) ≤ 3 * r ^ 2 :=
  (rSq_le _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (show ‖imag z‖ < r from hz).le _) (by norm_num))

theorem tBall_wt (q : ℝ) (hr : 0 < r) : ∃ a, TBall embR (-q) r (wt q) a := by
  refine ⟨Real.exp (|-q| * (3 * r ^ 2)), hr, cwt q,
    ⟨cwt_cpx q, (differentiable_cwt q).differentiableOn⟩, fun z hz => ?_⟩
  rw [wt, norm_cwt, ← Real.exp_add, neg_mul, mul_sub, ← add_sub_assoc,
    neg_add_cancel, zero_sub, ← neg_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul (le_abs_self _) (rSq_imag_le hz)
    (rSq_nonneg _) (abs_nonneg _))

theorem tBound_wt (q : ℝ) : TBound embR (-q) (wt q) :=
  ⟨1, tBall_wt q zero_lt_one⟩

/-! ## Coordinates -/

theorem wt_mul_rSq_le (hq : q < 0) (x) : wt q x * rSq x ≤ 1 / -q := by
  rw [le_div_iff₀' (neg_pos.mpr hq), mul_left_comm]
  calc
    _ ≤ wt q x * wt (-q) x := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (wt_nonneg _ _)
    _ = _ := by rw [← wt_add, add_neg_cancel, wt_zero]

theorem norm_le_rSq_add_one (x) : ‖x‖ ≤ rSq x + 1 :=
  have h (y : ℝ) : y ≤ y ^ 2 + 1 := by linarith [sq_nonneg (y - 1 / 2)]
  (h _).trans (add_le_add_left (norm_sq_le_rSq x) _)

theorem tBall_id (hq : q < 0) (hr : 0 < r) : ∃ a, TBall embV q r id a := by
  refine ⟨1 / -q + (1 + r), hr, id, ⟨fun _ => rfl, differentiableOn_id⟩, fun z hz => ?_⟩
  have he : ‖id z‖ ≤ rSq (real z) + (1 + r) := by
    have h := norm_add_le (cpx (real z)) (Complex.I • cpx (imag z))
    rw [cpx_real_add_imag, norm_smul, Complex.norm_I, one_mul, embV.norm_coe, embV.norm_coe] at h
    rw [← add_assoc]
    exact h.trans (add_le_add (norm_le_rSq_add_one _) (le_of_lt hz))
  refine (mul_le_mul_of_nonneg_left he (wt_nonneg _ _)).trans ?_
  rw [mul_add]
  exact add_le_add (wt_mul_rSq_le hq _) (mul_le_of_le_one_left (add_nonneg zero_le_one hr.le)
    ((wt_mono hq.le _).trans_eq (wt_zero _)))

theorem tBall_coord (hq : q < 0) (hr : 0 < r) (i : Fin 3) :
    ∃ a, TBall embR q r (fun x => x i) a :=
  let ⟨a, h⟩ := tBall_id hq hr; ⟨a, h.apply i⟩

theorem tBound_coord (hq : q < 0) (i : Fin 3) : TBound embR q (fun x => x i) :=
  ⟨1, tBall_coord hq zero_lt_one i⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
