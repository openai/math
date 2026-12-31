module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Directional
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force

open Function Symp
open scoped ComplexConjugate ContDiff

theorem isSymp_form : IsSymp form := by
  have h : IsSymp (std 3) := (isSymp_canon _).pull (pcIso 3).bijective
  exact h.pull pcSplit.symm.bijective

lemma form_vh (H : Space → ℝ) (z : Space) :
    form (vh H z) = fderiv ℝ H z :=
  isSymp_form.apply_inverse _

lemma vh_eq {H : Space → ℝ} {z v : Space}
    (h : ∀ u, form v u = fderiv ℝ H z u) :
    vh H z = v :=
  isSymp_form.ext_right fun u => by rw [form_vh, h]

section Coordinates

variable (i : Fin 2)

open ContinuousLinearMap in
def posL : ℝ →L[ℝ] Plane :=
  inl ℝ _ _ ∘L single ℝ (fun _ => ℝ) i

open ContinuousLinearMap in
def momL : ℝ →L[ℝ] Plane :=
  inr ℝ _ _ ∘L single ℝ (fun _ => ℝ) i

lemma posL_apply (d : ℝ) : posL i d = pos i d := rfl
lemma momL_apply (d : ℝ) : momL i d = mom i d := rfl

@[simp] lemma pos_zero : pos i 0 = 0 := map_zero (posL i)
@[simp] lemma mom_zero : mom i 0 = 0 := map_zero (momL i)

lemma pos_add (a b : ℝ) : pos i (a + b) = pos i a + pos i b := map_add (posL i) ..
lemma mom_add (a b : ℝ) : mom i (a + b) = mom i a + mom i b := map_add (momL i) ..

lemma pos_mul (a b : ℝ) : pos i (a * b) = a • pos i b := map_smul (posL i) a b
lemma mom_mul (a b : ℝ) : mom i (a * b) = a • mom i b := map_smul (momL i) a b

lemma std_pos (a : ℝ) (z : Plane) : std 2 (pos i a) z = a * z.2 i := by
  simp only [std_apply, pos, single_dotProduct, dotProduct_zero, sub_zero]

lemma std_mom (a : ℝ) (z : Plane) : std 2 (mom i a) z = -(z.1 i * a) := by
  simp only [std_apply, mom, dotProduct_single, zero_dotProduct, zero_sub]

lemma std_neg_mom (a : ℝ) (z : Plane) : std 2 (-mom i a) z = z.1 i * a := by
  rw [map_neg, neg_apply, std_mom, neg_neg]

lemma std_sub_mom (v : Plane) (a : ℝ) (z : Plane) :
    std 2 (v - mom i a) z = std 2 v z + z.1 i * a := by
  rw [map_sub, sub_apply, std_mom, sub_neg_eq_add]

end Coordinates

variable {r : ℕ∞ω}

lemma contDiff_pos (i : Fin 2) : ContDiff ℝ r (pos i) := (posL i).contDiff
lemma contDiff_mom (i : Fin 2) : ContDiff ℝ r (mom i) := (momL i).contDiff

lemma contDiff_pos_coord (i : Fin 2) : ContDiff ℝ r (fun z : Plane => z.1 i) :=
  (contDiff_apply ℝ ℝ i).comp contDiff_fst

lemma contDiff_mom_coord (i : Fin 2) : ContDiff ℝ r (fun z : Plane => z.2 i) :=
  (contDiff_apply ℝ ℝ i).comp contDiff_snd

lemma contDiff_xCoord : ContDiff ℝ r xCoord := contDiff_pos_coord 0

/-! ## Planar steps -/

namespace Shear

variable (g : Shear)

theorem contDiff_H : ContDiff ℝ r g.H := by
  have hx := contDiff_pos_coord (r := r) 0
  have hp := contDiff_mom_coord (r := r) 0
  cases g
  · exact hx
  · exact hp
  · exact (hx.pow 2).div_const 2
  · exact (hp.pow 2).div_const 2
  · exact (hx.pow 3).div_const 3
  · exact hx.mul (contDiff_pos_coord 1)
  · exact hx.mul (contDiff_mom_coord 1)

theorem contDiff_X : ContDiff ℝ r g.X := by
  have hx := contDiff_pos_coord (r := r) 0
  have h := contDiff_mom (r := r) 0
  cases g <;> unfold X
  · exact contDiff_const
  · exact contDiff_const
  · exact (h.comp hx).neg
  · exact (contDiff_pos 0).comp (contDiff_mom_coord 0)
  · exact (h.comp (hx.pow 2)).neg
  · exact (h.comp (contDiff_pos_coord 1)).neg.sub ((contDiff_mom 1).comp hx)
  · exact ((contDiff_pos 1).comp hx).sub (h.comp (contDiff_mom_coord 1))

theorem contDiff_step : ContDiff ℝ r (uncurry g.step) :=
  contDiff_snd.add (contDiff_fst.smul (g.contDiff_X.comp contDiff_snd))

@[simp] theorem X_step (t : ℝ) (z : Plane) : g.X (g.step t z) = g.X z := by
  cases g <;> simp only [step, X, pos, mom, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, neg_zero, smul_zero, add_zero,
    Prod.fst_sub, Prod.snd_sub, sub_self, sub_zero, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, Pi.sub_apply, Pi.single_eq_of_ne zero_ne_one, Pi.single_eq_of_ne one_ne_zero]

@[simp] theorem step_zero (z : Plane) : g.step 0 z = z := by
  rw [step, zero_smul, add_zero]

theorem step_add (s t : ℝ) (z : Plane) :
    g.step (s + t) z = g.step t (g.step s z) := by
  rw [step, step, X_step, step, add_smul, add_assoc]

theorem hasDerivAt (t : ℝ) (z : Plane) :
    HasDerivAt (fun s => g.step s z) (g.X (g.step t z)) t := by
  rw [X_step]
  simpa only [one_smul] using!
    (((hasDerivAt_id' t).smul_const (g.X z)).const_add z)

end Shear

/-! ## Mixed steps -/

open Real (sinh cosh)

/-- The normal velocity (a reflection for unit parameter). -/
def anti (a n : ℂ) : ℂ := a * conj n

lemma anti_add (a m n : ℂ) : anti a (m + n) = anti a m + anti a n := by
  rw [anti, map_add, mul_add]
  rfl

lemma anti_smul (a : ℂ) (s : ℝ) (n : ℂ) : anti a (s • n) = s • anti a n := by
  have h : conj (s • n) = s • conj n := map_smul Complex.conjCLE s n
  rw [anti, h, mul_smul_comm]
  rfl

lemma anti_anti {a : ℂ} (ha : ‖a‖ = 1) (n : ℂ) : anti a (anti a n) = n := by
  rw [anti, anti, map_mul, starRingEnd_self_apply, ← mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ha, one_pow, Complex.ofReal_one, one_mul]

lemma conj_anti (a n : ℂ) : conj (anti a n) = conj a * n := by
  rw [anti, map_mul, starRingEnd_self_apply]

lemma Q_det (a n : ℂ) :
    Q a n = ((anti a n).re * n.im - n.re * (anti a n).im) / 2 := by
  rw [Q, pow_two, ← mul_assoc, ← conj_anti, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    neg_mul, ← sub_eq_add_neg, mul_comm _ n.re]

/-- The normal flow of `Q`. -/
def boost (a : ℂ) (s : ℝ) (n : ℂ) : ℂ := cosh s • n + sinh s • anti a n

@[simp] lemma boost_zero (a n : ℂ) : boost a 0 n = n := by
  rw [boost, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero]

section
variable {a : ℂ}

lemma anti_boost (ha : ‖a‖ = 1) (s : ℝ) (n : ℂ) :
    anti a (boost a s n) = cosh s • anti a n + sinh s • n := by
  rw [boost, anti_add, anti_smul, anti_smul, anti_anti ha]

lemma boost_add (ha : ‖a‖ = 1) (s t : ℝ) (n : ℂ) :
    boost a (s + t) n = boost a t (boost a s n) := by
  rw [add_comm, boost, Real.cosh_add, Real.sinh_add, boost, anti_boost ha, boost]
  simp only [smul_add, smul_smul, add_smul]
  abel

private lemma boost_det (c s : ℝ) (h : c^2 - s^2 = 1) (x y u v : ℝ) :
    (c*u + s*x) * (c*y + s*v) - (c*x + s*u) * (c*v + s*y) = u*y - x*v := by
  linear_combination (u*y - x*v)*h

lemma Q_boost (ha : ‖a‖ = 1) (s : ℝ) (n : ℂ) : Q a (boost a s n) = Q a n := by
  rw [Q_det, Q_det, anti_boost ha, boost]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    boost_det _ _ (Real.cosh_sq_sub_sinh_sq s)]

lemma boost_deriv (ha : ‖a‖ = 1) (x t : ℝ) (n : ℂ) :
    HasDerivAt (fun s => boost a (x * s) n) (x • anti a (boost a (x * t) n)) t := by
  have h : HasDerivAt (fun s => x * s) x t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul x
  rw [anti_boost ha, add_comm, smul_add, smul_smul, smul_smul, mul_comm x (sinh _),
    mul_comm x (cosh _)]
  exact (h.cosh.smul_const n).add (h.sinh.smul_const _)

end

lemma contDiff_Q₂ : ContDiff ℝ r (uncurry Q) := by
  have hconj : ContDiff ℝ r (fun z : ℂ × ℂ => conj z.1) :=
    Complex.conjCLE.contDiff.comp contDiff_fst
  exact (Complex.imCLM.contDiff.comp (hconj.mul (contDiff_snd.pow 2))).div_const 2

lemma contDiff_Q (a : ℂ) : ContDiff ℝ r (Q a) :=
  contDiff_Q₂.comp (contDiff_const.prodMk contDiff_id)

lemma contDiff_anti (a : ℂ) : ContDiff ℝ r (anti a) :=
  contDiff_const.mul Complex.conjCLE.contDiff

lemma contDiff_boost (a : ℂ) : ContDiff ℝ r (uncurry (boost a)) :=
  (contDiff_fst.cosh.smul contDiff_snd).add
    (contDiff_fst.sinh.smul ((contDiff_anti a).comp contDiff_snd))

lemma mixedStep_fst (a : ℂ) (t : ℝ) (z : Space) :
    (mixedStep a t z).1 = z.1 - t • mom 0 (Q a z.2) := by
  rw [← mom_mul]
  rfl

lemma mixedStep_snd (a : ℂ) (t : ℝ) (z : Space) :
    (mixedStep a t z).2 = boost a (xCoord z.1 * t) z.2 := rfl

lemma contDiff_mixedStep (a : ℂ) : ContDiff ℝ r (uncurry (mixedStep a)) := by
  have hz : ContDiff ℝ r (fun z : ℝ × Space => z.2) := contDiff_snd
  have ht : ContDiff ℝ r (fun z : ℝ × Space => z.1) := contDiff_fst
  have hp := hz.fst
  have hn := hz.snd
  have hpos := hp.sub ((contDiff_mom 0).comp (ht.mul ((contDiff_Q a).comp hn)))
  have hxt := (contDiff_xCoord.comp hp).mul ht
  have hboost := (contDiff_boost a).comp (hxt.prodMk hn)
  exact hpos.prodMk hboost

@[simp] lemma mixedStep_zero (a : ℂ) (z : Space) : mixedStep a 0 z = z := by
  refine Prod.ext ?_ ?_
  · rw [mixedStep_fst, zero_smul, sub_zero]
  · rw [mixedStep_snd, mul_zero, boost_zero]

@[simp] lemma xCoord_mixedStep (a : ℂ) (t : ℝ) (z : Space) :
    xCoord (mixedStep a t z).1 = xCoord z.1 := by
  simp only [xCoord, mixedStep, mom, Prod.fst_sub, Pi.sub_apply, Pi.zero_apply, sub_zero]

lemma mixedStep_add {a : ℂ} (ha : ‖a‖ = 1) (s t : ℝ) (z : Space) :
    mixedStep a (s + t) z = mixedStep a t (mixedStep a s z) := by
  refine Prod.ext ?_ ?_
  · rw [mixedStep_fst, mixedStep_fst, mixedStep_fst, mixedStep_snd, Q_boost ha,
      add_smul, sub_add_eq_sub_sub]
  · rw [mixedStep_snd, mixedStep_snd, xCoord_mixedStep, mixedStep_snd, mul_add, boost_add ha]

def mixedX (a : ℂ) (z : Space) : Space :=
  (-mom 0 (Q a z.2), xCoord z.1 • anti a z.2)

theorem mixedStep_deriv {a : ℂ} (ha : ‖a‖ = 1) (t : ℝ) (z : Space) :
    HasDerivAt (fun s => mixedStep a s z) (mixedX a (mixedStep a t z)) t := by
  have h : HasDerivAt (fun s => (mixedStep a s z).1) (-mom 0 (Q a z.2)) t := by
    simp only [mixedStep_fst]
    simpa only [one_smul] using!
      (((hasDerivAt_id' t).smul_const (mom 0 (Q a z.2))).const_sub z.1)
  rw [mixedX, xCoord_mixedStep, mixedStep_snd, Q_boost ha]
  exact h.prodMk (boost_deriv ha _ _ _)

/-! ## General commands -/

@[simp] lemma Axis.norm_coeff (a : Axis) : ‖a.coeff‖ = 1 := by
  cases a
  · exact norm_one
  · exact Complex.norm_I

namespace Cmd

def X : Cmd → Space → Space
  | .planar g => fun z => (g.X z.1, 0)
  | .mixed a => mixedX a.coeff

theorem contDiff_H (g : Cmd) : ContDiff ℝ r g.H := by
  cases g with
  | planar h => exact h.contDiff_H.comp contDiff_fst
  | mixed a =>
    exact (contDiff_xCoord.comp contDiff_fst).mul
      ((contDiff_Q a.coeff).comp contDiff_snd)

theorem contDiff_step (g : Cmd) : ContDiff ℝ r (uncurry g.step) := by
  cases g with
  | planar h =>
    exact (h.contDiff_step.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd
  | mixed a => exact contDiff_mixedStep a.coeff

theorem contDiff_step' (g : Cmd) (t : ℝ) : ContDiff ℝ r (g.step t) :=
  g.contDiff_step.comp (contDiff_const.prodMk contDiff_id)

@[simp] theorem step_zero (g : Cmd) (z : Space) : g.step 0 z = z := by
  cases g <;> simp only [step, Shear.step_zero, Prod.mk.eta, mixedStep_zero]

theorem step_add (g : Cmd) (s t : ℝ) (z : Space) :
    g.step (s + t) z = g.step t (g.step s z) := by
  cases g with
  | planar h => simp only [step, Shear.step_add]
  | mixed a => exact mixedStep_add a.norm_coeff ..

@[simp] theorem step_neg_step (g : Cmd) (t : ℝ) (z : Space) :
    g.step (-t) (g.step t z) = z := by
  rw [← step_add, add_neg_cancel, step_zero]

@[simp] theorem step_step_neg (g : Cmd) (t : ℝ) (z : Space) :
    g.step t (g.step (-t) z) = z := by
  rw [← step_add, neg_add_cancel, step_zero]

theorem step_bijective (g : Cmd) (t : ℝ) : Bijective (g.step t) :=
  ⟨LeftInverse.injective (g.step_neg_step t), RightInverse.surjective (g.step_step_neg t)⟩

theorem deriv_X (g : Cmd) (t : ℝ) (z : Space) :
    HasDerivAt (fun s => g.step s z) (g.X (g.step t z)) t := by
  cases g with
  | planar h => exact (h.hasDerivAt t z.1).prodMk (hasDerivAt_const t z.2)
  | mixed a => exact mixedStep_deriv a.norm_coeff ..

end Cmd

/-! ## Reflection -/

def mirror : Space →L[ℝ] Space :=
  ContinuousLinearMap.prodMap 1 (-1)

lemma mirror_apply (z : Space) : mirror z = (z.1, -z.2) := rfl

@[simp] lemma mirror_mirror (z : Space) : mirror (mirror z) = z := by
  simp only [mirror_apply, neg_neg, Prod.mk.eta]

lemma split_refl (z : PC 3) : pcSplit (pcRefl z) = mirror (pcSplit z) :=
  pcSplit_refl z

lemma mirror_preserves : Preserves form form mirror := by
  intro z w
  simp only [form_apply, mirror_apply, Complex.neg_re, Complex.neg_im, neg_mul_neg]

@[simp] lemma Q_neg_right (a n : ℂ) : Q a (-n) = Q a n := by
  rw [Q, neg_sq, Q]

lemma Cmd.step_mirror (g : Cmd) (t : ℝ) (z : Space) :
    g.step t (mirror z) = mirror (g.step t z) := by
  cases g with
  | planar h => rfl
  | mixed a =>
    simp only [step, mixedStep, mirror_apply, Q_neg_right, map_neg, mul_neg, smul_neg, neg_add]

/-! ## Scripts -/

namespace Script

@[simp] lemma act_nil (z : Space) : act [] z = z := rfl

@[simp] lemma act_cons (a : Cmd × ℝ) (l : Script) (z : Space) :
    act (a :: l) z = l.act (a.1.step a.2 z) := rfl

@[simp] lemma act_append (l k : Script) (z : Space) :
    act (l ++ k) z = k.act (l.act z) := List.foldl_append

lemma contDiff_act (l : Script) : ContDiff ℝ r l.act := by
  induction l with
  | nil => exact contDiff_id
  | cons a l ih => exact ih.comp (a.1.contDiff_step' a.2)

lemma act_mirror (l : Script) (z : Space) :
    l.act (mirror z) = mirror (l.act z) := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih => rw [act_cons, act_cons, Cmd.step_mirror, ih]

lemma act_bijective (l : Script) : Bijective l.act := by
  induction l with
  | nil => exact bijective_id
  | cons a l ih => exact ih.comp (a.1.step_bijective a.2)

lemma valid_iff (l : Script) : l.Valid ↔ ∀ a ∈ l, IsDyad a.2 :=
  ⟨fun h a => h a.1 a.2, fun h g t => h (g,t)⟩

@[simp] lemma valid_nil : Valid [] := by
  intro _ _ h
  cases h

@[simp] lemma valid_cons (a : Cmd × ℝ) (l : Script) :
    Valid (a :: l) ↔ IsDyad a.2 ∧ l.Valid := by
  rw [valid_iff, valid_iff, List.forall_mem_cons]

@[simp] lemma valid_append (l k : Script) :
    Valid (l ++ k) ↔ l.Valid ∧ k.Valid := by
  simp only [valid_iff, List.forall_mem_append]

end Script

/-! ## Hamiltonian velocity -/

lemma dx_xCoord (z w : Plane) : Dx z w xCoord (xCoord w) :=
  (Dx.id z w).fst.apply 0

private lemma dx_quadratic (z w : ℝ) : Dx z w (fun x => x^2 / 2) (w * z) :=
  (((Dx.id z w).pow 2).div_const 2).congr (by ring)

private lemma dx_cubic (z w : ℝ) : Dx z w (fun x => x^3 / 3) (w * z^2) :=
  (((Dx.id z w).pow 3).div_const 3).congr (by ring)

namespace Shear

theorem dx_H (g : Shear) (z w : Plane) :
    Dx z w g.H (std 2 (g.X z) w) := by
  have h := Dx.id z w
  have hx := h.fst.apply 0
  have hp := h.snd.apply 0
  cases g <;>
    simp only [X, std_neg_mom, std_sub_mom, std_pos, one_mul, mul_one]
  · exact hx
  · exact hp
  · exact (dx_quadratic _ _).comp hx
  · rw [mul_comm]
    exact (dx_quadratic _ _).comp hp
  · exact (dx_cubic _ _).comp hx
  · exact (hx.mul (h.fst.apply 1)).congr (by rw [mul_comm (z.1 0)])
  · exact (hx.mul (h.snd.apply 1)).congr (add_comm ..)

end Shear

lemma dx_Q (a n m : ℂ) :
    Dx n m (Q a) ((anti a n).re * m.im - m.re * (anti a n).im) := by
  have h : Dx n m (fun z => conj a * z^2) (2 * (conj (anti a n) * m)) := by
    refine (((Dx.id n m).pow 2).const_mul (conj a)).congr ?_
    rw [conj_anti]
    ring
  refine (h.im.div_const 2).congr ?_
  rw [two_mul, Complex.add_im, add_self_div_two, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    neg_mul, ← sub_eq_add_neg, mul_comm _ m.re]

lemma dx_mixed (a : ℂ) (z w : Space) :
    Dx z w (fun v => xCoord v.1 * Q a v.2) (form (mixedX a z) w) := by
  have h := Dx.id z w
  refine (((dx_xCoord _ _).comp h.fst).mul ((dx_Q a _ _).comp h.snd)).congr ?_
  simp only [form_apply, mixedX, std_neg_mom, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  rw [mul_sub, ← mul_assoc (xCoord z.1), mul_left_comm (xCoord z.1) w.2.re]
  rfl

namespace Cmd

theorem dx_H (g : Cmd) (z w : Space) : Dx z w g.H (form (g.X z) w) := by
  cases g with
  | planar h =>
    simp only [X, form_apply, Complex.zero_re, Complex.zero_im, mul_zero, zero_mul,
      sub_self, add_zero]
    exact (h.dx_H _ _).comp (Dx.id z w).fst
  | mixed a => exact dx_mixed _ _ _

theorem vh_H (g : Cmd) : vh g.H = g.X :=
  funext fun z => vh_eq fun w => (g.dx_H z w).eq.symm

/-- Each command follows its Hamiltonian vector field. -/
theorem hasDerivAt (g : Cmd) (t : ℝ) (z : Space) :
    HasDerivAt (fun s => g.step s z) (vh g.H (g.step t z)) t := by
  rw [g.vh_H]
  exact g.deriv_X t z

end Cmd

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force
