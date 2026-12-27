module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Basic

/-!
# Rigidity for theta functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open Set Metric ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma alt_dual {x : E} {k : ℝ} (h : ∀ y, ‖y‖ ≤ 1 → alt y x ≤ k) : ‖x‖ ≤ k := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using h 0 (by simp)
  have hx' := norm_pos_iff.mpr hx
  have i := h (‖x‖⁻¹ • (Complex.I • x)) (by
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hx'.ne'])
  rwa [alt_smul, alt_I_self, sq, inv_mul_cancel_left₀ hx'.ne'] at i

def symplectic (S : E ≃ₗ[ℝ] E) := ∀ x y, alt (S x) (S y) = alt x y

lemma symplectic.χ_eq {S : E ≃ₗ[ℝ] E} (h : symplectic S) (x y : E) :
    χ (S x) (S y) = χ x y := by rw [χ_alt, χ_alt, h]

structure Good (α B : ℝ) (f : E → ℂ) : Prop where
  theta : IsTheta f
  mass : ∀ M : Mean E, α ≤ M.mass f
  bound : ∀ x, ‖f x‖ ≤ B

namespace Rigidity

open Real (exp)

private lemma convexExp (x y : ℝ) : exp x * (y-x) ≤ exp y - exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_sub_cancel] at h
  linarith

private lemma expLow {x y B : ℝ} (hx : x ≤ B) (hy : y ≤ B) :
    |x-y| ≤ exp B * |exp (-x)-exp (-y)| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm x, abs_sub_comm (exp _)]
    exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  calc
    _ ≤ exp B * (exp (-x) * (-y - -x)) := by
      rw [← mul_assoc, ← Real.exp_add, neg_sub_neg]
      exact le_mul_of_one_le_left (sub_nonneg.mpr h) (Real.one_le_exp (by linarith))
    _ ≤ _ := mul_le_mul_of_nonneg_left ((convexExp ..).trans (by
      rw [abs_sub_comm]
      exact le_abs_self _)) (Real.exp_pos _).le

private lemma expHigh {x y B : ℝ} (hx : x ≤ B) (hy : y ≤ B) :
    |exp x-exp y| ≤ exp B * |x-y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm (exp _), abs_sub_comm x]
    exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
  calc
    _ ≤ exp x * |x-y| := by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith [convexExp x y]
    _ ≤ _ := by gcongr

private lemma prodGap {a b c d : ℂ} {x y z w : ℝ}
    (h : ‖a‖ ≤ x) (k : ‖b-d‖ ≤ y) (i : ‖a-c‖ ≤ z) (j : ‖d‖ ≤ w) :
    ‖a*b-c*d‖ ≤ x*y + z*w := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  exact (norm_add_le ..).trans (add_le_add (norm_mul_le_of_le h k) (norm_mul_le_of_le i j))

structure Pair (α B δ : ℝ) (f g : E → ℂ) (S : E ≃ₗ[ℝ] E) : Prop where
  pos : 0 < α
  b : 0 < B
  good : Good α B f
  other : Good α B g
  symp : symplectic S
  norm : ∀ x, ‖S x‖ ≤ 2 * ‖x‖
  gap : ∀ x, ‖f x - g (S x)‖ ≤ δ

variable {α B δ : ℝ} {f g : E → ℂ} {S : E ≃ₗ[ℝ] E}

namespace Pair

variable (P : Pair α B δ f g S)
include P

private lemma TGap (x y : E) :
    ‖T x f y - T (S x) g (S y)‖ ≤ δ := by
  rw [T, T, P.symp.χ_eq, ← mul_sub, ← map_add, norm_mul, norm_χ, one_mul]
  exact P.gap _

private lemma autocorrGap (M : Mean E) (y : E) :
    |exp (-(‖y‖^2)) * M.mass f - exp (-(‖S y‖^2)) * (M.push S.toAddEquiv).mass g| ≤ 2*B*δ := by
  rw [← P.good.theta.autocorr, ← P.other.theta.autocorr, Mean.push_r, ← M.r_sub]
  refine M.abs_r_le fun x => ?_
  rw [← Complex.sub_re, show 2*B*δ = B*δ + δ*B by ring]
  refine (Complex.abs_re_le_norm _).trans (prodGap ?_ ?_ (P.TGap ..) ?_)
  · rw [norm_T]
    apply P.good.bound
  · rw [← map_sub, Complex.norm_conj]
    apply P.gap
  · rw [Complex.norm_conj]
    apply P.other.bound

private lemma expGap (y : E) :
    α * |exp (-(‖y‖^2)) - exp (-(‖S y‖^2))| ≤ 4*B*δ := by
  let M : Mean E := Classical.ofNonempty
  let a := M.mass f
  let b := (M.push S.toAddEquiv).mass g
  let x := exp (-(‖y‖^2))
  let z := exp (-(‖S y‖^2))
  have hz : |z| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (sq_nonneg _)
  have hb : |a-b| ≤ 2*B*δ := by simpa using P.autocorrGap M 0
  calc
    α * |x-z| ≤ |a| * |x-z| := mul_le_mul_of_nonneg_right
      ((P.good.mass M).trans (le_abs_self _)) (abs_nonneg _)
    _ = |(x*a-z*b) - z*(a-b)| := by rw [← abs_mul]; congr 1; ring
    _ ≤ |x*a-z*b| + |z| * |a-b| := by rw [← abs_mul]; exact abs_sub ..
    _ ≤ 2*B*δ + 1 * (2*B*δ) :=
      add_le_add (P.autocorrGap M y) (mul_le_mul hz hb (abs_nonneg _) zero_le_one)
    _ = _ := by ring

private def D (α B : ℝ) := exp 16 * (4*B/α)

private lemma normGap {y : E} (hy : ‖y‖ ≤ 2) :
    |‖y‖^2 - ‖S y‖^2| ≤ D α B * δ := by
  have hy' : ‖S y‖ ≤ 4 := by linarith [P.norm y]
  refine (expLow (B := 16) (by nlinarith [norm_nonneg y])
    (by nlinarith [norm_nonneg (S y)])).trans ?_
  rw [D, mul_assoc, div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' P.pos).mpr (P.expGap y)) (Real.exp_pos _).le

private lemma innerGap {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |(inner ℂ x y).re - (inner ℂ (S x) (S y)).re| ≤ (D α B * δ)/2 := by
  have h1 := P.normGap (y := x+y) (by linarith [norm_add_le x y])
  have h2 := P.normGap (y := x-y) (by linarith [norm_sub_le x y])
  rw [map_add, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex,
    RCLike.re_to_complex, abs_le] at h1
  rw [map_sub, norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex,
    RCLike.re_to_complex, abs_le] at h2
  rw [abs_le]
  constructor <;> linarith only [h1,h2]

private lemma IGap {y : E} (hy : ‖y‖ ≤ 1) :
    ‖S (Complex.I • y) - Complex.I • S y‖ ≤ D α B * δ := by
  let v := S.symm (Complex.I • S y)
  have hv : S v = Complex.I • S y := S.apply_symm_apply _
  rw [← hv, ← map_sub]
  refine (P.norm _).trans ((le_div_iff₀' (by norm_num : (0:ℝ)<2)).mp ?_)
  refine alt_dual fun x hx => ?_
  rw [← altL_apply, map_sub, altL_apply, altL_apply, alt_comm, alt_comm x v, alt_I,
    ← P.symp v x, hv, alt_I, neg_sub_neg, ← neg_sub]
  exact neg_le.mp (abs_le.mp (P.innerGap hx hy)).1

omit P in
private lemma defect (S : E ≃ₗ[ℝ] E) (y : E) (z : ℂ) :
    S (z • y) - z • S y = z.im • (S (Complex.I • y) - Complex.I • S y) := by
  have h (x : E) : z • x = z.re • x + z.im • (Complex.I • x) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, ← mul_smul, ← add_smul, Complex.re_add_im]
  rw [h y, h (S y), map_add, map_smul, map_smul, add_sub_add_left_eq_sub, smul_sub]

private lemma zGap {y : E} (hy : ‖y‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖S (z • y) - z • S y‖ ≤ D α B * δ := by
  rw [defect, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((Complex.abs_im_le_norm _).trans hz)).trans
    (P.IGap hy)

private lemma rigid (h : δ = 0) (z : ℂ) (y : E) :
    S (z • y) = z • S y := by
  rw [← sub_eq_zero, defect]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy' := norm_pos_iff.mpr hy
  have i := P.IGap (y := ‖y‖⁻¹ • y) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hy'.ne'])
  rw [smul_comm, map_smul, map_smul S ‖y‖⁻¹, smul_comm Complex.I, ← smul_sub, h, mul_zero,
    norm_le_zero_iff, smul_eq_zero_iff_right (inv_ne_zero hy'.ne')] at i
  rw [i, smul_zero]

private def K (B : ℝ) := 2 * (exp (3^2) * B)

private lemma lip (x : E) {y z : E} (hy : ‖y‖ ≤ 2) (hz : ‖z‖ ≤ 2) :
    ‖V g x y - V g x z‖ ≤ K B * ‖y-z‖ := by
  have hb (w : E) := norm_V_le P.other.bound x w (r := 3)
  rcases lt_or_ge ‖y-z‖ 1 with h | h
  · exact schwarz (P.other.theta.V_hol x).differentiableOn
      (fun w hw => hb w (by linarith [mem_ball_iff_norm.mp hw, norm_le_insert' w z])) h
  · have := P.b
    rw [K]
    apply le_trans _ (le_mul_of_one_le_right (by positivity) h)
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add (hb y (by linarith)) (hb z (by linarith)))

private lemma VGap (x y : E) (hy : ‖y‖ ≤ 1)
    {u v : ℝ} (hu : ‖f (x+y) - g (S (x+y))‖ ≤ u) (hv : |‖y‖^2 - ‖S y‖^2| ≤ v) :
    ‖V f x y - V g (S x) (S y)‖ ≤ exp 4 * u + (exp 4 * v) * B := by
  have a : ‖y‖^2 ≤ 4 := by nlinarith [norm_nonneg y]
  have b : ‖S y‖^2 ≤ 4 := by
    have : ‖S y‖ ≤ 2 := by linarith [P.norm y]
    nlinarith [norm_nonneg (S y)]
  apply prodGap
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr a
  · rwa [T,T,P.symp.χ_eq, ← mul_sub, ← map_add, norm_mul, norm_χ, one_mul]
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (expHigh a b).trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)
  · rw [norm_T]
    apply P.other.bound

private def J (α B : ℝ) := exp 4 * D α B * B
private def L (α B : ℝ) := exp 4 + J α B + K B * D α B

private lemma disk (x : E) {y : E} (hy : ‖y‖ ≤ 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖V f x (z • y) - V g (S x) (z • S y)‖ ≤ L α B * δ := by
  have h1 : ‖z • y‖ ≤ 1 := by rw [norm_smul]; exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hz) hy
  have h2 : ‖S (z • y)‖ ≤ 2 := by linarith [P.norm (z • y)]
  have h3 : ‖z • S y‖ ≤ 2 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (by linarith [P.norm y])
  have bk : 0 ≤ K B := by have := P.b; unfold K; positivity
  have a := P.VGap x _ h1 (P.gap _) (P.normGap (by linarith))
  have b := (P.lip (S x) h2 h3).trans (mul_le_mul_of_nonneg_left (P.zGap hy hz) bk)
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add a b).trans ?_)
  rw [L,J]
  exact le_of_eq (by ring)

private lemma step (x : E) {y : E} (hy : ‖y‖ ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (he : f (x+t • y) = g (S (x+t • y))) :
    ‖V f x (t • y) - V g (S x) (t • S y)‖ ≤ J α B * δ * t := by
  have h : ‖t • y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) ht'.le) hy
  have hv : |‖t • y‖^2 - ‖S (t • y)‖^2| ≤ t * (D α B * δ) := by
    rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_pow, mul_pow,
      ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (by nlinarith) (P.normGap (by linarith)) (abs_nonneg _) ht.le
  rw [← map_smul]
  refine (P.VGap x _ h (u := 0) (by rw [he, sub_self, norm_zero]) hv).trans ?_
  rw [J]
  exact le_of_eq (by ring)

private lemma peak (x : E) {t : ℝ} (ht : 0 < t) (ht' : t < 1) {a : E}
    (ha : ‖x-a‖ ≤ t) (he : f a = g (S a)) :
    ‖f x - g (S x)‖ ≤ ((2*L α B + J α B)*t) * δ := by
  let y := t⁻¹ • (a-x)
  have hy : ‖y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
    exact (inv_mul_le_iff₀ ht).mpr (by rwa [mul_one])
  have hx : x + t • y = a := by rw [smul_inv_smul₀ ht.ne', add_sub_cancel]
  let F (z : ℂ) := V f x (z • y) - V g (S x) (z • S y)
  have hd : Differentiable ℂ F :=
    ((P.good.theta.V_hol x).comp (differentiable_id.smul_const _)).sub
      ((P.other.theta.V_hol _).comp (differentiable_id.smul_const _))
  have et : ‖(t:ℂ)-0‖ = t := by rw [sub_zero,Complex.norm_real,Real.norm_of_nonneg ht.le]
  have h := schwarz hd.differentiableOn
    (fun z hz => P.disk x hy z (mem_ball_zero_iff.mp hz).le) (et.trans_lt ht')
  rw [et, norm_sub_rev] at h
  have k : ‖F t‖ ≤ J α B * δ * t := by
    unfold F
    rw [Complex.coe_smul, Complex.coe_smul]
    exact P.step _ hy ht ht' (by rwa [hx])
  rw [show f x - g (S x) = F 0 by simp [F]]
  refine (norm_le_insert' (F 0) (F t)).trans ((add_le_add k h).trans ?_)
  exact le_of_eq (by ring)

end Pair

private lemma small (k : ℝ) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ k*t < 1/2 := by
  have h : 0 < 2 + 2*|k| := by positivity
  refine ⟨1 / (2 + 2*|k|), by positivity, (div_lt_iff₀ h).mpr ?_, ?_⟩
  · linarith [abs_nonneg k]
  · rw [← mul_div_assoc]
    exact (div_lt_iff₀ h).mpr (by linarith [le_abs_self k])

end Rigidity

open Rigidity

variable (E) in
/-- Agreement on a sufficiently fine net forces agreement of complex structures. -/
theorem rigidity {α B : ℝ} (ha : 0 < α) (hb : 0 < B) :
    ∃ t : ℝ, 0 < t ∧ ∀ (f g : E → ℂ) (S : E ≃ₗ[ℝ] E),
      Good α B f → Good α B g → symplectic S → (∀ x, ‖S x‖ ≤ 2 * ‖x‖) →
      (∀ x, ∃ a, ‖x-a‖ ≤ t ∧ f a = g (S a)) →
      ∀ (z : ℂ) (x : E), S (z • x) = z • S x := by
  obtain ⟨t,ht,ht',ht''⟩ := small (2*Pair.L α B + Pair.J α B)
  refine ⟨t, ht, ?_⟩
  intro f g S hf hg hs hn h
  let u x := f x - g (S x)
  have hu (x) : ‖u x‖ ≤ B+B :=
    (norm_sub_le ..).trans (add_le_add (hf.bound _) (hg.bound _))
  obtain ⟨x,hx⟩ := exists_peak ⟨_,hu⟩
  have P : Pair α B (2*‖u x‖) f g S := ⟨ha,hb,hf,hg,hs,hn,hx⟩
  apply P.rigid
  by_contra hne
  have hd : 0 < 2 * ‖u x‖ := lt_of_le_of_ne (by positivity) (Ne.symm hne)
  obtain ⟨a,ha,he⟩ := h x
  have absurd : ‖u x‖ < 1/2 * (2 * ‖u x‖) :=
    (P.peak x ht ht' ha he).trans_lt (mul_lt_mul_of_pos_right ht'' hd)
  linarith only [absurd]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta
