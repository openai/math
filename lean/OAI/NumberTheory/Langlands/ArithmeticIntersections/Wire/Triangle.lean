module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Mix

/-!
# Triangle comparison from the rectangle bound
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

abbrev Hop := Option Bool

def triangle (H Y : Point) : Hop → Point
  | none => H
  | some b => edge Y b

variable {K : Type} [Field K]

namespace Fare

variable (p : Fare K)

lemma cover (H U : Point) (q r s : Bool × Bool → Point)
    (h : ∀ i, square H U i = q i + r i + s i) :
    p.L H + p.L U ≤ p.W q + p.W r + p.W s := by
  let t := fun i => (1/2 : ℝ) • q i + (1/2 : ℝ) • r i
  let c : ℝ := 1/3
  have ht : p.W t ≤ 1/2 * p.W q + 1/2 * p.W r :=
    p.W_convex q r t (by norm_num) (by norm_num) (by norm_num) (fun _ => rfl)
  have hs : p.W (square (c • H) (c • U)) ≤ 2/3 * p.W t + 1/3 * p.W s := by
    refine p.W_convex _ _ _ (by norm_num) (by norm_num) (by norm_num) (fun i => ?_)
    rw [show square (c • H) (c • U) i = c • square H U i by
      rcases i with ⟨_|_,_|_⟩ <;> simp [square, edge], h]
    unfold t c; module
  have hn : 0 < c := by unfold c; norm_num
  have bound := (p.rectangle ..).trans hs
  rw [p.L_smul H hn, p.L_smul U hn] at bound
  dsimp only [c] at bound
  linarith

lemma triangle_ge (H Y U V T : Point) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hU : U = Y + V) (hT : T = U + b • H) :
    p.L H + p.L U ≤ p.W (triangle H Y) + p.L V + p.L T := by
  let f : Bool × Bool → Hop
    | (false,j) => some j
    | (true,_) => none
  let g : Bool × Bool → Hop
    | (true,true) => some false
    | i => f i
  let q i := (1-b) • triangle H Y (f i) + b • triangle H Y (g i)
  let r (i : Bool × Bool) := !i.1 && i.2
  let s (i : Bool × Bool) := i.1 && i.2
  have hq : p.W q ≤ p.W (triangle H Y) := by
    have ha : 0 ≤ 1-b := sub_nonneg.mpr hb.2
    refine (p.W_convex (triangle H Y ∘ f) (triangle H Y ∘ g) q
      ha hb.1 (by ring) (fun _ => rfl)).trans ?_
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (p.W_comp ..) ha)
      (mul_le_mul_of_nonneg_left (p.W_comp ..) hb.1)).trans ?_
    rw [← add_mul, sub_add_cancel, one_mul]
  refine (p.cover H U q (edge V ∘ r) (edge T ∘ s) ?_).trans
    (add_le_add (add_le_add hq (p.W_comp ..)) (p.W_comp ..))
  rintro ⟨_|_,_|_⟩ <;>
    simp [square, triangle, q, f, g, edge, r, s, hT, hU] <;> module

end Fare

open Real

def bath : Point := (Complex.I, 0)
def hub (J a : ℝ) : Point := (↑J, a*J)

/-- The single hot hop: stays at hub or departs. Score 0 when staying,
`-a*J` when departing. -/
def hop (J a : ℝ) : Tape ℂ Hop :=
  (Tape.hot (triangle (hub J a) bath)).bump (-a*J)

def gain : ℝ := exp (-8) / 10

lemma gain_pos : 0 < gain := by unfold gain; positivity

namespace Fare

variable (p : Fare K)

private lemma log_bound (x : ℝ) (hx : 0 ≤ x) : log (1+x) ≤ x := by
  simpa using log_le_sub_one_of_pos (show 0 < 1+x by linarith)

private lemma exp_small (x : ℝ) (hx : 0 ≤ x) : exp (-x) ≤ (x+1)⁻¹ := by
  rw [exp_neg]
  exact (inv_le_inv₀ (exp_pos _) (by linarith)).mpr (add_one_le_exp _)

private lemma log_lower (a : ℝ) (ha : 100 ≤ a) :
    (7/5) * exp (-(a+8)) ≤ log (1 + exp (-(a+8)+1/2)) := by
  let z := exp (-(a+8))
  have zpos : 0 < z := exp_pos _
  have zu : z ≤ (100:ℝ)⁻¹ :=
    (exp_small (a+8) (by linarith)).trans
      ((inv_le_inv₀ (by linarith) (by norm_num)).mpr (by linarith))
  have zl : 3/2 * z ≤ exp (-(a+8)+1/2) := by
    rw [exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (1/2)]) zpos.le
  calc
    _ ≤ 1 - (1 + 3/2 * z)⁻¹ := by
      change 7/5 * z ≤ _
      field_simp
      nlinarith
    _ ≤ _ := (one_sub_inv_le_log_of_pos (by positivity)).trans
      (log_le_log (by positivity) (add_le_add le_rfl zl))

private lemma side_lift {U : Point} {r b : ℝ} (hr : 0 < r)
    (hn : ‖U.1‖^2 = r^2+1) (hs : U.2 = -b*r) :
    r ≤ ‖U.1‖ ∧ p.L U =
      ‖U.1‖ * log (1 + exp (-b + b / (‖U.1‖*(‖U.1‖+r)))) := by
  have ge : r ≤ ‖U.1‖ := by nlinarith [norm_nonneg U.1]
  have he : U.2 / ‖U.1‖ = -b + b / (‖U.1‖*(‖U.1‖+r)) := by
    rw [hs]
    have h : 0 < ‖U.1‖ := hr.trans_le ge
    field_simp
    linear_combination b * hn
  exact ⟨ge, by rw [p.L_log _ (hr.trans_le ge), he]⟩

private lemma u_bound {U : Point} {r a : ℝ}
    (ha : 100 ≤ a) (hr : 0 < r) (hr' : r^2 = a)
    (hn : ‖U.1‖^2 = r^2+1) (hs : U.2 = -(a+8)*r) :
    r * (7/5 * exp (-(a+8))) ≤ p.L U := by
  obtain ⟨ge,e⟩ := p.side_lift hr hn hs
  rw [e]
  refine mul_le_mul ge ((log_lower a ha).trans (log_le_log (by positivity)
    (add_le_add le_rfl (exp_le_exp.mpr (add_le_add le_rfl ?_))))) (by positivity)
    (norm_nonneg _)
  have hp : 0 < ‖U.1‖ := hr.trans_le ge
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma t_bound {T : Point} {r a : ℝ}
    (ha : 100 ≤ a) (hr : 0 < r) (hr' : r^2 = a)
    (hn : ‖T.1‖^2 = (r/2)^2+1) (hs : T.2 = -(a+16)*(r/2)) :
    p.L T ≤ r * (exp (-(a+8))* (5+1)⁻¹) := by
  obtain ⟨ge,e⟩ := p.side_lift (by positivity) hn hs
  rw [e]
  have hw : (a+16) / (‖T.1‖*(‖T.1‖+r/2)) ≤ 3 := by
    have hp : 0 < ‖T.1‖ := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hf := mul_le_mul_of_nonneg_left (exp_small 5 (by norm_num))
    (exp_pos (-(a+8))).le
  rw [← exp_add] at hf
  exact mul_le_mul_of_nonneg
    (by nlinarith) ((log_bound _ (exp_pos _).le).trans
      ((exp_le_exp.mpr (by linarith)).trans hf))
    (norm_nonneg _) (by positivity)

lemma L_hub (J a : ℝ) (hJ : 0 < J) :
    p.L (hub J a) = J*a + J*log (1 + exp (-a)) := by
  have h : ‖(hub J a).1‖ = J := by simp [hub, abs_of_pos hJ]
  rw [p.L_log _ (by rw [h]; exact hJ), h, show (hub J a).2 / J = a by
    simp [hub, ne_of_gt hJ]]
  rw [show 1 + exp a = exp a * (1 + exp (-a)) by rw [mul_add, ← exp_add]; simp [add_comm],
    log_mul (by positivity) (by positivity), log_exp, mul_add]

lemma hop_lower (J a : ℝ) (ha : 100 ≤ a) (hJ : √a ≤ J) :
    J*log (1 + exp (-a)) + gain * exp (-a) * √a ≤ p.cost (hop J a) := by
  let r := √a
  have hr : 0 < r := sqrt_pos.mpr (by linarith)
  have hr' : r^2 = a := sq_sqrt (by linarith)
  have jp := hr.trans_le hJ
  let V : Point := (-(r:ℂ), -(a+8)*r)
  let U := bath + V
  let T : Point := (Complex.I - r/2, -(a+16)*(r/2))
  have ht : T = U + (r/2/J) • hub J a := by
    apply Prod.ext
    · simp [T, U, V, bath, hub]
      have h : (J:ℂ) ≠ 0 := by exact_mod_cast jp.ne'
      field_simp
      ring
    · simp [T, U, V, bath, hub]
      field_simp
      ring
  have hb : r/2/J ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one jp).mpr ((half_le_self hr.le).trans hJ)⟩
  have base := p.triangle_ge (hub J a) bath U V T hb rfl ht
  rw [p.L_hub J a jp] at base
  have un : ‖U.1‖^2 = r^2+1 := by
    simp [Complex.sq_norm, Complex.normSq_apply, U, V, bath]; ring
  have tn : ‖T.1‖^2 = (r/2)^2+1 := by
    simp [Complex.sq_norm, Complex.normSq_apply, T]; ring
  have ub := p.u_bound ha hr hr' un (by simp [U,bath,V])
  have tb := p.t_bound ha hr hr' tn rfl
  have vb : p.L V ≤ r * exp (-(a+8)) := by
    have vn : ‖V.1‖ = r := by simp [V, abs_of_pos hr]
    rw [p.L_log _ (by rw [vn]; exact hr), vn,
      show V.2/r = -(a+8) by simp [V,hr.ne']]
    exact mul_le_mul_of_nonneg_left (log_bound _ (exp_pos _).le) hr.le
  rw [hop, p.cost_bump, ← W,
    show gain * exp (-a) = exp (-(a+8)) / 10 by rw [gain, neg_add_rev, exp_add]; ring]
  linarith only [base, ub, tb, vb, mul_pos hr (exp_pos (-(a+8)))]

end Fare
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
