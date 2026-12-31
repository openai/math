module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.ChartSpec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Ratio
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Charts
open Set Real

/-- Wedge angle in slope s. -/
def angle (p : Param ℝ) (s : ℝ) := arctan (p.B * s / p.Q)

variable {m : Wedge} {p : Param ℝ} (hp : Realizes m p)

lemma a_b (p : Param ℝ) : p.a + p.b = 1 := add_sub_cancel _ _
lemma A_B (p : Param ℝ) : p.A + p.B = 1 := add_sub_cancel _ _
lemma g_eq (p : Param ℝ) : p.g = p.A + p.B * p.s0 := by
  rw [Param.g, Param.s0]
  vector [A_B p]

include hp

lemma sigma_c : c m * p.σ = p.b := by rw [Param.σ, hp.ci_eq]; vector [hp.c_pos]

lemma one_sigma : 0 < 1 + p.σ := add_pos one_pos hp.σ_pos

lemma A_mul : p.A * (1 + p.σ) = p.a := div_mul_cancel₀ _ (one_sigma hp).ne'

lemma B_mul : p.B * (1 + p.σ) = p.b * (1 + p.ci) := by
  vector [A_mul hp, A_B p, a_b p, show p.σ = p.b * p.ci from rfl]

private lemma m12 : m 1 + m 2 = M m * (c m * (1+p.σ)) := by
  vector [hp.m1, hp.m2, sigma_c hp]

lemma rad_sq : rad m ^ 2 = M m * c m / (1 + c m) :=
  sq_sqrt (by est [hp.M_pos, hp.c_pos])

private lemma cos_pos : 0 < cos m.alpha := hp.pos.cos_pos ⟨hp.pos.alpha_pos.le, le_rfl⟩

private lemma cos_sq : cos m.alpha ^ 2 = p.A := by
  rw [hp.pos.cos_alpha, sq_sqrt (by est [hp.pos 0, hp.pos 1, hp.pos 2])]
  change _ / (M m * _) = _
  rw [m12 hp, hp.m0, hp.m2]
  vector [hp.M_pos, hp.c_pos, one_sigma hp, A_mul hp]

private lemma sin_sq : sin m.alpha ^ 2 = p.B := by
  vector [sin_sq_add_cos_sq m.alpha, cos_sq hp, A_B p]

private lemma sin_cos : sin m.alpha * cos m.alpha = p.Q := by
  apply (sq_eq_sq₀ (mul_pos hp.pos.sin_alpha_pos (cos_pos hp)).le hp.Q_pos.le).mp
  rw [mul_pow, sin_sq hp, cos_sq hp, hp.Q_sq, p.AB_eq, mul_comm]

-- sqrt μ_A = sin(open)*rad, sqrt μ_B = Q (1+σ) rad.
private lemma sqrt_muA : √(m.mu .A) = sin m.alpha * rad m := by
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_pos hp.pos.sin_alpha_pos hp.rad_pos).le).mp
  rw [sq_sqrt (hp.pos.mu_pos _).le, mul_pow, sin_sq hp, rad_sq hp]
  change m 1 * m 2 / (m 1 + m 2) = _
  rw [m12 hp, hp.m1, hp.m2]
  vector [hp.c_pos, hp.M_pos, one_sigma hp, add_pos one_pos hp.c_pos, hp.ci_eq, B_mul hp]

private lemma sqrt_muB : √(m.mu .B) = p.Q * (1+p.σ) * rad m := by
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_pos (mul_pos hp.Q_pos (one_sigma hp)) hp.rad_pos).le).mp
  rw [sq_sqrt (hp.pos.mu_pos _).le, mul_pow, mul_pow, hp.Q_sq, p.AB_eq, rad_sq hp]
  change m 1 * m 0 / (m 1 + m 0) = _
  rw [show m 1 + m 0 = M m from add_comm .., hp.m1, hp.m0]
  vector [hp.M_pos, A_mul hp, B_mul hp, hp.ci_eq, hp.c_pos, add_pos one_pos hp.c_pos]

/-! ## Angle as a function of slope -/

lemma angle_mono : StrictMono (angle p) := fun _ _ h =>
  arctan_strictMono ((div_lt_div_iff_of_pos_right hp.Q_pos).mpr
    (mul_lt_mul_of_pos_left h hp.B_pos))

omit hp in
lemma angle_zero (p : Param ℝ) : angle p 0 = 0 := by simp [angle]

lemma angle_one : angle p 1 = m.alpha := by
  have h : p.B * 1 / p.Q = tan m.alpha := by
    rw [tan_eq_sin_div_cos]
    vector [sin_cos hp, sin_sq hp, cos_pos hp, hp.Q_pos]
  have hα := hp.pos.angle_mem ⟨hp.pos.alpha_pos.le, le_rfl⟩
  rw [angle, h, arctan_tan hα.1 hα.2]

lemma angle_mem {s} (hs : s ∈ Ioo (0:ℝ) 1) : angle p s ∈ Ioo 0 m.alpha :=
  ⟨(angle_zero p).symm.trans_lt (angle_mono hp hs.1),
    (angle_mono hp hs.2).trans_eq (angle_one hp)⟩

private lemma arg (s) : 1 + (p.B * s / p.Q)^2 = p.L s / p.A := by
  vector [p.L_eq s, hp.Q_sq, p.AB_eq, hp.A_pos, hp.Q_pos]

lemma angle_deriv (s) : HasDerivAt (angle p) (p.Q / p.L s) s := by
  have h := ((hasDerivAt_id s).const_mul p.B).div_const p.Q
  refine ((hasDerivAt_arctan _).comp s h).congr_deriv ?_
  change (1 / (1 + (p.B * s / p.Q)^2)) * _ = _
  rw [arg hp]
  vector [hp.Q_sq, p.AB_eq, hp.Q_pos]

private lemma sqrt_arg (s) :
    √(1 + (p.B * s / p.Q)^2) = p.f s / cos m.alpha := by
  rw [arg hp, sqrt_div (hp.L_pos s).le, ← cos_sq hp, sqrt_sq (cos_pos hp).le]
  rfl

private lemma cos_angle (s) : cos (angle p s) = cos m.alpha / p.f s := by
  rw [angle, cos_arctan, sqrt_arg hp]
  vector

private lemma sin_angle (s) : sin (angle p s) = sin m.alpha * s / p.f s := by
  rw [angle, sin_arctan, sqrt_arg hp]
  vector [sin_cos hp, sin_sq hp, hp.Q_pos]

lemma gapA (s) : m.gap .A (angle p s) = s / (rad m * p.f s) := by
  rw [Wedge.gap, m.ang_A, sin_angle hp, sqrt_muA hp]
  vector [hp.pos.sin_alpha_pos]

lemma gapB (s) : m.gap .B (angle p s) = (1-s) / ((1+p.σ) * rad m * p.f s) := by
  rw [Wedge.gap, m.ang_B, sin_sub, cos_angle hp, sin_angle hp, sqrt_muB hp]
  vector [sin_cos hp, hp.Q_pos]

lemma gapC (s) : m.span (angle p s) = (1+p.σ*s) / ((1+p.σ) * rad m * p.f s) := by
  rw [Wedge.span, gapA hp, gapB hp]
  vector [one_sigma hp]

lemma angle_euler : angle p p.s0 = m.theta .A := by
  have ht : m.theta .A ∈ Ioo (angle p 0) (angle p 1) := by
    rw [angle_zero, angle_one hp]
    exact hp.pos.theta_mem _
  have hc : Continuous (angle p) := continuous_iff_continuousAt.mpr
    (fun _ => (angle_deriv hp _).continuousAt)
  obtain ⟨s, hs, he⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn ht
  have hd := hp.δ_eq
  rw [delta, ← he, gapB hp, gapC hp, div_div_div_cancel_right₀
    (mul_pos (mul_pos (one_sigma hp) hp.rad_pos) (hp.f_pos s)).ne'] at hd
  have ht : p.s0 = s := by
    rw [hp.s0_eq]
    vector [hd, add_pos one_pos (mul_pos hp.σ_pos hs.1),
      add_pos one_pos (mul_pos hp.σ_pos hp.δ_pos)]
  exact ht.symm ▸ he

lemma tanA : p.tanA = tan (m.theta .A) := by
  rw [← angle_euler hp, angle, tan_arctan]
  rfl

lemma tanB : p.β = tan (m.theta .B) := by
  have h : m.theta .B = m.alpha - angle p p.s0 := by rw [angle_euler hp]; rfl
  rw [h, tan_eq_sin_div_cos, sin_sub, cos_sub, cos_angle hp, sin_angle hp, Param.β]
  vector [sin_cos hp, cos_sq hp, sin_sq hp, g_eq p, hp.f_pos p.s0,
    hp.g_pos, show p.s0 = 1 - p.α from rfl]

/-! ## Potential in these units -/

def unit (m : Wedge) (p : Param ℝ) := (scale m * p.lambda)^2 / 2
def outer (p : Param ℝ) := p.a * (1 + p.ci)

lemma unit_eq : unit m p = M m ^ 2 * c m * rad m * p.lambda ^ 2 := by
  have h : clk m ^ 2 = 2 * M m * (1+c m) := sq_sqrt (by est [hp.M_pos, hp.c_pos])
  rw [unit, scale]
  vector [rad_sq hp, h, sq_sqrt hp.rad_pos.le, add_pos one_pos hp.c_pos]

lemma unit_pos : 0 < unit m p :=
  div_pos (pow_pos (mul_pos hp.scale_pos hp.lambda_pos) _) zero_lt_two

private lemma lam : (1+p.ci) * p.lambda ^ 2 = 1+p.σ := by
  rw [hp.lambda_sq, Param.σ]
  vector [a_b p, add_pos one_pos hp.ci_pos]

lemma termA (s) :
    m 1 * m 2 / m.gap .A (angle p s) = unit m p * p.f s * (p.B / s) := by
  have hb : p.b = p.lambda ^ 2 * p.B := by
    vector [lam hp, B_mul hp, add_pos one_pos hp.ci_pos]
  rw [gapA hp, hp.m1, hp.m2, hb, unit_eq hp]
  vector

lemma termB (s) :
    m 1 * m 0 / m.gap .B (angle p s) = unit m p * p.f s * (outer p * p.σ / (1-s)) := by
  rw [gapB hp, hp.m1, hp.m0, unit_eq hp, outer]
  vector [lam hp, sigma_c hp]

lemma termC (s) :
    m 0 * m 2 / m.span (angle p s) = unit m p * p.f s * (outer p / (1+p.σ*s)) := by
  rw [gapC hp, hp.m0, hp.m2, unit_eq hp, outer]
  vector [lam hp]

private lemma rho : p.rho * (1+p.σ*p.δ) = 1+p.σ := by
  rw [Param.rho]
  vector [add_pos one_pos (mul_pos hp.σ_pos hp.δ_pos)]

lemma wall_eq : outer p * p.σ = p.AB * p.α ^ 3 * p.H := by
  have h : p.α ^ 3 * p.H = p.ci * (1+p.σ)^2 := by
    rw [Param.H, Param.α, Param.ci]
    vector [rho hp, hp.rho_pos]
  rw [mul_assoc, h, outer]
  vector [show p.σ = p.b * p.ci from rfl, p.AB_eq, A_mul hp, B_mul hp]

lemma outer0 :
    outer p / (1+p.σ*p.s0) = p.A * (1+p.σ*p.δ) * (1+p.ci) := by
  rw [outer]
  vector [A_mul hp, hp.s0_eq, add_pos one_pos (mul_pos hp.σ_pos hp.δ_pos),
    add_pos one_pos (mul_pos hp.σ_pos hp.s0_pos)]

private lemma outer_correction (s) :
    outer p = p.A * (1+p.σ*s)
      + p.AB * p.α ^ 3 * p.C * (1+p.σ+p.b*(1-s)) := by
  have h : p.AB * p.α ^ 3 * p.C = p.A * p.ci := by
    rw [Param.C, Param.α, Param.ci]
    vector [hp.rho_pos, p.AB_eq, hp.B_pos]
  rw [h, outer]
  vector [A_mul hp, show p.σ = p.b * p.ci from rfl]

lemma potential {s} (hs : 0 ≤ s) :
    m.V (angle p s) =
    unit m p * p.f s * (p.A + p.B/s + p.AB*p.α^2*p.pressure s (p.α/(1-s))) := by
  rw [Wedge.V, termA hp, termB hp, termC hp, wall_eq hp, outer_correction hp s, Param.pressure]
  vector [add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp.σ_pos.le hs)]

omit hp in
lemma L_sub (p : Param ℝ) (s) :
    p.L s - (p.A + p.B*s)^2 = p.AB * (1-s)^2 := by
  vector [p.L_eq s, A_B p, p.AB_eq]

lemma gamma_eq :
    p.γ^2 = p.f0 * (p.A + p.B/p.s0 + p.AB*p.α^2*p.pressure0) := by
  have he : p.f0^2 - p.g^2 = p.AB * p.α^2 := by
    rw [Param.f0, hp.f_sq, g_eq, L_sub, Param.s0, sub_sub_cancel]
  rw [hp.γ_sq, Param.gTerm]
  vector [he, g_eq p, show p.s0 = 1-p.α from rfl, hp.s0_pos, p.AB_eq, A_B p,
    add_pos hp.g_pos hp.f0_pos]

lemma star : m.star = unit m p * p.γ^2 := by
  have he : p.α / (1-p.s0) = 1 := by rw [Param.s0, sub_sub_cancel, div_self hp.α_pos.ne']
  rw [Wedge.star, ← angle_euler hp, potential hp hp.s0_pos.le, he, gamma_eq hp, mul_assoc]
  rfl

lemma scale_eq : m.bStar = scale m * p.lambda * p.γ := by
  apply (sq_eq_sq₀ hp.pos.bStar_pos.le (mul_pos (mul_pos hp.scale_pos hp.lambda_pos) hp.γ_pos).le).mp
  rw [hp.pos.bStar_sq, star hp, unit]
  vector

/-! ## Projection about Euler -/

def q (z : ℝ) := z^2 - 1

def dist (p : Param ℝ) (z : ℝ) := root (p.distSq (q z))

def phi (m : Wedge) (p : Param ℝ) (z : ℝ) :=
  m.theta .B + arctan (p.β * q z)

lemma phi_zero : phi m p 0 = 0 := by
  have h := hp.pos.angle_mem (Ioo_subset_Icc_self (hp.pos.theta_mem .B))
  rw [phi, q, zero_pow two_ne_zero, zero_sub, mul_neg_one, tanB hp, arctan_neg,
    arctan_tan h.1 h.2, add_neg_cancel]

lemma phi_lt {x y} (h : x^2 < y^2) : phi m p x < phi m p y :=
  add_lt_add_right (arctan_strictMono (mul_lt_mul_of_pos_left (by unfold q; est [h]) hp.β_pos)) _

omit hp in
lemma phi_neg (m : Wedge) (p : Param ℝ) (z : ℝ) : phi m p (-z) = phi m p z := by
  simp [phi, q]

private lemma tan_sub_angle (s t) :
    tan (angle p s - angle p t) = p.Q * (s-t) / (p.A + p.B*s*t) := by
  rw [tan_eq_sin_div_cos, sin_sub, cos_sub]
  simp only [sin_angle hp, cos_angle hp]
  vector [cos_sq hp, sin_sq hp, sin_cos hp, hp.f_pos s, hp.f_pos t]

lemma angle_sE (hr : p.Ready) : angle p p.sE ∈ Ioo 0 m.alpha :=
  angle_mem hp ⟨hr.1, hp.sE_lt_s0.trans hp.s0_lt⟩

lemma phi_entry (hr : p.Ready) : phi m p (3/2) = m.alpha - angle p p.sE := by
  have h : tan (angle p p.s0 - angle p p.sE) = p.β * q (3/2) := by
    rw [tan_sub_angle hp, q, Param.β, div_eq_iff
      (add_pos hp.A_pos (mul_pos (mul_pos hp.B_pos hp.s0_pos) hr.1)).ne', Param.sE, Param.tE]
    have hn : 0 < 1 + p.B * p.s0 * p.α / p.g * (5/4) := by
      est [hp.B_pos, hp.s0_pos, hp.α_pos, hp.g_pos]
    vector [g_eq p, hp.g_pos, hn, show p.s0 = 1-p.α from rfl]
  obtain ⟨h₁, h₂⟩ := angle_sE hp hr
  rw [phi, ← h, angle_euler hp, arctan_tan]
  · vector [show m.theta .B = m.alpha - m.theta .A from rfl]
  · est [hp.pos.theta_pos .A, hp.pos.alpha_lt, h₂]
  · est [hp.pos.theta_lt .A, hp.pos.alpha_lt, h₁]

lemma phi_mem (hr : p.Ready) {z : ℝ} (hz : z ∈ Icc (-1) (3/2)) :
    phi m p z ∈ Ico 0 m.alpha := by
  rcases hz with ⟨hz₁, hz₂⟩
  constructor
  · rcases eq_or_ne z 0 with rfl | h
    · exact (phi_zero hp).ge
    · exact ((phi_zero hp).symm.trans_lt (phi_lt hp (by est [h]))).le
  · have h : phi m p (3/2) < m.alpha := by
      rw [phi_entry hp hr]
      exact sub_lt_self _ (angle_sE hp hr).1
    rcases hz₂.eq_or_lt with rfl | hz₂
    · exact h
    · exact (phi_lt hp (by est [hz₁, hz₂])).trans h

lemma phi_pos {z : ℝ} (hz : z ≠ 0) : 0 < phi m p z :=
  (phi_zero hp).symm.trans_lt (phi_lt hp (by est [hz]))

omit hp

lemma distSq_pos (p : Param ℝ) (q) : 0 < p.distSq q := by rw [Param.distSq]; est
lemma dist_pos (p : Param ℝ) (z) : 0 < dist p z := root_pos (distSq_pos p _)
lemma dist_sq (p : Param ℝ) (z) : dist p z ^ 2 = 1 + (p.β * q z)^2 :=
  sq_root (distSq_pos p _).le

def projection (m : Wedge) (p : Param ℝ) (z : ℝ) := m.alpha - phi m p z

private structure Term (m : Wedge) (p : Param ℝ) (a : ℝ) (g : ℝ → ℝ)
    (g' h w : ℝ) : Prop where
  gap : 0 < g (m.theta .A)
  slope : -(p.β * g') = g (m.theta .A) * h
  weight : (a / g (m.theta .A)) * h^2 = m.star * p.β^2 * w
  sin (z : ℝ) : g (projection m p z) = (g (m.theta .A) - p.β * q z * g') / dist p z

namespace Term

variable {a : ℝ} {g : ℝ → ℝ} {g' h w : ℝ}

include hp in
private lemma second (t : Term m p a g g' h w) :
    Wedge.recp'' a (g (m.theta .A)) g' = a / g (m.theta .A) + 2*m.star*w := by
  rw [Wedge.recp'']
  vector [t.slope, t.weight, t.gap, hp.β_pos]

private lemma positive (t : Term m p a g g' h w) {z} (hz : 0 < g (projection m p z)) :
    0 < 1 + h * q z := by
  have he : g (projection m p z) * dist p z = g (m.theta .A) * (1+h*q z) := by
    vector [t.sin z, t.slope, dist_pos p z]
  est [t.gap, hz, dist_pos p z, he]

private lemma expand (t : Term m p a g g' h w) {z} (hz : 0 < 1+h*q z) :
    a / g (projection m p z) = dist p z *
      (a / g (m.theta .A) - p.β*q z*Wedge.recp' a (g (m.theta .A)) g'
      + m.star*(p.β*q z)^2 * (w / (1+h*q z))) := by
  have he : g (projection m p z) = g (m.theta .A) * (1+h*q z) / dist p z := by
    vector [t.sin z, t.slope]
  rw [he, Wedge.recp']
  vector [t.weight, t.slope, t.gap, hz]

end Term

private lemma gap_projection (m : Wedge) (p : Param ℝ) (D : Wall) (z : ℝ) :
    m.gap D (projection m p z) =
      (m.gap D (m.theta .A) - p.β*q z*m.gap' D (m.theta .A)) / dist p z := by
  have h : projection m p z = m.theta .A - arctan (p.β*q z) := by
    rw [projection, phi]
    vector [show m.theta .B = m.alpha - m.theta .A from rfl]
  rw [Wedge.gap, Wedge.gap, Wedge.gap', dist, Param.distSq, root_eq]
  cases D
  · rw [m.ang_A, m.ang_A, h, sin_sub, cos_arctan, sin_arctan, Wall.sgn_A]
    vector
  · rw [m.ang_B, m.ang_B, h, sub_sub_eq_add_sub, add_sub_right_comm, sin_add, cos_arctan,
      sin_arctan, Wall.sgn_B]
    vector

include hp

private lemma w0 : m.star * p.w0 = unit m p * p.f p.s0 := by
  rw [star hp, Param.w0, Param.f0]
  vector [hp.γ_pos]

private lemma A_term :
    Term m p (m 1 * m 2) (m.gap .A) (m.gap' .A (m.theta .A)) (-p.uA) p.wA := by
  refine ⟨hp.pos.gap_pos _ (hp.pos.theta_mem _), ?_, ?_, gap_projection m p _⟩
  · have h : p.β = tan (m.theta .A) * p.uA := by
      rw [← tanA hp, Param.tanA, Param.uA, Param.β]
      vector [hp.Q_sq, p.AB_eq, hp.Q_pos, hp.s0_pos]
    rw [Wedge.gap', Wedge.gap, m.ang_A, Wall.sgn_A, h, tan_eq_sin_div_cos]
    vector [hp.pos.cos_theta_pos .A]
  · rw [← angle_euler hp, termA hp, Param.uA, Param.β, Param.wA]
    vector [hp.Q_sq, p.AB_eq, w0 hp]

private lemma B_term :
    Term m p (m 1 * m 0) (m.gap .B) (m.gap' .B (m.theta .A)) 1 p.wB := by
  refine ⟨hp.pos.gap_pos _ (hp.pos.theta_mem _), ?_, ?_, gap_projection m p _⟩
  · rw [Wedge.gap', Wedge.gap, m.ang_theta, Wall.sgn_B, tanB hp, tan_eq_sin_div_cos]
    vector [hp.pos.cos_theta_pos .B]
  · rw [← angle_euler hp, termB hp, wall_eq hp,
      show 1-p.s0 = p.α from sub_sub_cancel .., Param.β, Param.wB]
    vector [w0 hp, hp.Q_sq, hp.g_pos, hp.α_pos]

private lemma C_term :
    Term m p (m 0 * m 2) m.span (m.span' (m.theta .A)) p.uC p.wC := by
  refine ⟨hp.pos.span_pos (Ioo_subset_Icc_self (hp.pos.theta_mem _)), ?_, ?_, ?_⟩
  · rw [Wedge.span', mul_add, neg_add, (A_term hp).slope, (B_term hp).slope,
      ← angle_euler hp, gapA hp, gapB hp, gapC hp, Param.uC, Param.uA, Param.rProj]
    vector [g_eq p, hp.s0_pos, hp.B_pos, show p.s0 = 1-p.α from rfl,
      add_pos one_pos (mul_pos hp.σ_pos hp.s0_pos), hp.g_pos, one_sigma hp]
  · rw [← angle_euler hp, termC hp, outer0 hp, Param.uC, Param.β, Param.wC]
    vector [w0 hp, hp.Q_sq, p.AB_eq]
  · intro z
    rw [Wedge.span, Wedge.span, Wedge.span', gap_projection, gap_projection]
    vector

private lemma sum_weight : m.nu = p.wA + p.wB + p.wC := by
  have h := hp.pos.V''_eq .A (hp.pos.theta_mem .A)
  simp only [hp.pos.V''_theta, Wall.other_A, Wedge.mass, Wall.idx] at h
  rw [(A_term hp).second hp, (B_term hp).second hp, (C_term hp).second hp] at h
  have hs := show m.star = m.V (m.theta .A) from rfl
  rw [Wedge.V] at hs
  vector [h, hs, hp.pos.star_pos]

lemma earlyP : p.earlyP = m.p := by
  have he : 1/4 + 4 * p.J 1 = (9 + 16*m.nu) / 2^2 := by
    simp only [Param.J, Param.distSq, one_pow, sub_self, mul_zero, zero_pow two_ne_zero,
      add_zero, sub_zero, root_eq, sqrt_one]
    vector [sum_weight hp]
  rw [Param.earlyP, he, root_eq, sqrt_div' _ (sq_nonneg _), sqrt_sq zero_le_two, Wedge.p]
  vector

private lemma denom_pos (hr : p.Ready) {z} (hz : z ∈ Icc (-1) (3/2)) :
    0 < 1 + (-p.uA) * q z ∧ 0 < 1 + p.uC * q z := by
  have h : projection m p z ∈ Ioc 0 m.alpha := by
    obtain ⟨h₁,h₂⟩ := phi_mem hp hr hz
    exact ⟨sub_pos.mpr h₂, sub_le_self _ h₁⟩
  exact ⟨(A_term hp).positive (div_pos (hp.pos.sin_pos' h) (hp.pos.sqrt_mu_pos _)),
    (C_term hp).positive (hp.pos.span_pos (Ioc_subset_Icc_self h))⟩

omit hp in
lemma J_eq (p : Param ℝ) (z) : p.J z =
    z^2 / (1+dist p z)
    + dist p z * (p.wB + z^2 * (p.wA / (1 + (-p.uA) * q z) + p.wC / (1+p.uC*q z))) := by
  rw [neg_mul, ← sub_eq_add_neg]
  rfl

lemma J_pos (hr : p.Ready) {z} (hz : z ∈ Icc (-1) (3/2)) : 0 < p.J z := by
  have h₀ : 0 < p.w0 := div_pos hp.f0_pos (pow_pos hp.γ_pos _)
  have hA : 0 < p.wA := div_pos (mul_pos h₀ hp.A_pos) (pow_pos hp.s0_pos _)
  have hB : 0 < p.wB := mul_pos (mul_pos h₀ (pow_pos hp.g_pos _)) hp.H_pos
  have hC : 0 ≤ p.wC := by
    rw [Param.wC]
    est [h₀, hp.B_pos, hp.σ_pos, hp.δ_pos, hp.ci_pos]
  obtain ⟨ha,hc⟩ := denom_pos hp hr hz
  rw [J_eq]
  exact add_pos_of_nonneg_of_pos
    (div_nonneg (sq_nonneg _) (add_pos one_pos (dist_pos p z)).le)
    (mul_pos (dist_pos p z)
      (add_pos_of_pos_of_nonneg hB (mul_nonneg (sq_nonneg _) (add_nonneg
        (div_pos hA ha).le (div_nonneg hC hc.le)))))

omit hp in
lemma distSq_cont (p : Param ℝ) : Continuous p.distSq :=
  continuous_const.add ((continuous_const.mul continuous_id).pow 2)

lemma J_cont (hr : p.Ready) {z} (hz : z ∈ Icc (-1) (3/2)) : ContinuousAt p.J z := by
  have hs := (continuousAt_id (x := z)).pow 2
  have hq : ContinuousAt q z := hs.sub continuousAt_const
  have hd : ContinuousAt (dist p) z := (continuous_root.comp (distSq_cont p)).continuousAt.comp hq
  have hf (a b : ℝ) (h : 0 < 1 + b * q z) :
      ContinuousAt (fun z => a / (1+b*q z)) z :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul hq)) h.ne'
  obtain ⟨ha,hc⟩ := denom_pos hp hr hz
  rw [funext (J_eq p)]
  exact (hs.div (continuousAt_const.add hd) (add_pos one_pos (dist_pos p z)).ne').add
    (hd.mul (continuousAt_const.add (hs.mul ((hf _ _ ha).add (hf _ _ hc)))))

private lemma project_sum (hr : p.Ready) {z} (hz : z ∈ Icc (-1) (3/2)) (hn : z ≠ 0) :
    m.V (projection m p z) / m.star =
      dist p z * (1 + (p.β*q z)^2 *
      (p.wB/z^2 + (p.wA / (1 + (-p.uA)*q z) + p.wC / (1+p.uC*q z)))) := by
  have h := hp.pos.V'_eq .A (hp.pos.theta_mem .A)
  simp only [hp.pos.V'_theta, Wall.other_A, Wedge.mass, Wall.idx] at h
  have hs := show m.star = m.V (m.theta .A) from rfl
  rw [Wedge.V] at hs
  obtain ⟨ha,hc⟩ := denom_pos hp hr hz
  have he : 1 + 1*q z = z^2 := by rw [q]; vector
  have hb : 0 < 1 + 1*q z := he.symm ▸ sq_pos_of_ne_zero hn
  rw [div_eq_iff hp.pos.star_pos.ne', Wedge.V,
    (A_term hp).expand ha, (B_term hp).expand hb, (C_term hp).expand hc, he]
  vector [h, hs]

lemma project (hr : p.Ready) {z} (hz : z ∈ Icc (-1) (3/2)) (hn : z ≠ 0) :
    z^2 * (m.V (projection m p z) / m.star - 1) = (p.β*q z)^2 * p.J z := by
  rw [project_sum hp hr hz hn, J_eq]
  vector [dist_sq p z, hn, add_pos one_pos (dist_pos p z)]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Charts

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Charts
open Set Filter Topology Real Arc

/-! ## Through a wall -/

/-- Fill in at a wall crossing by continuity. -/
lemma fill {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {x} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hd : ∀ᶠ y in 𝓝[≠] x, HasDerivAt f (g y) y) :
    HasDerivAt f (g x) x := by
  have ds : DifferentiableOn ℝ f {y | HasDerivAt f (g y) y} :=
    fun _ h => h.differentiableAt.differentiableWithinAt
  have ht : Tendsto (deriv f) (𝓝[≠] x) (𝓝 (g x)) :=
    (hg.mono_left nhdsWithin_le_nhds).congr' (hd.mono fun _ h => h.deriv.symm)
  have hl := hasDerivWithinAt_Iic_of_tendsto_deriv ds hf.continuousWithinAt
    (nhdsLT_le_nhdsNE x hd) (ht.mono_left (nhdsLT_le_nhdsNE x))
  have hr := hasDerivWithinAt_Ici_of_tendsto_deriv ds hf.continuousWithinAt
    (nhdsGT_le_nhdsNE x hd) (ht.mono_left (nhdsGT_le_nhdsNE x))
  simpa using hl.union hr

/-- Follow both signs of the angle coordinate through the wall. -/
def signed (f : ℝ → ℝ) (z : ℝ) := if 0 ≤ z then f z else -f z

lemma signed_cont {f : ℝ → ℝ} (hf : Continuous f) (hz : f 0 = 0) :
    Continuous (signed f) :=
  hf.if_le hf.neg continuous_const continuous_id (by rintro _ rfl; rw [hz, neg_zero])

lemma signed_deriv {f : ℝ → ℝ} {z a} (hz : z ≠ 0) (hd : HasDerivAt f (z * a) z) :
    HasDerivAt (signed f) (|z| * a) z := by
  rcases hz.lt_or_gt with hz|hz
  · rw [abs_of_neg hz, neg_mul]
    exact hd.neg.congr_of_eventuallyEq ((eventually_lt_nhds hz).mono fun _ h => ite_eq_right h.not_ge)
  · rw [abs_of_pos hz]
    exact hd.congr_of_eventuallyEq ((eventually_gt_nhds hz).mono fun _ h => ite_eq_left h.le)

lemma signed_mono {f : ℝ → ℝ} (hz : f 0 = 0) (h : ∀ x y, x^2 < y^2 → f x < f y) :
    StrictMono (signed f) := by
  intro x y hxy
  rw [signed, signed]
  rcases lt_or_ge y 0 with hy|hy
  · rw [ite_eq_right hy.not_ge, ite_eq_right (hxy.trans hy).not_ge]
    exact neg_lt_neg (h _ _ (by est [hy, hxy]))
  rw [ite_eq_left hy]
  split
  · exact h _ _ (by est [‹0 ≤ x›, hxy])
  · have hx := h 0 x (by est [‹¬0 ≤ x›])
    rcases hy.eq_or_lt with rfl|hy
    · est [hx, hz]
    · est [hx, hz, h 0 y (by est [hy])]

/-! ## Both local arcs -/

variable {m : Wedge} {p : Param ℝ} (hp : Realizes m p) (hr : p.Ready)
variable {D : Wall} {delay : ℝ} {f : ℝ → Plane} (hf : IsArc m D delay f)

private lemma phi_deriv (m : Wedge) (p : Param ℝ) (z) :
    HasDerivAt (phi m p) (z * (2 * p.β / p.distSq (q z))) z := by
  have hq : HasDerivAt q (2*z) z :=
    ((hasDerivAt_pow 2 z).sub_const 1).congr_deriv (by vector)
  refine (((hasDerivAt_arctan _).comp z (hq.const_mul p.β)).const_add _).congr_deriv ?_
  rw [Param.distSq]
  vector

def ell (m : Wedge) (p : Param ℝ) := signed (phi m p)

include hp

private lemma ell_mono : StrictMono (ell m p) :=
  signed_mono (phi_zero hp) (fun _ _ => phi_lt hp)

private lemma ell_cont : Continuous (ell m p) :=
  signed_cont (continuous_iff_continuousAt.mpr (fun z => (phi_deriv m p z).continuousAt))
    (phi_zero hp)

omit hp

lemma ell_one (m : Wedge) (p : Param ℝ) : ell m p 1 = mid m .B := by
  simp [ell, signed, phi, q, mid]

private lemma ell_neg (m : Wedge) (p : Param ℝ) : ell m p (-1) = -m.theta .B := by
  simp [ell, signed, phi, q]

private lemma ell_deriv (m : Wedge) (p : Param ℝ) {z} (hz : z ≠ 0) :
    HasDerivAt (ell m p) (|z| * (2*p.β / p.distSq (q z))) z :=
  signed_deriv hz (phi_deriv m p z)

private def rateV (p : Param ℝ) (z v : ℝ) :=
  p.β * p.lastW z v / p.distSq (q z)

private def rateZ (p : Param ℝ) (z v Z : ℝ) :=
  3 * p.β * z^2 * (1-v*Z) / (p.lastW z v * p.distSq (q z))

private def Regular (p : Param ℝ) (g : ℝ → Plane) (z : ℝ) :=
  HasDerivAt (fun z => (g z).1) (rateV p z (g z).1) z ∧
  HasDerivAt (fun z => (g z).2) (rateZ p z (g z).1 (g z).2) z

include hp hr

private lemma W_arg {z v} (hz : z ∈ Icc (-1) (3/2)) (hv : v ∈ Ioo (-1) 1) :
    0 < z^2 * (1-v^2) + p.lastJ z := by
  rw [Param.lastJ]
  est [J_pos hp hr hz, hv.1, hv.2, hp.β_pos]

private lemma fill_reg {g : ℝ → Plane} {z} (hz : z ∈ Icc (-1) (3/2))
    (hv : (g z).1 ∈ Ioo (-1) 1) (hc : ContinuousAt g z)
    (hd : ∀ᶠ x in 𝓝[≠] z, Regular p g x) :
    Regular p g z := by
  have hs := (continuousAt_id (x := z)).pow 2
  have hq : ContinuousAt q z := hs.sub continuousAt_const
  have hD := (distSq_cont p).continuousAt.comp hq
  have hJ : ContinuousAt p.lastJ z :=
    ((continuousAt_const.mul hq).pow 2).mul (J_cont hp hr hz)
  have hW : ContinuousAt (fun x => p.lastW x (g x).1) z :=
    continuous_root.continuousAt.comp ((hs.mul (continuousAt_const.sub (hc.fst.pow 2))).add hJ)
  have h₁ : ContinuousAt (fun x => rateV p x (g x).1) z :=
    (continuousAt_const.mul hW).div hD (distSq_pos p _).ne'
  have h₂ : ContinuousAt (fun x => rateZ p x (g x).1 (g x).2) z :=
    ((continuousAt_const.mul hs).mul (continuousAt_const.sub (hc.fst.mul hc.snd))).div
      (hW.mul hD) (mul_pos (root_pos (W_arg hp hr hz hv)) (distSq_pos p _)).ne'
  exact ⟨fill hc.fst h₁ (hd.mono (fun _ h => h.1)), fill hc.snd h₂ (hd.mono (fun _ h => h.2))⟩

include hf

private lemma rates {L : ℝ → ℝ} (hc : Continuous L)
    (proj : ∀ z, Projects m (L z) (projection m p z))
    (dL : ∀ z, z ≠ 0 → HasDerivAt L (|z| * (2*p.β / p.distSq (q z))) z)
    {z} (hz : z ∈ Ioo (-1) (3/2)) (hL : L z ∈ Ioo (start m D) (finish m D)) :
    Regular p (fun x => f (L x)) z := by
  have hm := isOpen_Ioo.mem_nhds hL
  refine fill_reg hp hr (Ioo_subset_Icc_self hz) (hf.mem (Ioo_subset_Ioc_self hL))
    ((hf.continuous.continuousAt (mem_of_superset hm Ioo_subset_Icc_self)).comp hc.continuousAt) ?_
  have hn : ∀ᶠ x in 𝓝[≠] z, x ≠ 0 := by
    rcases eq_or_ne z 0 with rfl|h
    · exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds h)
  filter_upwards [hn, mem_nhdsWithin_of_mem_nhds (hc.continuousAt hm),
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hz)] with x hx hxL hx'
  have hx' := Ioo_subset_Icc_self hx'
  have hpj : projection m p x ∈ Ioo 0 m.alpha :=
    ⟨sub_pos.mpr (phi_mem hp hr hx').2, sub_lt_self _ (phi_pos hp hx)⟩
  obtain ⟨w, hw, he, hv, ht⟩ := hf.field hxL (proj x) hpj
  have eq : p.lastW x (f (L x)).1 = |x| * w := by
    have hj := project hp hr hx' hx
    have hs : x^2 * (1-(f (L x)).1^2) + p.lastJ x = (|x| * w)^2 := by
      change _ + (p.β * q x)^2 * p.J x = _
      rw [← hj, ← he, mul_pow, sq_abs]
      vector
    rw [Param.lastW, hs, root_eq, sqrt_sq (mul_nonneg (abs_nonneg _) hw.le)]
  refine ⟨(hv.comp x (dL x hx)).congr_deriv ?_, (ht.comp x (dL x hx)).congr_deriv ?_⟩
  · rw [rateV, eq]
    vector
  · rw [rateZ, eq, ← sq_abs]
    vector [abs_pos.mpr hx]

omit hp hr hf

/-! ## Early arc -/

def E (m : Wedge) (p : Param ℝ) (D : Wall) (x : ℝ) := ell m p (D.sgn+x)

def early (m : Wedge) (p : Param ℝ) (D : Wall) (f : ℝ → Plane) (x : ℝ) :=
  let e := f (E m p D x)
  if x = 0 then p.earlyInit else
    ((e.1+1) / (p.β*x)^2, (e.2+1) / (p.β*x)^2)

lemma xe_pos (D) : 0 < xe D := by cases D <;> simp only [xe, Wall.sgn] <;> est

lemma early_zero (m : Wedge) (p : Param ℝ) (D : Wall) (f : ℝ → Plane) :
    early m p D f 0 = p.earlyInit := ite_eq_left rfl

private lemma E_zero (m : Wedge) (p : Param ℝ) (D) :
    E m p D 0 = start m D := by
  rw [E, add_zero, start]
  cases D
  · rw [Wall.sgn_A, ell_one, mid, one_mul]
  · rw [Wall.sgn_B, ell_neg, neg_one_mul]

private lemma early_proj (m : Wedge) (p : Param ℝ) (z) :
    Projects m (ell m p z) (projection m p z) := by
  rw [Projects, projection, sub_sub_cancel, ell, signed]
  split
  · exact .inr (.inl rfl)
  · exact .inl rfl

include hp

private lemma E_mono (D) : StrictMono (E m p D) :=
  fun _ _ h => ell_mono hp (by est [h])

private lemma E_cont (D) : Continuous (E m p D) :=
  (ell_cont hp).comp (continuous_const.add continuous_id)

include hr in
lemma E_xe (D) : E m p D (xe D) = m.alpha - angle p p.sE := by
  rw [E, xe, add_sub_cancel, ell, signed, ite_eq_left (by est), phi_entry hp hr]

lemma start_lt (D) : start m D < m.alpha := by
  have h := hp.pos.theta_mem .B
  cases D <;> simp only [start, Wall.sgn] <;> est [h.1, h.2]

private lemma below_finish (D) : m.alpha < finish m D := by
  have h := hp.pos.theta_mem .B
  cases D <;> simp only [finish, start, Wall.sgn] <;> est [h.1, h.2]

include hr in
lemma E_in {x} (hx : x ∈ Ioc 0 (xe D)) : E m p D x ∈ Ioo (start m D) (finish m D) := by
  refine ⟨(E_zero m p D).symm.trans_lt (E_mono hp D hx.1),
    ((E_mono hp D).monotone hx.2).trans_lt ?_⟩
  rw [E_xe hp hr]
  exact (sub_lt_self _ (angle_sE hp hr).1).trans (below_finish hp D)

omit hp in
private lemma E_deriv (m : Wedge) (p : Param ℝ) (D) : HasDerivAt (E m p D) (2*p.β) 0 := by
  have hd := (hasDerivAt_id' (0:ℝ)).const_add D.sgn
  have hz : D.sgn + 0 ≠ 0 := by est [D.sgn_sq]
  refine ((ell_deriv m p hz).comp 0 hd).congr_deriv ?_
  have ha : |D.sgn| = 1 := by cases D <;> simp
  rw [add_zero, ha, q, D.sgn_sq, Param.distSq]
  vector

private lemma initial {g : ℝ → ℝ} {c}
    (h : Tendsto (fun y => (g y + 1) / (y-start m D)^2) (𝓝[>] (start m D)) (𝓝 c)) :
    Tendsto (fun x => (g (E m p D x) + 1) / (p.β*x)^2) (𝓝[>] 0) (𝓝 (4*c)) := by
  have hp₀ : ∀ᶠ x in 𝓝[>] 0, start m D < E m p D x :=
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).mono fun _ hx =>
      (E_zero m p D).symm.trans_lt (E_mono hp D hx)
  have ht : Tendsto (E m p D) (𝓝[>] 0) (𝓝[>] (start m D)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(E_zero m p D) ▸ (E_cont hp D).continuousAt.continuousWithinAt,
      hp₀⟩
  have hd := (E_deriv m p D).tendsto_slope_zero_right
  simp only [smul_eq_mul, zero_add, E_zero] at hd
  rw [show (4:ℝ) = (2*p.β / p.β)^2 by vector [hp.β_pos]]
  refine (((hd.div_const _).pow 2).mul (h.comp ht)).congr' ?_
  filter_upwards [hp₀] with x hx
  rw [Function.comp_apply]
  vector [hx]

include hf hr in
lemma early_cont : ContinuousOn (early m p D f) (Icc 0 (xe D)) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl|hx₀
  · have hp3 : 3 < m.p := by rw [Wedge.p]; est [hp.pos.one_lt_nu]
    have he : early m p D f 0 =
        (4*(m.p/8), 4*((3/2)*(m.p/8)/(m.p-3/2))) := by
      rw [early_zero, Param.earlyInit, earlyP hp]
      vector [show 3/2 < m.p by est [hp3]]
    have h : ContinuousWithinAt (early m p D f) (Ioi 0) 0 := by
      rw [ContinuousWithinAt, he]
      refine ((initial hp (g := fun x => (f x).1) hf.asym_v).prodMk_nhds
        (initial hp (g := fun x => (f x).2) hf.asym_t)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (ite_eq_right (ne_of_gt hx)).symm
    exact (continuousWithinAt_insert_self.mpr h).mono fun _ hy =>
      hy.1.eq_or_lt.imp Eq.symm id
  · have h := E_in hp hr ⟨hx₀, hx.2⟩
    have hc := (hf.continuous.continuousAt (Icc_mem_nhds h.1 h.2)).comp
      ((E_cont hp D).continuousAt)
    have hd : ContinuousAt (fun y => (p.β*y)^2) x :=
      (continuousAt_const.mul continuousAt_id).pow 2
    have hn := (pow_pos (mul_pos hp.β_pos hx₀) 2).ne'
    have h1 : ContinuousAt (fun _ => (1:ℝ)) x := continuousAt_const
    refine ContinuousAt.continuousWithinAt ((((hc.fst.add h1).div hd hn).prodMk
      ((hc.snd.add h1).div hd hn)).congr ?_)
    exact (eventually_ne_nhds hx₀.ne').mono fun _ hy => (ite_eq_right hy).symm

lemma early_pair (f : ℝ → Plane) {x} (hx : 0 < x) :
    (f (E m p D x)).1 = (p.β*x)^2 * (early m p D f x).1 - 1 ∧
    (f (E m p D x)).2 = (p.β*x)^2 * (early m p D f x).2 - 1 := by
  simp only [early, ite_eq_right hx.ne', mul_div_cancel₀ _ (pow_pos (mul_pos hp.β_pos hx) 2).ne',
    add_sub_cancel_right, and_self]

private lemma early_rate {x v Z} (r : Plane) (hx : 0 < x)
    (h : v = (p.β*x)^2 * r.1 - 1 ∧ Z = (p.β*x)^2 * r.2 - 1) :
    (rateV p (D.sgn+x) v / p.β^2, rateZ p (D.sgn+x) v Z / p.β^2) =
    (2*x) • p.earlyField D.sgn x r := by
  let z := D.sgn+x
  have hv : p.earlyV x r.1 = v := h.1.symm
  have hw : p.lastW z v = (p.β*x) * p.earlyW D.sgn x r.1 := by
    have he : z^2*(1-v^2) + p.lastJ z =
        (p.β*x)^2 * ((z+D.sgn)^2*p.J z + z^2*(1-v)*r.1) := by
      rw [Param.lastJ]
      vector [h.1, show z^2-1 = x*(z+D.sgn) by dsimp [z]; vector [D.sgn_sq]]
    rw [Param.lastW, he, root_eq, sqrt_mul (sq_nonneg _), sqrt_sq (mul_pos hp.β_pos hx).le]
    simp only [Param.earlyW, hv, root_eq, z]
  have he : 1-v*Z = (p.β*x)^2 * (r.1 - v*r.2) := by vector [h.1, h.2]
  dsimp only [z] at hw
  simp only [Param.earlyField, hv, rateV, rateZ, hw, he, q]
  vector [hp.β_pos, hx]

include hf hr in
lemma early_deriv {x} (hx : x ∈ Ioo 0 (xe D)) :
    HasDerivAt (fun y => y^2 • early m p D f y)
      ((2*x) • p.earlyField D.sgn x (early m p D f x)) x := by
  have hz : D.sgn+x ∈ Ioo (-1) (3/2) :=
    ⟨by est [D.sgn_sq, hx.1], by est [show x < 3/2 - D.sgn from hx.2]⟩
  obtain ⟨hv,hz⟩ := rates hp hr hf (ell_cont hp) (early_proj m p) (@ell_deriv m p)
    hz (E_in hp hr ⟨hx.1, hx.2.le⟩)
  rw [← early_rate hp _ hx.1 (early_pair hp f hx.1)]
  have hv' := ((hv.comp_const_add D.sgn x).add_const 1).div_const (p.β^2)
  have hz' := ((hz.comp_const_add D.sgn x).add_const 1).div_const (p.β^2)
  refine (hv'.prodMk hz').congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx.1] with y hy
  change _ = (((f (E m p D y)).1+1)/p.β^2, ((f (E m p D y)).2+1)/p.β^2)
  obtain ⟨he,he'⟩ := early_pair hp (D := D) f hy
  vector [he, he', hp.β_pos]

lemma early_B (hB : IsArc m .B delay f) :
    p.earlyV 2 (early m p .B f 2).1 = m.first .B := by
  have he : E m p .B 2 = mid m .B := by
    rw [E, Wall.sgn_B, show (-1:ℝ)+2 = 1 by vector, ell_one]
  exact (early_pair hp f zero_lt_two).1.symm.trans (by rw [he, hB.middle])

omit hp

/-! ## Last arc -/

def L (m : Wedge) (p : Param ℝ) (z) := 2*m.alpha + ell m p z

def last (m : Wedge) (p : Param ℝ) (f : ℝ → Plane) (z : ℝ) :=
  let e := f (L m p z)
  ((e.1 - m.first .A)/p.β, (e.2 - e.1)/p.β)

lemma L_neg (m : Wedge) (p : Param ℝ) : L m p (-1) = mid m .A := by
  rw [L, ell_neg, mid, sub_eq_add_neg]

lemma L_one (m : Wedge) (p : Param ℝ) : L m p 1 = finish m .A := by
  rw [L, ell_one, mid, finish, start, Wall.sgn_A, one_mul]

include hp

lemma mid_gt : m.alpha < mid m .A := by
  rw [mid]
  est [hp.pos.theta_lt .B]

private lemma L_mono : StrictMono (L m p) :=
  fun _ _ h => by rw [L,L]; est [ell_mono hp h]

private lemma L_cont : Continuous (L m p) := continuous_const.add (ell_cont hp)

private lemma L_gt {z} (hz : -1 ≤ z) : start m .A < L m p z :=
  ((start_lt hp _).trans (mid_gt hp)).trans_le
    ((L_neg m p).symm.trans_le ((L_mono hp).monotone hz))

lemma last_cont (hA : IsArc m .A delay f) : ContinuousOn (last m p f) (Icc (-1) 1) := by
  have h := hA.continuous.comp (L_cont hp).continuousOn
    (s := Icc (-1) 1) (fun _ hz => ⟨(L_gt hp hz.1).le,
      ((L_mono hp).monotone hz.2).trans_eq (L_one ..)⟩)
  exact ((h.fst.sub continuousOn_const).div_const _).prodMk ((h.snd.sub h.fst).div_const _)

lemma last_v (f : ℝ → Plane) (z) :
    p.lastV (m.first .A) (last m p f z).1 = (f (L m p z)).1 := by
  simp only [Param.lastV, last, mul_div_cancel₀ _ hp.β_pos.ne', add_sub_cancel]

include hr

private lemma last_rate {z v Z vA} (hz : z ∈ Icc (-1) (3/2)) (hv : v ∈ Ioo (-1) 1) :
    (rateV p z v / p.β, (rateZ p z v Z - rateV p z v) / p.β) =
    p.lastField vA z ((v-vA)/p.β, (Z-v)/p.β) := by
  have h1 : 0 < 1-v^2 := by est [hv.1, hv.2]
  have hw : 0 < p.lastW z v := root_pos (W_arg hp hr hz hv)
  have he : p.lastW z v ^ 2 = z^2*(1-v^2) + p.lastJ z := sq_root (W_arg hp hr hz hv).le
  have hj : 0 ≤ p.lastJ z := mul_nonneg (sq_nonneg _) (J_pos hp hr hz).le
  have hc : p.lastJ z / p.lastW z v ∈ Icc 0 (root (p.lastJ z)) :=
    ⟨div_nonneg hj hw.le, by rw [root_eq]; est [he, hj, hw, h1]⟩
  have hv' : p.lastV vA ((v-vA)/p.β) = v := by rw [Param.lastV]; vector [hp.β_pos]
  simp only [Param.lastField, hv', clipDiv_of_mem hc, rateV, rateZ, q]
  vector [hp.β_pos, he, hw, h1]

lemma last_deriv (hA : IsArc m .A delay f) {z} (hz : z ∈ Ioo (-1) 1) :
    HasDerivAt (last m p f) (p.lastField (m.first .A) z (last m p f z)) z := by
  have hL : L m p z ∈ Ioo (start m .A) (finish m .A) :=
    ⟨L_gt hp hz.1.le, (L_mono hp hz.2).trans_eq (L_one ..)⟩
  have hz' : z ∈ Ioo (-1) (3/2) := ⟨hz.1, hz.2.trans (by est)⟩
  have proj (z) : Projects m (L m p z) (projection m p z) := by
    rw [Projects, L, ell, signed, projection]
    split
    · exact .inr (.inr (.inr (by vector)))
    · exact .inr (.inr (.inl (by vector)))
  obtain ⟨hv,ht⟩ := rates hp hr hA (L_cont hp) proj
    (fun _ hn => (ell_deriv m p hn).const_add _) hz' hL
  exact (((hv.sub_const (m.first .A)).div_const _).prodMk ((ht.sub hv).div_const _)).congr_deriv
    (last_rate hp hr (Ioo_subset_Icc_self hz') (hA.mem (Ioo_subset_Ioc_self hL)))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Charts
