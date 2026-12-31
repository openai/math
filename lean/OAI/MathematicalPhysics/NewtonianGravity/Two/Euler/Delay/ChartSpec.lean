module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Formula
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.DelaySpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Ratio
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay
open Set Filter
open scoped Topology

namespace Arc
variable (m : Wedge)

/-- Angle after folding the unfolded coordinate ℓ. -/
def Projects (ℓ θ : ℝ) : Prop :=
  ℓ = -(m.alpha - θ) ∨ ℓ = m.alpha - θ ∨ ℓ = m.alpha + θ ∨
  ℓ = 2 * m.alpha + (m.alpha - θ)

noncomputable section

def start (D : Wall) := D.sgn * m.theta .B

def mid : Wall → ℝ
  | .A => 2 * m.alpha - m.theta .B
  | .B => m.theta .B

def finish (D : Wall) := 2 * m.alpha + start m D

end
end Arc
open Arc

structure IsArc (m : Wedge) (D : Wall) (d : ℝ) (p : ℝ → Plane) : Prop where
  delay : m.InDelay (m.post D) d
  continuous : ContinuousOn p (Icc (start m D) (finish m D))
  initial : p (start m D) = (-1,-1)
  mem {ℓ} : ℓ ∈ Ioc (start m D) (finish m D) → (p ℓ).1 ∈ Ioo (-1) 1
  middle : (p (mid m D)).1 = m.first D
  final : p (finish m D) = (m.second D, (3/2) * m.bStar * d)
  asym_v : Tendsto (fun ℓ => ((p ℓ).1 + 1) / (ℓ - start m D)^2)
    (𝓝[>] (start m D)) (𝓝 (m.p/8))
  asym_t : Tendsto (fun ℓ => ((p ℓ).2 + 1) / (ℓ - start m D)^2)
    (𝓝[>] (start m D)) (𝓝 ((3/2) * (m.p/8) / (m.p - 3/2)))
  field {ℓ θ} : ℓ ∈ Ioo (start m D) (finish m D) → Projects m ℓ θ → θ ∈ Ioo 0 m.alpha →
    ∃ w : ℝ, 0 < w ∧ (p ℓ).1^2 + w^2 = m.V θ / m.star ∧
      HasDerivAt (fun x => (p x).1) (w/2) ℓ ∧
      HasDerivAt (fun x => (p x).2) ((3/2) * (1 - (p ℓ).1 * (p ℓ).2) / w) ℓ

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay

/-!
## Compact parameters of V

The mass relation and some shared algebra for formulas on the far arc.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay
open Set

/-- The V parameters of an ordered wedge. -/
structure Realizes (m : Wedge) (p : Param ℝ) : Prop where
  ordered : m.Ordered
  a_eq : p.a = a m
  δ_eq : p.δ = delta m

namespace Realizes
variable {m : Wedge} {p : Param ℝ} (hp : Realizes m p)
include hp

lemma pos : m.Pos := hp.ordered.pos

lemma M_pos : 0 < M m := add_pos (hp.pos 0) (hp.pos 1)
lemma c_pos : 0 < c m := div_pos (hp.pos 2) hp.M_pos

lemma rad_pos : 0 < rad m :=
  Real.sqrt_pos.2 (div_pos (mul_pos hp.M_pos hp.c_pos) (add_pos zero_lt_one hp.c_pos))

lemma scale_pos : 0 < scale m :=
  mul_pos (mul_pos (Real.sqrt_pos.2 (mul_pos (mul_pos zero_lt_two hp.M_pos)
    (add_pos zero_lt_one hp.c_pos))) hp.rad_pos) (Real.sqrt_pos.2 hp.rad_pos)

lemma a_pos : 0 < p.a := hp.a_eq.symm ▸ div_pos (hp.pos 0) hp.M_pos
lemma m0 : m 0 = M m * p.a := by rw [hp.a_eq, a, mul_div_cancel₀ _ hp.M_pos.ne']
lemma m1 : m 1 = M m * p.b := by
  rw [Param.b, mul_sub, ← hp.m0, M]; vector
lemma m2 : m 2 = M m * c m := (mul_div_cancel₀ _ hp.M_pos.ne').symm
lemma b_eq : p.b = b m := by rw [b, hp.m1, mul_div_cancel_left₀ _ hp.M_pos.ne']
lemma b_pos : 0 < p.b := hp.b_eq.symm ▸ div_pos (hp.pos 1) hp.M_pos
lemma a_half : p.a ≤ 1/2 := by
  rw [hp.a_eq, a, div_le_iff₀ hp.M_pos, M]; est [hp.ordered.ab]
lemma a_lt : p.a < 1 := by rw [← sub_pos]; exact hp.b_pos

lemma δ_pos : 0 < p.δ := hp.δ_eq.symm ▸
  div_pos (hp.pos.gap_theta_pos _) (add_pos (hp.pos.gap_theta_pos _) (hp.pos.gap_theta_pos _))

lemma δ_half : p.δ ≤ 1/2 := by
  have h : m.ratio .B ≤ 1 :=
    (hp.pos.ratio_le_one_iff .B).mpr (hp.ordered.ab.trans hp.ordered.bc)
  rw [Wedge.ratio, Wall.other_B, div_le_iff₀ (hp.pos.gap_theta_pos _)] at h
  rw [hp.δ_eq, delta, Wedge.span]
  est [hp.pos.gap_theta_pos .A, hp.pos.gap_theta_pos .B, h]

lemma δ_lt : p.δ < 1 := by est [hp.δ_half]

lemma den_pos : 0 < p.den := by simp only [Param.den]; est [hp.δ_lt]

end Realizes

/-! ## Euler equation in terms of δ -/

variable {m : Wedge} {p : Param ℝ}

private lemma residual_eqn (hm : m.Pos) (ha : p.a = a m) (hd : p.δ ∈ Ioo 0 1) :
    m.residual .B (p.δ / (1-p.δ)) * (1-p.δ)^3 =
    M m * (p.num - c m * p.δ^3 * p.den) := by
  have hw := sub_pos.mpr hd.2
  have hM : 0 < M m := add_pos (hm 0) (hm 1)
  have hm0 : m 0 = M m * p.a := by rw [ha, a, mul_div_cancel₀ _ hM.ne']
  have hm1 : m 1 = M m * (1-p.a) := by rw [mul_sub, ← hm0, M]; vector
  have hm2 : m 2 = M m * c m := (mul_div_cancel₀ _ hM.ne').symm
  have h : 1 / (1 + p.δ / (1-p.δ))^2 = (1-p.δ)^2 := by vector [hw]
  have k : (p.δ / (1-p.δ))^2 / (1 + p.δ / (1-p.δ))^2 = p.δ^2 := by vector [hw]
  simp only [Wedge.residual, Wall.other_B, Wedge.mass, Wall.idx, hm0, hm1, hm2, h, k,
    Param.num, Param.den, Param.b]
  vector [hw]

/-- Compactification of the mass c as in V.1. -/
lemma delta_iff (hm : m.Pos) (ha : p.a = a m) (hd : p.δ ∈ Ioo 0 1) :
    p.δ = delta m ↔ p.num = c m * p.δ^3 * p.den := by
  have hM : 0 < M m := add_pos (hm 0) (hm 1)
  have hw := sub_pos.mpr hd.2
  rw [← sub_eq_zero (a := p.num), ← mul_eq_zero_iff_left hM.ne', ← residual_eqn hm ha hd,
    mul_eq_zero_iff_right (pow_ne_zero 3 hw.ne'),
    hm.residual_eq_zero_iff _ (div_pos hd.1 hw), Wedge.ratio, Wall.other_B, delta, Wedge.span]
  have h := hm.gap_theta_pos .A
  rw [eq_div_iff (add_pos h (hm.gap_theta_pos .B)).ne', div_eq_div_iff hw.ne' h.ne']
  constructor <;> intro e <;> vector [e]

/-! ## Shared positive quantities -/

namespace Realizes
variable (hp : Realizes m p)
include hp

lemma mass : p.num = c m * p.δ^3 * p.den :=
  (delta_iff hp.pos hp.a_eq ⟨hp.δ_pos, hp.δ_lt⟩).1 hp.δ_eq

lemma num_pos : 0 < p.num :=
  hp.mass.symm ▸ mul_pos (mul_pos hp.c_pos (pow_pos hp.δ_pos _)) hp.den_pos

lemma D_pos : 0 < p.D := div_pos hp.den_pos hp.num_pos

lemma ci_eq : p.ci = 1 / c m := by
  rw [Param.ci, Param.D, hp.mass]; vector [hp.c_pos, hp.den_pos, hp.δ_pos]

lemma ci_pos : 0 < p.ci := mul_pos (pow_pos hp.δ_pos _) hp.D_pos
lemma σ_pos : 0 < p.σ := mul_pos hp.b_pos hp.ci_pos
lemma A_pos : 0 < p.A := div_pos hp.a_pos (add_pos one_pos hp.σ_pos)

lemma B_pos : 0 < p.B := by rw [Param.B, Param.A]; est [hp.σ_pos, hp.a_lt]

end Realizes

/-! ## Normalized masses -/

lemma M_wedge (a c) : M (wedge a c) = 1 := by
  change a + (1-a) = 1; vector

lemma a_wedge (a c) : Delay.a (wedge a c) = a := by rw [Delay.a, M_wedge, div_one]; rfl
lemma b_wedge (a c) : Delay.b (wedge a c) = 1-a := by rw [Delay.b, M_wedge, div_one]; rfl
lemma c_wedge (a c) : Delay.c (wedge a c) = c := by rw [Delay.c, M_wedge, div_one]; rfl

lemma pos_wedge (a c) : (wedge a c).Pos ↔ a ∈ Ioo 0 1 ∧ 0 < c :=
  ⟨fun h => ⟨⟨h 0, sub_pos.mp (h 1)⟩, h 2⟩, fun h i => by
    fin_cases i
    exacts [h.1.1, sub_pos.mpr h.1.2, h.2]⟩

lemma ordered_wedge {a c : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hc : 1 ≤ c) :
    (wedge a c).Ordered := by
  refine ⟨(pos_wedge ..).mpr ⟨⟨ha, by est [ha']⟩, one_pos.trans_le hc⟩, ?_, ?_⟩
  · change a ≤ 1-a; est [ha']
  · change 1-a ≤ c; est [ha, hc]

private theorem cDelta_eq (p : Param ℝ) : cDelta p.a p.δ = p.num / p.den := by
  rw [cDelta, show 2-p.δ = 1+(1-p.δ) by vector]
  rfl

lemma Realizes.cDelta_wedge {c : ℝ} (hp : Realizes (wedge p.a c) p) :
    c * p.δ^3 = cDelta p.a p.δ := by
  rw [cDelta_eq, eq_div_iff hp.den_pos.ne', hp.mass, c_wedge]

lemma realizes_wedgeAt (ha : p.a ∈ Ioc 0 (1/2)) (hd : p.δ ∈ Ioc 0 (1/3)) :
    Realizes (wedgeAt p.a p.δ) p := by
  have den : p.den ∈ Ioc 0 3 := by
    simp only [Param.den]; constructor <;> est [hd.1, hd.2]
  have hc : 1 ≤ cDelta p.a p.δ / p.δ^3 := by
    rw [cDelta_eq, le_div_iff₀ (pow_pos hd.1 _), one_mul, le_div_iff₀ den.1, Param.num, Param.b]
    est [hd.1, hd.2, den.2, ha.1]
  have hm := ordered_wedge ha.1 ha.2 hc
  refine ⟨hm, (a_wedge ..).symm, (delta_iff hm.pos (a_wedge ..).symm
    ⟨hd.1, by est [hd.2]⟩).2 ?_⟩
  rw [c_wedge, div_mul_cancel₀ _ (pow_pos hd.1 3).ne', cDelta_eq,
    div_mul_cancel₀ _ den.1.ne']

/-! ## More shared algebra -/

lemma Param.yF_cube (p : Param ℝ) : p.yF^3 = p.α / p.kF := cube_cbrt _
lemma Param.yE_cube (p : Param ℝ) : p.yE^3 = 1 / p.kE := cube_cbrt _

lemma Param.Ready.uE_sq (hr : p.Ready) : p.uE^2 = p.sE := sq_root hr.1.le
lemma Param.Ready.uE_pos (hr : p.Ready) : 0 < p.uE := root_pos hr.1

lemma Param.AB_eq (p : Param ℝ) : p.AB = p.A*p.B := by rw [AB, B]; vector

lemma Param.L_eq (p : Param ℝ) (s) : p.L s = p.A + p.B*s^2 := by rw [L, B]; vector

namespace Realizes
variable (hp : Realizes m p)
include hp

lemma AB_pos : 0 < p.AB := p.AB_eq.symm ▸ mul_pos hp.A_pos hp.B_pos
lemma Q_pos : 0 < p.Q := root_pos hp.AB_pos
lemma Q_sq : p.Q^2 = p.AB := sq_root hp.AB_pos.le

lemma rho_pos : 0 < p.rho := by rw [Param.rho]; est [hp.σ_pos, hp.δ_pos, hp.δ_lt]
lemma α_pos : 0 < p.α := mul_pos hp.δ_pos hp.rho_pos

lemma s0_eq : p.s0 = (1-p.δ)/(1+p.σ*p.δ) := by
  rw [Param.s0, Param.α, Param.rho]
  vector [add_pos one_pos (mul_pos hp.σ_pos hp.δ_pos)]

lemma s0_pos : 0 < p.s0 := hp.s0_eq.symm ▸
  div_pos (sub_pos.mpr hp.δ_lt) (add_pos one_pos (mul_pos hp.σ_pos hp.δ_pos))

lemma s0_lt : p.s0 < 1 := sub_lt_self _ hp.α_pos
lemma α_lt : p.α < 1 := sub_pos.mp hp.s0_pos

lemma g_pos : 0 < p.g := by rw [Param.g, Param.B]; est [hp.A_pos, hp.α_pos, hp.α_lt]
lemma β_pos : 0 < p.β := div_pos (mul_pos hp.Q_pos hp.α_pos) hp.g_pos

lemma L_pos (s) : 0 < p.L s := by rw [p.L_eq]; est [hp.A_pos, hp.B_pos]

lemma f_pos (s) : 0 < p.f s := root_pos (hp.L_pos s)
lemma f_sq (s) : p.f s^2 = p.L s := sq_root (hp.L_pos s).le
lemma f0_pos : 0 < p.f0 := hp.f_pos _

lemma H_pos : 0 < p.H :=
  mul_pos (div_pos hp.D_pos hp.rho_pos)
    (pow_pos (add_pos one_pos (mul_pos hp.σ_pos hp.δ_pos)) _)
lemma C_pos : 0 < p.C :=
  div_pos (div_pos hp.D_pos (pow_pos hp.rho_pos _)) hp.B_pos
lemma pressure0_pos : 0 < p.pressure0 :=
  add_pos (mul_pos hp.H_pos one_pos)
    (div_pos
      (mul_pos (mul_pos hp.α_pos hp.C_pos)
        (add_pos (add_pos one_pos hp.σ_pos) (mul_pos hp.b_pos (sub_pos.mpr hp.s0_lt))))
      (add_pos one_pos (mul_pos hp.σ_pos hp.s0_pos)))

lemma gTerm_pos : 0 < p.gTerm :=
  add_pos
    (add_pos (div_pos one_pos hp.s0_pos)
      (div_pos (add_pos one_pos (div_pos (mul_pos hp.B_pos hp.α_pos) hp.s0_pos))
        (add_pos hp.g_pos hp.f0_pos)))
    (mul_pos hp.f0_pos hp.pressure0_pos)

private lemma γArg_pos : 0 < 1 + p.AB * p.α^2 * p.gTerm :=
  add_pos one_pos (mul_pos (mul_pos hp.AB_pos (pow_pos hp.α_pos _)) hp.gTerm_pos)

lemma γ_pos : 0 < p.γ := root_pos hp.γArg_pos
lemma γ_sq : p.γ^2 = 1 + p.AB * p.α^2 * p.gTerm := sq_root hp.γArg_pos.le

private lemma lamArg_pos : 0 < 1 - p.a * p.ci / (1+p.ci) := by est [hp.a_lt, hp.ci_pos]
lemma lambda_pos : 0 < p.lambda := root_pos hp.lamArg_pos

lemma lambda_sq : p.lambda^2 = 1 - p.a * p.ci / (1+p.ci) := sq_root hp.lamArg_pos.le

lemma vDen_pos : 0 < p.vDen := mul_pos hp.γ_pos (root_pos hp.f0_pos)

/-! ## The far coordinate range -/

lemma uF_sq : p.uF^2 = p.s0 := by rw [Param.uF, neg_sq]; exact sq_root hp.s0_pos.le
lemma uF_neg : p.uF < 0 := neg_neg_of_pos (root_pos hp.s0_pos)
lemma uF_gt : -1 < p.uF := by est [hp.uF_sq, hp.s0_lt]
lemma kF_pos : 0 < p.kF := by rw [Param.kF]; est [hp.s0_pos, hp.uF_neg]
lemma yF_pos : 0 < p.yF := cbrt_pos (div_pos hp.α_pos hp.kF_pos)

lemma tE_gt : 1 < p.tE := by
  have e : p.g = p.A + p.B * p.s0 := by rw [Param.g, Param.s0, Param.B]; vector
  have h := mul_pos hp.B_pos hp.s0_pos
  have l : p.B*p.s0*p.α/p.g < 1 := (div_lt_one hp.g_pos).2
    ((mul_lt_of_lt_one_right h hp.α_lt).trans (by est [hp.A_pos, e]))
  rw [Param.tE]
  apply (lt_div_iff₀ (add_pos one_pos
    (mul_pos (div_pos (mul_pos h hp.α_pos) hp.g_pos) (by norm_num)))).2
  est [l]

lemma tE_pos : 0 < p.tE := one_pos.trans hp.tE_gt

lemma sE_lt_s0 : p.sE < p.s0 :=
  sub_lt_sub_left (lt_mul_of_one_lt_right hp.α_pos hp.tE_gt) _

lemma eE_pos : 0 < p.eE := div_pos hp.tE_pos (add_pos_of_pos_of_nonneg one_pos (root_nonneg _))
lemma kE_pos : 0 < p.kE :=
  add_pos_of_pos_of_nonneg hp.eE_pos (mul_nonneg (root_nonneg _) hp.tE_pos.le)
lemma yE_pos : 0 < p.yE := cbrt_pos (one_div_pos.mpr hp.kE_pos)

lemma alpha_yF : p.α / p.yF^3 = 1 - p.uF^3 := by
  rw [p.yF_cube, Param.kF]; vector [hp.uF_sq, hp.α_pos]

variable (hr : p.Ready)
include hr

lemma uE_lt : p.uE < 1 := by est [hr.uE_sq, hp.sE_lt_s0, hp.s0_lt]

omit hp in
lemma alpha_yE : p.α / p.yE^3 = 1 - p.uE^3 := by
  have e : p.uE^2 = 1 - p.α*p.tE := hr.uE_sq
  rw [p.yE_cube, Param.kE, Param.eE]
  vector [e, add_pos one_pos hr.uE_pos]

omit hr in
private lemma kAnti : StrictAntiOn (fun y => p.α / y^3) (Ioi (0 : ℝ)) :=
  fun _ ha _ _ l => div_lt_div_of_pos_left hp.α_pos (pow_pos ha _) (cube_strictMono l)

variable {y : ℝ}

lemma u_eq (hy : y ∈ Icc p.yF p.yE) : p.u y = cbrt (1 - p.α/y^3) := by
  have ypos := hp.yF_pos.trans_le hy.1
  have h₁ : p.α/y^3 ≤ 1 - p.uF^3 := by
    rw [← hp.alpha_yF]
    exact hp.kAnti.antitoneOn hp.yF_pos ypos hy.1
  have h₂ : 1 - p.uE^3 ≤ p.α/y^3 := by
    rw [← alpha_yE hr]
    exact hp.kAnti.antitoneOn ypos hp.yE_pos hy.2
  have h : p.α/y^3 ∈ Icc 0 2 := ⟨(div_pos hp.α_pos (pow_pos ypos _)).le,
    h₁.trans (by est [cube_strictMono hp.uF_gt])⟩
  rw [Param.u, clipDiv_of_mem h,
    max_eq_right (cube_strictMono.le_iff_le.mp (by rw [cube_cbrt]; est [h₁]))]
  exact min_eq_right (cube_strictMono.le_iff_le.mp (by rw [cube_cbrt]; est [h₂]))

lemma u_cube (hy : y ∈ Icc p.yF p.yE) : p.u y^3 = 1 - p.α/y^3 := by
  rw [hp.u_eq hr hy, cube_cbrt]

lemma strictMono_u : StrictMonoOn p.u (Icc p.yF p.yE) := by
  intro a ha b hb h
  rw [hp.u_eq hr ha, hp.u_eq hr hb]
  exact cbrt_strictMono (sub_lt_sub_left (hp.kAnti
    (hp.yF_pos.trans_le ha.1) (hp.yF_pos.trans_le hb.1) h) _)

lemma continuous_u : ContinuousOn p.u (Icc p.yF p.yE) :=
  (continuous_cbrt.comp_continuousOn (continuousOn_const.sub
    (continuousOn_const.div (continuousOn_id.pow 3)
      (fun _ h => (pow_pos (hp.yF_pos.trans_le h.1) _).ne')))).congr
    (fun _ h => hp.u_eq hr h)

lemma u_yF : p.u p.yF = p.uF := by
  rw [hp.u_eq hr ⟨le_rfl, hr.2.le⟩, hp.alpha_yF, sub_sub_cancel, cbrt_cube]
lemma u_yE : p.u p.yE = p.uE := by
  rw [hp.u_eq hr ⟨hr.2.le, le_rfl⟩, alpha_yE hr, sub_sub_cancel, cbrt_cube]

lemma u_mem (hy : y ∈ Icc p.yF p.yE) : p.u y ∈ Icc p.uF p.uE := by
  rw [← hp.u_yF hr, ← hp.u_yE hr]
  have h := (hp.strictMono_u hr).monotoneOn
  exact ⟨h ⟨le_rfl, hr.2.le⟩ hy hy.1, h hy ⟨hr.2.le, le_rfl⟩ hy.2⟩

lemma u_sq_le (hy : y ∈ Icc p.yF p.yE) : p.u y^2 ≤ p.s0 := by
  obtain ⟨h₁, h₂⟩ := hp.u_mem hr hy
  rcases le_total (p.u y) 0 with h|h
  · est [h₁, h, hp.uF_sq]
  · exact le_trans (b := p.uE^2) (pow_le_pow_left₀ h h₂ _) (hr.uE_sq.symm ▸ hp.sE_lt_s0.le)

lemma ratio_eq (hy : y ∈ Icc p.yF p.yE) : p.ratio y = p.α/(1-p.u y^2) := by
  have h := hp.u_sq_le hr hy
  have s := sub_pos.mpr (h.trans_lt hp.s0_lt)
  have e : y^3 * p.kk y / (1 + p.u y) = p.α/(1-p.u y^2) := by
    rw [Param.kk]; vector [s, hp.yF_pos.trans_le hy.1, hp.u_cube hr hy]
  have l : p.α/(1-p.u y^2) ≤ 1 :=
    (div_le_one s).2 (by rw [Param.s0] at h; est [h])
  rw [Param.ratio, clipDiv_eq, e, max_eq_right (div_pos hp.α_pos s).le, min_eq_right l]

end Realizes
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay

/-!
## Interface to chart transformations of V.2–3
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay

variable {p : Param ℝ}

/-- Endpoint velocities decoded correctly. -/
structure Tour.Tracks (t : Tour p) (m : Wedge) : Prop where
  vA : t.vA = m.first .A
  vB : t.vB = m.first .B
  vAB : t.vAB = m.second .A
  vBA : t.vBA = m.second .B

structure ChartSpec : Prop where
  angles {m : Wedge} {p : Param ℝ} (hp : Realizes m p) :
    p.tanA = Real.tan (m.theta .A) ∧ p.β = Real.tan (m.theta .B)
  scale_eq {m : Wedge} {p : Param ℝ} (hp : Realizes m p) :
    m.bStar = scale m * p.lambda * p.γ
  transform {m : Wedge} {p : Param ℝ} (hp : Realizes m p) (hr : p.Ready)
      {d : Wall → ℝ} {f : Wall → ℝ → Plane} (hf : ∀ D, IsArc m D (d D) (f D)) :
    ∃ t : Tour p, t.Valid ∧ t.Tracks m ∧
      p.β * t.YAB + t.vAB = (3/2) * m.bStar * d .A ∧
      p.β * t.YBA + t.vBA = (3/2) * m.bStar * d .B

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay

/-!
## Extra results for asymptotic analysis in V.5
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay
open Set

structure SmallSpec : Prop where
  speed {m : Wedge} {p : Param ℝ} (hp : Realizes m p) :
    speedUnit m = p.lambda * p.γ
  tour {m : Wedge} {p : Param ℝ} (hp : Realizes m p) (ha : 63/128 ≤ p.a)
      (hd : p.δ ≤ 1 / 2^40) :
    p.Ready ∧ ∃ t : Tour p, t.Valid ∧ t.Bounds ∧ t.Tracks m ∧ t.coeff = coeff m

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay
