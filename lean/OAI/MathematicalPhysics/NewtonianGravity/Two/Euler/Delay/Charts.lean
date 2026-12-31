module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.ChartSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Charts.Local
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Minimum
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Charts
open Set Filter Topology Real Arc

def ℓ (m : Wedge) (p : Param ℝ) (y) :=
  m.alpha - signed (fun u => angle p (u^2)) (p.u y)

/-- The y-dependent square root of f. -/
def R (p : Param ℝ) (y) := root (p.f (p.u y ^ 2))

def far (m : Wedge) (p : Param ℝ) (g : ℝ → Plane) (y : ℝ) :=
  let u := p.u y
  let e := g (ℓ m p y)
  (y * (p.γ * R p y * e.1 + p.m u) / (p.AB*p.α^2),
   y^3 * (R p y ^ 3 * e.2 / p.γ + p.m (u^3)) / (p.AB*p.α^2))

variable {m : Wedge} {p : Param ℝ} (hp : Realizes m p) (hr : p.Ready)
variable {D : Wall} {delay : ℝ} {g : ℝ → Plane} (hg : IsArc m D delay g)

lemma m_eq (p : Param ℝ) (u) : p.m u = p.A + p.B*u := by rw [Param.m]; vector [A_B p]

include hp hr

lemma ℓ_E (D) : ℓ m p p.yE = E m p D (xe D) := by
  rw [E_xe hp hr, ℓ, hp.u_yE hr, signed, ite_eq_left hr.uE_pos.le, hr.uE_sq]

lemma ℓ_F : ℓ m p p.yF = mid m .A := by
  rw [ℓ, hp.u_yF hr, signed, ite_eq_right hp.uF_neg.not_ge, hp.uF_sq, angle_euler hp, mid]
  vector [show m.theta .B = m.alpha - m.theta .A from rfl]

omit hp hr in
lemma finish_B (m : Wedge) : finish m .B = mid m .A := by
  rw [finish, start, Wall.sgn_B, mid]
  vector

private lemma anti : StrictAntiOn (ℓ m p) (Icc p.yF p.yE) := by
  have h : StrictMono (signed (fun u => angle p (u^2))) :=
    signed_mono (by rw [zero_pow two_ne_zero, angle_zero]) (fun _ _ h => angle_mono hp h)
  exact fun _ h₁ _ h₂ h₃ => sub_lt_sub_left (h (hp.strictMono_u hr h₁ h₂ h₃)) _

private lemma ℓ_first (D) : start m D < ℓ m p p.yE := by
  rw [ℓ_E hp hr D]
  exact (E_in hp hr ⟨xe_pos D, le_rfl⟩).1

private lemma ℓ_end (D) : ℓ m p p.yF ≤ finish m D := by
  rw [ℓ_F hp hr]
  cases D
  · rw [mid, finish, start, Wall.sgn_A]
    est [hp.pos.theta_pos .B]
  · exact (finish_B m).ge

private lemma ℓ_cont : ContinuousOn (ℓ m p) (Icc p.yF p.yE) := by
  have h : Continuous (angle p) := continuous_iff_continuousAt.mpr
    (fun s => (angle_deriv hp s).continuousAt)
  have hs := signed_cont (f := fun u => angle p (u^2)) (h.comp (continuous_id.pow 2))
    (by rw [zero_pow two_ne_zero, angle_zero])
  exact continuousOn_const.sub (hs.comp_continuousOn (hp.continuous_u hr))

omit hp hr in
private lemma L_cont (p : Param ℝ) : Continuous p.L :=
  continuous_const.sub (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)))

omit hp hr in
private lemma m_cont (p : Param ℝ) : Continuous p.m :=
  continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))

include hg in
lemma far_cont : ContinuousOn (far m p g) (Icc p.yF p.yE) := by
  have he := hg.continuous.comp (ℓ_cont hp hr) (fun _ hy => by
    have h := (anti hp hr).antitoneOn
    exact ⟨(ℓ_first hp hr D).le.trans (h hy ⟨hr.2.le, le_rfl⟩ hy.2),
      (h ⟨le_rfl, hr.2.le⟩ hy hy.1).trans (ℓ_end hp hr D)⟩)
  have hu := hp.continuous_u hr
  have hR : ContinuousOn (R p) (Icc p.yF p.yE) :=
    (continuous_root.comp (continuous_root.comp (L_cont p))).comp_continuousOn (hu.pow 2)
  exact
    ((continuousOn_id.mul (((continuousOn_const.mul hR).mul he.fst).add
      ((m_cont p).comp_continuousOn hu))).div_const _).prodMk
    (((continuousOn_id.pow 3).mul ((((hR.pow 3).mul he.snd).div_const _).add
      ((m_cont p).comp_continuousOn (hu.pow 3)))).div_const _)

/-! ## Calculus off the wall -/

omit hp hr in
private lemma cbrt_deriv {x : ℝ} (h : cbrt x ≠ 0) :
    HasDerivAt cbrt (3 * cbrt x ^ 2)⁻¹ x := by
  have hd : HasDerivAt (fun x : ℝ => x^(3:ℕ)) (3*cbrt x^(2:ℕ)) (cbrt x) :=
    (hasDerivAt_pow 3 (cbrt x)).congr_deriv (by vector)
  exact hd.of_local_left_inverse continuous_cbrt.continuousAt
    (by est [h]) (Eventually.of_forall cube_cbrt)

private def gap (p : Param ℝ) y := p.α / y^3

omit hr in
lemma R_sq (y) : R p y ^ 2 = p.f (p.u y ^ 2) := sq_root (hp.f_pos _).le

omit hp hr in
private lemma n_eq (p : Param ℝ) (t) : p.n t = p.A*t + p.B := by rw [Param.n]; vector [A_B p]

omit hp hr in
private lemma sq_rel (p : Param ℝ) (u) :
    p.L (u^2) * p.n (u^2) - u^2 * p.m u ^ 2 = p.AB * (1-u^3)^2 := by
  rw [p.L_eq, n_eq, m_eq, p.AB_eq]
  vector

omit hp hr in
lemma cross_rel (p : Param ℝ) (u) :
    p.L (u^2) - p.m u * p.m (u^3) = p.AB * (1-u)*(1-u^3) := by
  rw [p.L_eq, m_eq, m_eq, p.AB_eq]
  vector [A_B p]

section
variable {y : ℝ} (hy : y ∈ Ioo p.yF p.yE) (hu : p.u y ≠ 0)
local notation "u" => p.u y
local notation "s" => u^(2:ℕ)
local notation "k" => gap p y
local notation "F" => p.f s
local notation "r" => R p y

include hy

omit hr in
private lemma y_pos : 0 < y := hp.yF_pos.trans hy.1

private lemma k_eq : k = 1-u^3 := by
  rw [gap, hp.u_cube hr (Ioo_subset_Icc_self hy), sub_sub_cancel]

omit hr in
private lemma k_pos : 0 < k := div_pos hp.α_pos (pow_pos (y_pos hp hy) _)

include hu

private lemma u_deriv : HasDerivAt p.u (k / (s*y)) y := by
  have h := hp.u_eq hr (Ioo_subset_Icc_self hy)
  have hk : HasDerivAt (gap p) (-3*k/y) y := by
    refine ((hasDerivAt_const y p.α).div (hasDerivAt_pow 3 y)
      (pow_pos (y_pos hp hy) 3).ne').congr_deriv ?_
    rw [gap]
    vector [y_pos hp hy]
  have hd := (cbrt_deriv (x := 1-k) (h ▸ hu)).comp y (hk.const_sub 1)
  rw [← show u = cbrt (1-gap p y) from h] at hd
  exact (hd.congr_deriv (by vector)).congr_of_eventuallyEq
    ((show ∀ᶠ z in 𝓝 y, z ∈ Icc p.yF p.yE from Icc_mem_nhds hy.1 hy.2).mono (fun _ => hp.u_eq hr))

private lemma R_deriv : HasDerivAt (R p) ((r/y) * p.B*u^3*k / (s * p.L s)) y := by
  have hs := (u_deriv hp hr hy hu).pow 2
  have hd := ((hs.pow 2).const_sub 1).const_mul p.B
  have hL : HasDerivAt (fun z => p.L (p.u z ^ 2)) (4*p.B*u^3*k / (s*y)) y := by
    refine (hd.const_sub 1).congr_deriv ?_
    simp only [Pi.pow_apply]
    vector
  have hf : HasDerivAt (fun z => p.f (p.u z ^ 2)) (4*p.B*u^3*k / (s*y) / (2*F)) y :=
    hL.sqrt (hp.L_pos s).ne'
  refine (hf.sqrt (hp.f_pos s).ne').congr_deriv ?_
  change _ / (2*r) = _
  vector [R_sq hp y, hp.f_sq s]

private lemma ℓ_deriv : HasDerivAt (ℓ m p) (-(2*|u| * p.Q * k/(s * p.L s * y))) y := by
  have hd : HasDerivAt (fun t => angle p (t^(2:ℕ))) (u * (2*p.Q / p.L s)) u :=
    ((angle_deriv hp s).comp (h := fun t : ℝ => t^(2:ℕ)) (h₂ := angle p) u
      (hasDerivAt_pow 2 u)).congr_deriv (by vector)
  exact (((signed_deriv hu hd).comp y (u_deriv hp hr hy hu)).const_sub _).congr_deriv (by vector)

private def speed (m : Wedge) (p : Param ℝ) (g : ℝ → Plane) (z : ℝ) :=
  p.γ * R p z * (g (ℓ m p z)).1

private def clock (m : Wedge) (p : Param ℝ) (g : ℝ → Plane) (z : ℝ) :=
  R p z ^ 3 * (g (ℓ m p z)).2 / p.γ

local notation "P" => speed m p g y
local notation "J" => clock m p g y
local notation "L₀" => p.L s
local notation "T" => p.AB
local notation "press" => p.pressure s (p.ratio y)

include hg in
/-- Directly from the velocity and clock equations. D (here X) and
its clock counterpart Y have useful product identities; the derivatives
they contain are in the direction of increasing y. -/
private lemma physical :
    ∃ P' J' X Y,
      HasDerivAt (speed m p g) P' y ∧ HasDerivAt (clock m p g) J' y ∧
      X = -(s*L₀/k)*(y*P') + p.B*u^3*P ∧
      Y = -(s*L₀/k)*(y*J'/3) + p.B*u^3*J ∧
      0 < X ∧
      X^2 = T * (L₀ * (p.n s + s*T*p.α^2*press) - s*P^2) ∧
      X*Y = T * s * (L₀ - P*J) := by
  have hy' := Ioo_subset_Icc_self hy
  have has : angle p s ∈ Ioo 0 m.alpha :=
    angle_mem hp ⟨sq_pos_of_ne_zero hu, (hp.u_sq_le hr hy').trans_lt hp.s0_lt⟩
  have hproj : Projects m (ℓ m p y) (angle p s) := by
    rw [Projects, ℓ, signed]
    split
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl (by vector)))
  have hℓ := anti hp hr
  have hi : ℓ m p y ∈ Ioo (start m D) (finish m D) :=
    ⟨(ℓ_first hp hr D).trans (hℓ hy' ⟨hr.2.le, le_rfl⟩ hy.2),
     (hℓ ⟨le_rfl, hr.2.le⟩ hy' hy.1).trans_le (ℓ_end hp hr D)⟩
  obtain ⟨w, hw, he, hv, ht⟩ := hg.field hi hproj has
  have hd := R_deriv hp hr hy hu
  have hℓ := ℓ_deriv hp hr hy hu
  have hs := sq_pos_of_ne_zero hu
  refine ⟨_, _, p.γ*r*|u| * p.Q*w,
    r^3/p.γ*|u| * p.Q*(1-(g (ℓ m p y)).1*(g (ℓ m p y)).2)/w,
    (hd.const_mul p.γ).mul (hv.comp y hℓ),
    ((hd.pow 3).mul (ht.comp y hℓ)).div_const _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [speed]
    vector [y_pos hp hy, hu, hp.L_pos s, k_pos hp hy]
  · simp only [clock, Function.comp_apply, Pi.pow_apply]
    vector [y_pos hp hy, hu, hp.L_pos s, k_pos hp hy]
  · est [hp.γ_pos, hu, hp.Q_pos, hw, show 0 < r from root_pos (hp.f_pos _)]
  · rw [potential hp hs.le, star hp, mul_assoc, mul_div_mul_left _ _ (unit_pos hp).ne',
      ← hp.ratio_eq hr hy'] at he
    have he' := (eq_div_iff (pow_ne_zero _ hp.γ_pos.ne')).mp he
    rw [speed, n_eq]
    vector [he', R_sq hp y, hp.f_sq s, hu, sq_abs u, hp.Q_sq]
  · rw [speed, clock]
    vector [hw, R_sq hp y, hp.f_sq s, hp.γ_pos, sq_abs u, hp.Q_sq]

local notation "M" => p.m u
local notation "N" => p.m (u^(3:ℕ))
local notation "ξ" => Prod.fst (far m p g y)
local notation "η" => Prod.snd (far m p g y)

omit hr hu in
private lemma gauge :
    P = -M + T*k^2*(y^5*ξ) ∧ J = -N + T*k^2*(y^3*η) := by
  change P = -M + _ * (y^5 * (y * (P+M) / (T*p.α^2))) ∧
    J = -N + _ * (y^3 * (y^3 * (J+N) / (T*p.α^2)))
  rw [gap]
  constructor <;> vector [hp.AB_pos, hp.α_pos, y_pos hp hy]

omit hp hr hy hu in
private lemma m_deriv {h : ℝ → ℝ} {v} (hd : HasDerivAt h v y) :
    HasDerivAt (fun z => p.m (h z)) (p.B*v) y :=
  (((hd.const_sub 1).const_mul _).const_sub _).congr_deriv (by vector)

private lemma gauge_deriv {P' J'} (hp' : HasDerivAt (speed m p g) P' y)
    (hj' : HasDerivAt (clock m p g) J' y) :
    ∃ ξ' η', HasDerivAt (far m p g) (ξ', η') y ∧
      y*P' = -p.B*k/s - (P+M) + T*k^2*(y^6 * ξ') ∧
      y*J'/3 = -p.B*k - (J+N) + T*k^2*(y^4 * η'/3) := by
  have du := u_deriv hp hr hy hu
  refine ⟨_, _, (((hasDerivAt_id' y).mul (hp'.add (m_deriv du))).div_const _).prodMk
    (((hasDerivAt_pow 3 y).mul (hj'.add (m_deriv (du.pow 3)))).div_const _), ?_, ?_⟩
  · simp only [Pi.add_apply, gap]
    vector [hp.AB_pos, hp.α_pos, y_pos hp hy]
  · simp only [Pi.add_apply, Pi.pow_apply, gap]
    vector [hp.AB_pos, hp.α_pos, y_pos hp hy, hu]


/-! ## Algebra of the gauges -/


include hg

/-- Product balances in residual units. Here R₀, S₀ are the corrections
to P,J over Tk²; a,b abbreviate their derivative terms coming from
ξ',η'. d,e are X,Y over Tk. -/
private lemma balance :
    ∃ ξ' η' d e : ℝ, HasDerivAt (far m p g) (ξ', η') y ∧ 0 < d ∧
      let R₀ := y^5*ξ
      let S₀ := y^3*η
      let a := -(y^6*ξ')
      let b := -(y^4*η'/3)
      let d₀ := 1 + s*M*R₀
      let e₀ := s*(1-u)/k + s*M*S₀
      d = d₀ + s*L₀*a ∧
      e = e₀ + s*L₀*b ∧
      d^2 - d₀^2 = s*L₀ * (y^6*press - p.n s * R₀^2) ∧
      d*e - d₀*e₀ = s*L₀ * ((1-s)/k * R₀ - p.n s * R₀*S₀) := by
  obtain ⟨_, _, X, Y, hp', hj', hX, hY, hXpos, hsq, hcross⟩ := physical hp hr hg hy hu
  obtain ⟨ξ', η', hd, hdv, hdt⟩ := gauge_deriv hp hr hy hu hp' hj'
  have hk := k_pos hp hy
  have ht := mul_pos hp.AB_pos hk
  let d := X / (T*k)
  let e := Y / (T*k)
  refine ⟨ξ', η', d, e, hd, div_pos hXpos ht, ?_⟩
  intro R₀ S₀ a b d₀ e₀
  obtain ⟨hP, hJ⟩ : P = -M + T*k^2*R₀ ∧ J = -N + T*k^2*S₀ := gauge hp hy
  have hx : X = T*k*d := (mul_div_cancel₀ X ht.ne').symm
  have hz : Y = T*k*e := (mul_div_cancel₀ Y ht.ne').symm
  rw [hx, hdv, hP, show y^6*ξ' = -a from (neg_neg _).symm] at hX
  rw [hz, hdt, hJ, show y^4*η'/3 = -b from (neg_neg _).symm] at hY
  rw [hx, hP] at hsq
  rw [hx, hz, hP, hJ] at hcross
  dsimp only [d₀, e₀]
  have hk' := k_eq hp hr hy
  have hlin : s*L₀ + p.B*u^3*k = s*M := by
    rw [p.L_eq, m_eq, hk']
    vector
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : L₀*p.B - p.B*u^3*M = T*k := by
      rw [p.L_eq, m_eq, hk', p.AB_eq]
      vector
    vector [hX, ht, hu, hlin, he]
  · have he : s*L₀*p.B - p.B*u^3*N = T*s*(1-u) := by
      rw [p.L_eq, m_eq, p.AB_eq]
      vector
    vector [hY, ht, hlin, he]
  · have he : p.α^2 = k^2 * y^6 := by rw [gap]; vector [y_pos hp hy]
    have hrel := sq_rel p u
    rw [← hk'] at hrel
    vector [hsq, he, hrel, ht]
  · have hrel := sq_rel p u
    have hcrossrel := cross_rel p u
    rw [← hk'] at hrel hcrossrel
    have he : k*N - s*(1-u)*M = L₀*(1-s) := by
      rw [m_eq, m_eq, hk', p.L_eq]
      vector
    apply mul_left_cancel₀ (pow_ne_zero (n := 2) ht.ne')
    linear_combination (norm := vector [hk]) hcross +
      T*s * (hcrossrel + T*k*R₀ * he + T*k^2*R₀*S₀ * hrel)

/-- Off the wall, solve for the derivatives. -/
private lemma off (hsafe : 0 < p.denom y ξ) :
    HasDerivAt (far m p g) (-p.farField y (far m p g y)) y := by
  obtain ⟨ξ', η', d, e, hd, hpos, hd₁, he₁, hd₂, hde⟩ := balance hp hr hg hy hu
  have hL := hp.L_pos s
  have hy0 := y_pos hp hy
  have hd₀ : 1+s*M*(y^5*ξ) = p.d0 y ξ := by unfold Param.d0; vector
  rw [hd₀] at hd₁ hd₂ hde
  have hsq : d^2 = p.d0 y ξ ^ 2 + s*L₀*(y^3)^2*p.F y ξ := by
    unfold Param.F
    vector [hd₂]
  have heq : p.d y ξ = d := by
    rw [Param.d]
    rw [← hsq, root_eq, sqrt_sq hpos.le]
  have hv : -ξ' = p.G y ξ := by
    rw [Param.G, eq_div_iff hsafe.ne', Param.denom, heq]
    vector [hsq, hd₁, hu, hL, hy0]
  have hrhs :
      d * (-(y^4*η'/3)) + (-(y^6*ξ')) * (s*(1-u)/k + s*M*(y^3*η)) =
        (1-s)/k * (y^5*ξ) - p.n s * (y^5*ξ) * (y^3*η) := by
    rw [he₁] at hde
    vector [hde, hd₁, hu, hL]
  have hk : p.kk y * (1-u) = k := by rw [Param.kk, k_eq hp hr hy]; vector
  refine hd.congr_deriv ?_
  simp only [Param.farField, heq, ← hv]
  vector [hrhs, hk, hy0, k_pos hp hy, hpos]

end

/-! ## Across the wall -/

omit hp hr in
private lemma wall_cont (p : Param ℝ) {f : ℝ → Plane} {y}
    (h : ContinuousAt f y) (hu : ContinuousAt p.u y) (hz : p.u y = 0)
    (hsafe : 0 < p.denom y (f y).1) :
    ContinuousAt (fun x => p.denom x (f x).1) y ∧
    ContinuousAt (fun x => -p.farField x (f x)) y := by
  have i : ContinuousAt (fun x => x) y := continuousAt_id
  have i3 := i.pow 3
  have s := hu.pow 2
  have n : ContinuousAt (fun x => p.n (p.u x ^ 2)) y :=
    continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.sub s))
  have m := (m_cont p).continuousAt.comp hu
  have j := (i.pow 2).mul h.fst
  have k : ContinuousAt p.kk y :=
    continuousAt_const.add ((hu.add continuousAt_const).pow 2)
  have kpos : p.kk y ≠ 0 := by rw [Param.kk]; est
  have hratio : ContinuousAt p.ratio y :=
    continuousAt_const.min (continuousAt_const.max
      ((i3.mul k).div (continuousAt_const.add hu) (by dsimp; rw [hz, add_zero]; exact one_ne_zero)))
  have hpress : ContinuousAt (fun x => p.pressure (p.u x ^ 2) (p.ratio x)) y :=
    (continuousAt_const.mul hratio).add
      ((continuousAt_const.mul (continuousAt_const.add
        (continuousAt_const.mul (continuousAt_const.sub s)))).div
        (continuousAt_const.add (continuousAt_const.mul s)) (by simp [hz]))
  have F : ContinuousAt (fun x => p.F x (f x).1) y := hpress.sub (n.mul (j.pow 2))
  have d0 : ContinuousAt (fun x => p.d0 x (f x).1) y :=
    continuousAt_const.add (((i3.mul m).mul s).mul j)
  have d : ContinuousAt (fun x => p.d x (f x).1) y :=
    continuous_root.continuousAt.comp ((d0.pow 2).add
      (((s.mul ((L_cont p).continuousAt.comp s)).mul (i3.pow 2)).mul F))
  have dpos : p.d y (f y).1 ≠ 0 := by simp [Param.d, Param.d0, hz, root_eq]
  have hd : ContinuousAt (fun x => p.denom x (f x).1) y := d0.add d
  have G : ContinuousAt (fun x => p.G x (f x).1) y := F.div hd hsafe.ne'
  exact ⟨hd, (G.prodMk (((continuousAt_const.mul i).mul
    (((((continuousAt_const.add hu).mul h.fst).sub ((s.mul i).mul G)).div k kpos).sub
      ((i3.mul ((n.mul h.fst).add (((s.mul m).mul i).mul G))).mul h.snd))).div d dpos)).neg⟩

include hg in
lemma far_deriv {y} (hy : y ∈ Ioo p.yF p.yE) (hsafe : 0 < p.denom y (far m p g y).1) :
    HasDerivAt (far m p g) (-p.farField y (far m p g y)) y := by
  by_cases hz : p.u y = 0
  · have hn := Icc_mem_nhds hy.1 hy.2
    have hc := (far_cont hp hr hg).continuousAt hn
    obtain ⟨hd, he⟩ := wall_cont p hc ((hp.continuous_u hr).continuousAt hn) hz hsafe
    refine fill hc he ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hd.eventually (lt_mem_nhds hsafe)),
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hy), self_mem_nhdsWithin]
      with z hsafe' hmem hne
    have hu : p.u z ≠ 0 := fun h => hne ((hp.strictMono_u hr).injOn
      (Ioo_subset_Icc_self hmem) (Ioo_subset_Icc_self hy) (h.trans hz.symm))
    exact off hp hr hg hmem hu hsafe'
  · exact off hp hr hg hy hz hsafe

/-! ## Junctions -/

private lemma entry_differences :
    p.AB*p.α^2*p.Zv = root p.fE - p.m p.uE ∧
    p.AB*p.α^2*p.Zt = p.m (p.uE^3) - p.fE * root p.fE := by
  have hf : 0 < p.fE := hp.f_pos _
  have hr2 := sq_root hf.le
  have hrp := root_pos hf
  have hs : 1 - p.sE = p.α*p.tE := sub_sub_cancel ..
  have he : 1-p.uE = p.α*p.eE := by
    rw [Param.eE]
    vector [hs, hr.uE_sq, add_pos one_pos hr.uE_pos]
  have hk : 1-p.uE^3 = p.α*p.kE := by
    rw [Param.kE]
    vector [hs, he, hr.uE_sq]
  have hf2 : p.fE^2 = p.L p.sE := hp.f_sq _
  have hm (x) (hx : 0 < x) : 0 < p.m x :=
    (m_eq p x).symm ▸ add_pos hp.A_pos (mul_pos hp.B_pos hx)
  have hv : p.AB*p.α^2*p.Zv = root p.fE - p.m p.uE := by
    have h₁ : p.fE - p.m p.sE = p.AB*p.α^2*(p.tE^2/(p.fE + p.m p.sE)) := by
      have h := L_sub p p.sE
      rw [← hf2, hs, ← m_eq] at h
      vector [h, add_pos hf (hm _ hr.1)]
    have h₂ : p.m p.sE - p.m p.uE^2 = p.AB*p.α^2*p.eE^2 := by
      rw [m_eq, m_eq, p.AB_eq]
      vector [hr.uE_sq, he, A_B p]
    rw [Param.Zv]
    vector [h₁, h₂, hr2, add_pos (hm _ hr.uE_pos) hrp]
  refine ⟨hv, ?_⟩
  have h := cross_rel p p.uE
  rw [hr.uE_sq, ← hf2, he, hk] at h
  have hn : 1 - p.B*(p.α*p.kE) = p.m (p.uE^3) := by rw [Param.m, hk]
  rw [Param.Zt, hn]
  vector [h, hv, hr2, hrp]

omit hr in
private lemma β_sq :
    p.β^2 = p.AB*p.α^2 / p.g^2 := by
  rw [Param.β]
  vector [hp.Q_sq]

lemma far_init :
    far m p g p.yE = p.enter (xe D) (early m p D g (xe D)) := by
  obtain ⟨hv,ht⟩ := entry_differences hp hr
  have hΓ : p.AB*p.α^2*p.Γ = p.γ-1 := by
    rw [Param.Γ]
    vector [hp.γ_sq, add_pos one_pos hp.γ_pos]
  have hR : R p p.yE = root p.fE := by rw [R, hp.u_yE hr, hr.uE_sq]; rfl
  have hr2 : root p.fE ^ 2 = p.fE := sq_root (hp.f_pos _).le
  have hpT : 0 < p.AB*p.α^2 := mul_pos hp.AB_pos (pow_pos hp.α_pos _)
  simp only [far, hp.u_yE hr, ℓ_E hp hr D, hR, Param.enter]
  obtain ⟨he,hz⟩ := early_pair hp g (xe_pos D) (D := D)
  rw [he, hz, mul_pow, β_sq hp]
  apply Prod.ext <;> dsimp only
  · vector [hv, hΓ, hpT]
  · rw [p.yE_cube]
    vector [ht, hΓ, hpT, hr2, hp.γ_pos]

omit hr in
private lemma return_base :
    p.β * p.tBase + p.vBase = -p.γ*p.m (p.uF^3) / (p.f0 * root p.f0) := by
  have h : p.γ^2 / p.f0 = 1 + p.α * (p.B/p.s0 + p.AB*p.α*p.pressure0) := by
    rw [gamma_eq hp]
    vector [hp.f0_pos, hp.s0_pos, A_B p, show p.s0 = 1-p.α from rfl]
  have hb : p.β * p.tBase + p.vBase =
      p.γ^2 / p.f0 * p.vBase + p.α * (p.γ*p.B*p.uF/(p.f0*root p.f0)) := by
    rw [Param.tBase, h, Param.β]
    vector [hp.g_pos, hp.Q_pos]
  rw [hb, Param.vBase, Param.vDen]
  have he : p.m (p.uF^3) = p.m p.uF - p.α*p.B*p.uF := by
    rw [m_eq, m_eq]
    vector [hp.uF_sq, show p.s0 = 1-p.α from rfl]
  vector [he]

omit hr in
private lemma return_terms :
    p.β * p.vTerm * p.yF = p.AB*p.α^2 / p.vDen ∧
    p.β * p.tTerm * p.yF^3 = p.AB*p.α^2 * p.γ / (p.f0*root p.f0) := by
  rw [Param.vTerm, Param.tTerm, Param.β]
  constructor <;> vector [hp.Q_sq, hp.g_pos, p.yF_cube, hp.kF_pos]

lemma far_return :
    p.farV (far m p g p.yF).1 = (g (mid m .A)).1 ∧
    p.β*p.farY (far m p g p.yF) + p.farV (far m p g p.yF).1 = (g (mid m .A)).2 := by
  have hR : R p p.yF = root p.f0 := by rw [R, hp.u_yF hr, hp.uF_sq]; rfl
  obtain ⟨hv,ht⟩ := return_terms hp
  have hpT : 0 < p.AB*p.α^2 := mul_pos hp.AB_pos (pow_pos hp.α_pos _)
  constructor
  · simp only [Param.farV, Param.vBase, far, hp.u_yF hr, ℓ_F hp hr, hR]
    vector [hv, hpT, hp.vDen_pos, show p.vDen = p.γ * root p.f0 from rfl]
  · have he (x : Plane) : p.β*p.farY x + p.farV x.1 =
        (p.β*p.tBase + p.vBase) + p.β*p.tTerm*x.2 := by
      rw [Param.farY, Param.farV]
      vector
    rw [he, return_base hp]
    simp only [far, hp.u_yF hr, ℓ_F hp hr, hR]
    vector [ht, hpT, hp.f0_pos, hp.γ_pos, sq_root hp.f0_pos.le]

omit hp hr

/-! ## Assembly -/

include hp hr in
lemma transform {d : Wall → ℝ} {f : Wall → ℝ → Plane} (hf : ∀ D, IsArc m D (d D) (f D)) :
    ∃ t : Tour p, t.Valid ∧ t.Tracks m ∧
      p.β * t.YAB + t.vAB = (3/2) * m.bStar * d .A ∧
      p.β * t.YBA + t.vBA = (3/2) * m.bStar * d .B := by
  let t : Tour p := ⟨fun D => early m p D (f D), fun D => far m p (f D), last m p (f .A)⟩
  obtain ⟨hA,ht⟩ := far_return hp hr (g := f .A)
  have ha : t.vA = m.first .A := hA.trans (hf _).middle
  have hl : t.last (-1) = (0, p.farY (t.far .A p.yF)) := by
    dsimp only [t, last]
    rw [L_neg, ← ht, hA, add_sub_cancel_right, mul_div_cancel_left₀ _ hp.β_pos.ne',
      (hf _).middle, sub_self, zero_div]
  have valid : t.Valid :=
    ⟨fun D => early_cont hp hr (hf D), fun D => far_cont hp hr (hf D),
      last_cont hp (hf .A), fun D => early_zero .., fun D => far_init hp hr, hl,
      fun D => early_deriv hp hr (hf D), fun D => far_deriv hp hr (hf D),
      fun h => by rw [ha]; exact last_deriv hp hr (hf .A) h⟩
  have hab : t.vAB = m.second .A := by
    rw [Tour.vAB, ha]
    exact (last_v hp (f .A) 1).trans (by rw [L_one, (hf _).final])
  have hb := far_return hp hr (g := f .B)
  rw [← finish_B, (hf _).final] at hb
  refine ⟨t, valid, ⟨ha, early_B hp (hf .B), hab, hb.1⟩, ?_, hb.2⟩
  rw [hab]
  dsimp only [Tour.YAB, t, last]
  rw [L_one, (hf _).final, mul_div_cancel₀ _ hp.β_pos.ne', sub_add_cancel]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Charts

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay

public theorem chartSpec : ChartSpec where
  angles hp := ⟨Charts.tanA hp, Charts.tanB hp⟩
  scale_eq hp := Charts.scale_eq hp
  transform hp hr := Charts.transform hp hr

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay
