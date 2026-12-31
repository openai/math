module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Barrier
public import OAI.MathematicalPhysics.NewtonianGravity.Two.MassSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Ratio
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Mass

open Euler Wall Set Real

noncomputable section

variable (m : Wedge) (W : Wall)

local notation "a" => m.mass W
local notation "b" => m 1
local notation "c" => m.mass W.other
local notation "q" => m.ratio W
local notation "θ" => m.theta W
local notation "φ" => m.theta W.other
local notation "T" => tan θ

def massR := a / b
local notation "r" => massR m W

def massS := a / c
local notation "s" => massS m W

def slopeN := T / tan φ
local notation "N" => slopeN m W

def slopeP := (N - q) / (1 + q)
local notation "P" => slopeP m W

def ratioE := q * s
local notation "e" => ratioE m W

def ratioF := r / (1 + q⁻¹)
local notation "f" => ratioF m W

def weight := (1 + e + f)⁻¹
local notation "w" => weight m W

def factor (u : ℝ) := √(1 + T ^ 2 * u ^ 2)
local notation "D" => factor m W

def fromWall (u : ℝ) := θ - arctan (T * u)
local notation "angle" => fromWall m W

/-- Parameters. Here `w` is the first binary's Euler potential
fraction; the other two fractions are `w * e` and `w * f`.
`N, P` are `p₂, p₃` of the manuscript. -/
def params (u : ℝ) : Params ℝ where
  L := (T ^ 2)⁻¹
  H := T ^ 2
  K := N⁻¹
  A := w
  B := w * (1 - f * P * (1 - P * N⁻¹) / (1 + P * u))
  C := T ^ 2 / (1 + D u)

variable {m} (hm : m.Pos)

include hm

private theorem n_pos : 0 < N :=
  div_pos (hm.tan_theta_pos _) (hm.tan_theta_pos _)

/-- Alternate formulas for tight interval evaluation. -/
theorem tight :
    let j := (q - s) / (s + r * (1 + q))
    T ^ 2 = q / (1 + r * (1 + q⁻¹)) * (1 + j * (1 - r - r * j)) ∧
    N = q * (1 + j) ∧ P = j / (1 + q⁻¹) := by
  intro j
  have ha := hm.mass_pos W
  have hb := hm 1
  have hc := hm.mass_pos W.other
  have qp := hm.ratio_pos W
  have it := inv_pos.mpr qp
  have rp : 0 < r := div_pos ha hb
  have sp : 0 < s := div_pos ha hc
  let Q := √(r + s + r * s)
  have Qp : 0 < Q := sqrt_pos.mpr (by positivity)
  have Qsq : Q ^ 2 = r + s + r * s := sq_sqrt (by positivity)
  have scale : Q ^ 2 = a * m.total / (b * c) := by
    rw [m.total_eq W, Qsq]
    unfold massR massS
    vector [hb, hc]
  have one : T * (s + r * (1 + q)) = q * Q := by
    let X := b * c / a
    have Xp : 0 < X := by unfold X; positivity
    have eq₁ : b * c * m.total / a = (X * Q) ^ 2 := by
      rw [mul_pow, scale]
      unfold X
      vector [ha, hb, hc]
    have eq₂ : X * (s + r * (1 + q)) = b + c * (1 + q) := by
      rw [mul_add, ← mul_assoc _ r]
      congr 1
      · unfold X massS; vector [ha, hc]
      · congr 1
        unfold X massR; vector [ha, hb]
    rw [hm.tan_theta W, eq₁, sqrt_sq (by positivity), ← eq₂,
      ← div_div, div_mul_cancel₀ _ (by positivity)]
    vector [Xp]
  let M := 1 + r * (1 + q⁻¹)
  let L := s + r * (1 + q)
  have Mp : 0 < M := by unfold M; positivity
  have Lp : 0 < L := by unfold L; positivity
  have other : tan φ * M = q⁻¹ * Q := by
    have eq₁ : b * a * m.total / c = (b * Q) ^ 2 := by
      rw [mul_pow, scale]
      vector [hb, hc]
    have eq₂ : b * M = b + a * (1 + q⁻¹) := by
      unfold M massR
      vector [hb]
    rw [hm.tan_theta W.other, other_other, m.ratio_other, eq₁,
      sqrt_sq (by positivity), ← eq₂, ← div_div, div_mul_cancel₀ _ Mp.ne']
    vector [hb]
  change T * L = _ at one
  have jl : j * (s + r * (1 + q)) = q - s := div_mul_cancel₀ _ Lp.ne'
  have lj : L * (1 + j) = q * M := by
    unfold L M
    vector [qp, jl]
  have n : N = q * (1 + j) := by
    apply (div_eq_iff (hm.tan_theta_pos _).ne').mpr
    apply mul_right_cancel₀ Lp.ne'
    vector [qp, lj, one, other]
  refine ⟨?_, n, ?_⟩
  · have id : Q ^ 2 = L * (1 - r * j) := by
      rw [Qsq]
      unfold L
      vector [jl]
    have key : T ^ 2 * L = q ^ 2 * (1 - r * j) := by
      apply mul_right_cancel₀ Lp.ne'
      vector [one, id]
    change _ = q / M * _
    rw [show 1 + j * (1 - r - r * j) = (1 + j) * (1 - r * j) by vector]
    apply mul_right_cancel₀ Lp.ne'
    vector [Mp, lj, key]
  · rw [slopeP, n]
    vector [qp]

/-! ## Potential fractions -/

omit hm

private theorem angle_zero : angle 0 = θ := by
  rw [fromWall, mul_zero, arctan_zero, sub_zero]

private theorem ang_zero : m.ang W (angle 0) = m.theta A := by
  rw [angle_zero, ← m.ang_theta W, m.ang_ang]

private theorem angle_deriv (u : ℝ) :
    HasDerivAt angle (-T / (1 + T ^ 2 * u ^ 2)) u :=
  (((hasDerivAt_arctan _).comp u ((hasDerivAt_id' u).const_mul T)).const_sub
    θ).congr_deriv (by rw [mul_pow]; vector)

private theorem d_zero : D 0 = 1 := by simp [factor]

local notation "S" => (b * c / m.gap W (m.theta A))

include hm

/-- Writing the three potential terms, valid as a totalized expression
(even at walls). -/
private theorem potential (u : ℝ) :
    m.V (m.ang W (angle u)) =
      S * (D u * (1 / (1 - u) + e / (1 + N * u) + f / (1 + P * u))) := by
  let X := m.gap W (m.theta A)
  let Y := m.gap W.other (m.theta A)
  have first : m.gap W (m.ang W (angle u)) = X * ((1 - u) / D u) := by
    have trig : cos θ * T = sin θ := by
      rw [tan_eq_sin_div_cos, mul_div_cancel₀ _ (hm.cos_theta_pos W).ne']
    dsimp only [X]
    rw [Wedge.gap, Wedge.gap, m.ang_ang, m.ang_theta,
      fromWall, sin_sub, cos_arctan, sin_arctan, mul_pow, ← factor]
    vector [trig]
  have other : m.gap W.other (m.ang W (angle u)) = Y * ((1 + N * u) / D u) := by
    have trig : cos φ * T = sin φ * N := by
      rw [slopeN, tan_eq_sin_div_cos φ]
      vector [hm.sin_theta_pos W.other]
    dsimp only [Y]
    rw [Wedge.gap, Wedge.gap, m.ang_other, m.ang_ang, m.ang_theta, fromWall,
      sub_sub_eq_add_sub, add_sub_right_comm, ← m.theta_other W, sin_add, cos_arctan,
      sin_arctan, mul_pow, ← factor]
    vector [trig]
  have qp := hm.ratio_pos W
  have ratio : q * Y = X := hm.ratio_gap W
  have third : m.span (m.ang W (angle u)) =
      ((1 + q) * Y) * ((1 + P * u) / D u) := by
    have p : P * (1 + q) = N - q :=
      div_mul_cancel₀ _ (add_pos zero_lt_one qp).ne'
    rw [m.span_eq W, first, other, ← ratio]
    vector [p]
  have eyr : b * a / Y = b * c / X * e := by
    rw [ratioE, massS, ← ratio]
    vector [qp, hm.mass_pos W.other]
  have far : a * c / ((1 + q) * Y) = b * c / X * f := by
    rw [ratioF, massR, ← ratio]
    have i : 1 + q⁻¹ = (1 + q) / q := by vector [qp]
    rw [i]
    vector [hm 1, qp]
  rw [m.V_eq W, first, other, third, ← div_div, ← div_div _ Y, eyr,
    ← div_div _ ((1 + q) * Y), far]
  change _ = b * c / X * _
  vector

private theorem scale_pos : 0 < S :=
  div_pos (mul_pos (hm 1) (hm.mass_pos _)) (hm.gap_theta_pos _)

private theorem star_val : m.star = S * (1 + e + f) := by
  have h := potential W hm 0
  simp only [ang_zero, d_zero, sub_zero, mul_zero, add_zero, div_one, one_mul] at h
  exact h

private theorem stationary : 1 = e * N + f * P := by
  have left : HasDerivAt (fun u => m.V (m.ang W (angle u))) 0 0 :=
    ((hm.hasDerivAt_V (hm.theta_mem A)).comp_of_eq 0
      ((m.hasDerivAt_ang W _).comp 0 (angle_deriv W 0))
      (ang_zero W).symm).congr_deriv (by rw [hm.V'_theta, zero_mul])
  rw [funext (potential W hm)] at left
  have i := hasDerivAt_id' (0 : ℝ)
  have d : HasDerivAt D 0 0 :=
    ((((i.pow 2).const_mul _).const_add _).sqrt (by simp)).congr_deriv (by simp)
  have h : HasDerivAt (fun u : ℝ => 1 / (1 - u)) 1 0 :=
    ((hasDerivAt_const ..).div (i.const_sub _) (by simp)).congr_deriv (by simp)
  have term (k p : ℝ) : HasDerivAt (fun u => k / (1 + p * u)) (-(k * p)) 0 :=
    ((hasDerivAt_const ..).div ((i.const_mul p).const_add _) (by simp)).congr_deriv
      (by simp)
  have eq := left.unique
    ((d.mul ((h.add (term e N)).add (term f P))).const_mul S)
  rw [zero_mul, zero_add, d_zero, one_mul] at eq
  have z := (mul_eq_zero.mp eq.symm).resolve_left (scale_pos W hm).ne'
  vector [z]

/-- Regularized expression. -/
theorem source_eq {t u : ℝ} (hu : u ∈ Ioo 0 1) (htu : t = 1 - u) :
    t * (m.V (m.ang W (angle u)) / m.star - 1) = (params m W u).source t u := by
  let k := N⁻¹
  let β := 1 - f * P * (1 - P * k) / (1 + P * u)
  let E := 1 + e + f
  let C := (params m W u).C
  have up := hu.1
  have np := n_pos W hm
  have kp := inv_pos.mpr np
  have ku : 0 < k + u := add_pos kp up
  have tp : 0 < t := htu.symm ▸ sub_pos.mpr hu.2
  have pp : -1 < P := (lt_div_iff₀ (add_pos zero_lt_one (hm.ratio_pos W))).mpr (by est [np])
  have pu : 0 < 1 + P * u := by est [mul_lt_mul_of_pos_right pp up, hu.2]
  have rem : e / (1 + N * u) + f / (1 + P * u) = e + f - u + u ^ 2 * β / (k + u) := by
    have nk : N * k = 1 := mul_inv_cancel₀ np.ne'
    rw [show 1 + N * u = N * (k + u) by rw [mul_add, nk],
      ← div_div, div_eq_mul_inv e N]
    change e * k / _ + _ = _
    have ek : e = (1 - f * P) * k := by vector [stationary W hm, nk]
    rw [ek]
    unfold β
    vector [pu, ku]
  let L := 1 + t * β / (k + u)
  have sum :
      t * (1 / t + (e + f - u + u ^ 2 * β / (k + u))) = t * E + u ^ 2 * L := by
    unfold E L
    vector [tp, htu]
  have dc : 1 + C * u ^ 2 = D u := by
    have ds : D u ^ 2 = 1 + T ^ 2 * u ^ 2 := sq_sqrt (by positivity)
    have nz : 0 < 1 + D u := add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)
    change 1 + T ^ 2 / (1 + D u) * u ^ 2 = _
    vector [ds, nz]
  have star : m.star = S * E := star_val W hm
  have Ep := pos_of_mul_pos_right (star ▸ hm.star_pos) (scale_pos W hm).le
  rw [potential W hm, star, mul_div_mul_left _ _ (scale_pos W hm).ne',
    add_assoc, rem, ← htu, mul_sub, ← mul_div_assoc, mul_left_comm t, sum]
  change _ = u ^ 2 * (t * C + (1 + C * u ^ 2) * (E⁻¹ + t * (E⁻¹ * β) / (k + u)))
  rw [show E⁻¹ + t * (E⁻¹ * β) / (k + u) = E⁻¹ * L by unfold L; vector]
  vector [dc, Ep]

/-! ## Changing variables on the passage -/

private theorem angle_one : angle 1 = 0 := by
  obtain ⟨hl, hu⟩ := hm.angle_mem (Ioo_subset_Icc_self (hm.theta_mem W))
  rw [fromWall, mul_one, arctan_tan hl hu, sub_self]

private theorem regularLeg (out upper : Bool) {v : ℝ → ℝ}
    (hv : m.ScalarLeg W (bif out then 1 else -1) v) :
    let U x := 1 - tLeg out x
    let Y x := v (angle (U x)) + 1
    Leg out upper (params m W) (Y 0) (Y 1) := by
  intro U Y
  let Z (x : ℝ) := bif out then x else 1 - x  -- |z|
  let δ : ℝ := bif out then 1 else -1
  have dU (x : ℝ) : HasDerivAt U (-(2 * Z x * δ)) x := by
    have dZ : HasDerivAt Z δ x := by
      cases out
      · exact (hasDerivAt_id' x).const_sub _
      · exact hasDerivAt_id' x
    exact ((dZ.pow 2).const_sub 1).congr_deriv (by simp)
  have zmap : MapsTo Z (Icc 0 1) (Icc 0 1) := by
    intro x hx
    cases out
    · exact ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
    · exact hx
  have tp := hm.tan_theta_pos W
  have anti : StrictAnti angle := fun _ _ lt =>
    sub_lt_sub_left (arctan_strictMono (mul_lt_mul_of_pos_left lt tp)) _
  have maps : MapsTo (angle ∘ U) (Icc 0 1) (Icc 0 θ) := by
    intro x hx
    have zu := zmap hx
    have h : U x ∈ Icc 0 1 :=
      ⟨sub_nonneg.mpr (pow_le_one₀ zu.1 zu.2), sub_le_self _ (sq_nonneg _)⟩
    simpa only [angle_one W hm, angle_zero, Function.comp_apply] using
      anti.antitone.mapsTo_Icc h
  have low : ∀ x ∈ Icc 0 1, 0 ≤ Y x := fun x hx =>
    neg_le_iff_add_nonneg.mp (hv.bounds (maps hx)).1
  have cont := hv.continuous.comp
    (fun x _ => ((angle_deriv W _).comp x (dU x)).continuousAt.continuousWithinAt)
    maps
  refine ⟨low 0 (left_mem_Icc.mpr zero_le_one), low 1 (right_mem_Icc.mpr zero_le_one),
    Y, deriv Y, cont.add continuousOn_const, rfl, rfl, ?_⟩
  intro x hx
  let t := tLeg out x
  let u := U x
  let ψ := angle u
  obtain ⟨tm, tlt⟩ := tLeg_mem out hx
  have hu : u ∈ Ioo 0 1 := ⟨sub_pos.mpr tlt, sub_lt_self _ tm⟩
  have ha : ψ ∈ Ioo 0 θ := by
    simpa only [angle_one W hm, angle_zero] using anti.mapsTo_Ioo hu
  let V := m.V (m.ang W ψ) / m.star
  have rad : 0 < V - v ψ ^ 2 := by
    have v2 : v ψ ^ 2 ≤ 1 := by
      obtain ⟨l, h⟩ := hv.bounds (Ioo_subset_Icc_self ha)
      est [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]
    refine sub_pos.mpr (v2.trans_lt ((one_lt_div hm.star_pos).mpr (hm.star_lt
      (m.ang_mem_Ioo W ⟨ha.1, ha.2.trans (hm.theta_lt W)⟩) ?_)))
    exact ne_of_apply_ne (m.ang W) (by rw [m.ang_ang, m.ang_theta]; exact ha.2.ne)
  let H := 1 + T ^ 2 * u ^ 2
  have hp : 0 < H := by unfold H; positivity
  let k := T / H
  have dy : HasDerivAt Y (k * Z x * √(V - v ψ ^ 2)) x := by
    apply (((hv.deriv _ ha).comp x ((angle_deriv W _).comp x (dU x))).add_const 1).congr_deriv
    have dd : δ ^ 2 = 1 := by cases out <;> simp [δ]
    change δ * √(V - v ψ ^ 2) / 2 * (-T / H * _) = T / H * _ * _
    vector [dd]
  have zp : 0 < Z x := by
    cases out
    · exact sub_pos.mpr hx.2
    · exact hx.1
  have dp := mul_pos (mul_pos (div_pos tp hp) zp) (sqrt_pos.mpr rad)
  rw [dy.deriv]
  refine ⟨dy, ?_, dp.le, ?_⟩
  · by_contra! h
    have minimum : IsLocalMin Y x := Filter.mem_of_superset (Icc_mem_nhds hx.1 hx.2)
      (fun y hy => h.trans (low y hy))
    exact dp.ne' (minimum.hasDerivAt_eq_zero dy)
  · have ksq : (params m W u).coeff u * k ^ 2 = 1 := by
      have kc : (params m W u).coeff u * T ^ 2 = H ^ 2 := by
        dsimp [Params.coeff, params, H]
        vector [tp]
      rw [show k = T / H from rfl, div_pow, ← mul_div_assoc, kc, div_self (by positivity)]
    change (params m W u).Ineq upper t u (v ψ + 1) _
    unfold Params.Ineq
    rw [← source_eq W hm hu (show t = 1 - u from (sub_sub_cancel _ _).symm),
      mul_pow, mul_pow, sq_sqrt rad.le, ← mul_assoc, ← mul_assoc, ksq, one_mul]
    have eq : t * (V - v ψ ^ 2) + t * (v ψ + 1) ^ 2 =
        2 * t * (v ψ + 1) + t * (V - 1) := by vector
    cases upper
    · exact eq.le
    · exact eq.ge

/-- Every scalar run satisfies both passage inequalities with the true parameters. -/
theorem regular (upper : Bool) {y y' : ℝ} (h : m.ScalarRun W y y') :
    Passage upper (params m W) (y + 1) (y' + 1) := by
  obtain ⟨v, g, hv, hg, rfl, join, rfl⟩ := h
  refine ⟨g 0 + 1, ?_, ?_⟩
  · simpa [tLeg, angle_zero, angle_one W hm, join] using regularLeg W hm false upper hv
  · simpa [tLeg, angle_zero, angle_one W hm] using regularLeg W hm true upper hg

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Mass
