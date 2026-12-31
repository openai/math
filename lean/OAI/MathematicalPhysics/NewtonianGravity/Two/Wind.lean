module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.CrossDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

import OAI.MathematicalPhysics.NewtonianGravity.Directional

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Wind

open Filter
open scoped ContDiff FastNormed Real Topology

variable {p η : Pair} {a q Δ b : ℝ} {n : ℕ}

/-! ## Mesh -/

theorem isMesh_mesh (hn : 0 < n) : IsMesh (mesh n) := ⟨n, hn, rfl⟩

theorem IsMesh.fst_pos (h : IsMesh η) : 0 < η.1 := by
  obtain ⟨_, _, rfl⟩ := h
  unfold mesh
  dsimp
  positivity

theorem IsMesh.snd_pos (h : IsMesh η) : 0 < η.2 := by
  obtain ⟨_, _, rfl⟩ := h
  unfold mesh
  dsimp
  positivity

theorem IsMesh.snd_eq (h : IsMesh η) : η.2 = η.1 ^ (3 / 2 : ℝ) := by
  obtain ⟨_, _, rfl⟩ := h
  dsimp [mesh]
  rw [← Real.rpow_mul (by positivity)]
  norm_num

theorem tendsto_mesh : Tendsto mesh atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hh := h.rpow_const (p := 2 / 3) (Or.inr (by positivity))
  rw [Real.zero_rpow (by norm_num)] at hh
  exact hh.prodMk_nhds h

/-- Round a positive dial value to the mesh from below. -/
def rounded (a : ℝ) : Pair := mesh ⌈(a ^ (3 / 2 : ℝ))⁻¹⌉₊

theorem rounded_mesh (ha : 0 < a) : IsMesh (rounded a) :=
  isMesh_mesh (Nat.ceil_pos.mpr (by positivity))

/-- Mesh errors: order 5/2 and order 3 respectively. -/
theorem rounded_est (ha : 0 < a) :
    |(rounded a).1 - a| ≤ a ^ (5 / 2 : ℝ) ∧
    |(rounded a).2 - a ^ (3 / 2 : ℝ)| ≤ a ^ 3 := by
  let D := a ^ (3 / 2 : ℝ)
  have hD : 0 < D := by unfold D; positivity
  let N : ℝ := ⌈D⁻¹⌉₊
  let t := N * D
  have ht : 1 ≤ t := (div_le_iff₀ hD).mp (by rw [one_div]; exact Nat.le_ceil _)
  have ht' : t ≤ 1 + D :=
    calc
      _ ≤ (D⁻¹ + 1) * D := mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (by positivity : 0 ≤ D⁻¹)).le hD.le
      _ = _ := by rw [add_mul, inv_mul_cancel₀ hD.ne', one_mul]
  have ht0 := lt_of_lt_of_le zero_lt_one ht
  let v := t⁻¹
  have hv : 0 < v := inv_pos.mpr ht0
  have hv1 : v ≤ 1 := inv_le_one_of_one_le₀ ht
  have hvest : 1 - D ≤ v := by
    rw [show v = 1 / t by simp [v], le_div_iff₀ ht0]
    linear_combination D * ht + ht'

  have bound {x z : ℝ} (hx : 0 < x) (hl : v ≤ z) (hr : z ≤ 1) :
      |x * z - x| ≤ x * D := by
    rw [← mul_sub_one, abs_mul, abs_of_pos hx, abs_of_nonpos (sub_nonpos.mpr hr)]
    exact mul_le_mul_of_nonneg_left (by linear_combination hl + hvest) hx.le
  have hN : N⁻¹ = D * v := by
    simp only [v, t, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
  change |N⁻¹ ^ (2 / 3 : ℝ) - a| ≤ _ ∧ |N⁻¹ - D| ≤ _
  rw [hN]
  constructor
  · have h : D ^ (2 / 3 : ℝ) = a := by
      unfold D
      rw [← Real.rpow_mul ha.le]
      norm_num
    rw [Real.mul_rpow hD.le hv.le, h, show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num,
      Real.rpow_add ha, Real.rpow_one]
    exact bound ha (Real.self_le_rpow_of_le_one hv.le hv1 (by norm_num))
      (Real.rpow_le_one hv.le hv1 (by norm_num))
  · have h : a ^ 3 = D * D := by
      unfold D
      rw [← Real.rpow_add ha]
      norm_num
    rw [h]
    exact bound hD le_rfl hv1

/-! ## Positivity and regularity -/

theorem par_pos {k κ h : ℝ} (hk : 0 < k) (hκ : 0 < κ) (hh : h < 0) : Pos (par k κ h) := by
  have : 0 < -2 * h := mul_pos_of_neg_of_neg (by norm_num) hh
  unfold Pos par
  constructor <;> dsimp <;> positivity

theorem Pos.phase_pos (h : Pos p) (hb : 0 < b) : 0 < phase p b := by
  obtain ⟨h₁, h₂⟩ := h
  unfold phase
  positivity

private theorem denom_pos (h : q < 2 * π) : 0 < 1 - q / (2 * π) :=
  sub_pos_of_lt ((div_lt_one (by positivity)).mpr h)

theorem Pos.rad_pos (h : Pos p) (hq : q < 2 * π) : 0 < rad p q :=
  Real.rpow_pos_of_pos (div_pos h.2 (denom_pos hq)) _

theorem Pos.regular (h : Pos p) (ha : 0 ≤ a) (hq : q < 2 * π) : Regular p a q :=
  ⟨h, hq, add_pos_of_pos_of_nonneg (pow_pos h.1 _) (mul_nonneg ha (h.rad_pos hq).le)⟩

theorem Pos.regular_zero (h : Pos p) : Regular p 0 0 := h.regular le_rfl (by positivity)

theorem Regular.rad_pos (h : Regular p a q) : 0 < rad p q := h.pos.rad_pos h.lt

theorem Regular.root_pos (h : Regular p a q) : 0 < √(p.1 ^ 2 + a * rad p q) :=
  Real.sqrt_pos_of_pos h.radius

theorem Regular.factor_pos (h : Regular p a q) : 0 < factor p a q :=
  div_pos h.rad_pos (add_pos h.root_pos h.pos.1)

theorem Regular.slope_pos (h : Regular p a q) : 0 < slope p a q :=
  div_pos h.rad_pos (mul_pos (mul_pos (by norm_num) h.root_pos) (sub_pos.mpr h.lt))

/-- The nominal binding formula at a regular point. -/
abbrev Safe (p η : Pair) (Δ : ℝ) : Prop := Regular p η.1 (η.2 * Δ)

theorem Safe.wb_pos (h : Safe p η Δ) (hη : 0 < η.1) : 0 < wb p η Δ :=
  mul_pos hη h.factor_pos

theorem Pos.safe_zero (h : Pos p) (Δ : ℝ) : Safe p 0 Δ := by
  simpa only [Safe, Prod.fst_zero, Prod.snd_zero, zero_mul] using h.regular_zero

@[simp] theorem wb_zero (p : Pair) (Δ : ℝ) : wb p 0 Δ = 0 := zero_mul _

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞ω}
variable {p η : E → Pair} {a b q Δ : E → ℝ}

theorem contDiffAt_par {u v h : E → ℝ}
    (hu : ContDiffAt ℝ k u x) (hv : ContDiffAt ℝ k v x) (hh : ContDiffAt ℝ k h x)
    (neg : h x < 0) :
    ContDiffAt ℝ k (fun y => par (u y) (v y) (h y)) x := by
  have hp : 0 < -2 * h x := mul_pos_of_neg_of_neg (by norm_num) neg
  have hr := (contDiffAt_const.mul hh).sqrt hp.ne'
  exact (hu.div hr (Real.sqrt_pos_of_pos hp).ne').prodMk
    ((hv.mul (hu.pow 2)).div (hr.pow 3) (pow_ne_zero _ (Real.sqrt_pos_of_pos hp).ne'))

theorem contDiffAt_phase (hp : ContDiffAt ℝ k p x) (hb : ContDiffAt ℝ k b x)
    (h : Pos (p x)) (hbx : 0 < b x) :
    ContDiffAt ℝ k (fun y => phase (p y) (b y)) x := by
  have h1 := h.1
  have hp' : 0 < b x * (2 * (p x).1 + b x) := by positivity
  exact (contDiffAt_const.mul hp.snd).div
    (((hb.mul ((contDiffAt_const.mul hp.fst).add hb)).sqrt hp'.ne').pow 3)
    (pow_ne_zero _ (Real.sqrt_pos_of_pos hp').ne')

theorem contDiffAt_rad (hp : ContDiffAt ℝ k p x) (hq : ContDiffAt ℝ k q x)
    (h : Pos (p x)) (hqx : q x < 2 * π) :
    ContDiffAt ℝ k (fun y => rad (p y) (q y)) x :=
  (hp.snd.div (contDiffAt_const.sub (hq.div_const _)) (denom_pos hqx).ne').rpow
    contDiffAt_const (div_pos h.2 (denom_pos hqx)).ne'

theorem contDiffAt_factor (hp : ContDiffAt ℝ k p x) (ha : ContDiffAt ℝ k a x)
    (hq : ContDiffAt ℝ k q x) (h : Regular (p x) (a x) (q x)) :
    ContDiffAt ℝ k (fun y => factor (p y) (a y) (q y)) x := by
  have hr := contDiffAt_rad hp hq h.pos h.lt
  have hs := ((hp.fst.pow 2).add (ha.mul hr)).sqrt h.radius.ne'
  exact hr.div (hs.add hp.fst) (add_pos h.root_pos h.pos.1).ne'

theorem contDiffAt_slope (hp : ContDiffAt ℝ k p x) (ha : ContDiffAt ℝ k a x)
    (hq : ContDiffAt ℝ k q x) (h : Regular (p x) (a x) (q x)) :
    ContDiffAt ℝ k (fun y => slope (p y) (a y) (q y)) x := by
  have hr := contDiffAt_rad hp hq h.pos h.lt
  have hs := ((hp.fst.pow 2).add (ha.mul hr)).sqrt h.radius.ne'
  exact hr.div ((contDiffAt_const.mul hs).mul (contDiffAt_const.sub hq))
    (mul_pos (mul_pos (by norm_num) h.root_pos) (sub_pos.mpr h.lt)).ne'

theorem contDiffAt_wb (hp : ContDiffAt ℝ k p x) (hη : ContDiffAt ℝ k η x)
    (hΔ : ContDiffAt ℝ k Δ x) (h : Safe (p x) (η x) (Δ x)) :
    ContDiffAt ℝ k (fun y => wb (p y) (η y) (Δ y)) x :=
  hη.fst.mul (contDiffAt_factor hp hη.fst (hη.snd.mul hΔ) h)

end

section

variable {ι : Type*} {l : Filter ι} {P H : ι → Pair} {A Q D : ι → ℝ}

theorem Pos.eventually (h : Pos p) (hp : Tendsto P l (𝓝 p)) :
    ∀ᶠ i in l, Pos (P i) :=
  (hp.fst_nhds.eventually (lt_mem_nhds h.1)).and (hp.snd_nhds.eventually (lt_mem_nhds h.2))

theorem Regular.eventually (h : Regular p a q) (hp : Tendsto P l (𝓝 p))
    (ha : Tendsto A l (𝓝 a)) (hq : Tendsto Q l (𝓝 q)) :
    ∀ᶠ i in l, Regular (P i) (A i) (Q i) := by
  have hcd := contDiffAt_rad (k := 0) (x := (p, q))
    contDiffAt_id.fst contDiffAt_id.snd h.pos h.lt
  have hr := (hp.fst_nhds.pow 2).add (ha.mul (hcd.continuousAt.tendsto.comp
    (hp.prodMk_nhds hq)))
  filter_upwards [h.pos.eventually hp, hq.eventually (gt_mem_nhds h.lt),
    hr.eventually (lt_mem_nhds h.radius)] with i hi hqi hri
  exact ⟨hi, hqi, hri⟩

theorem Safe.eventually (h : Safe p η Δ) (hp : Tendsto P l (𝓝 p))
    (hη : Tendsto H l (𝓝 η)) (hΔ : Tendsto D l (𝓝 Δ)) :
    ∀ᶠ i in l, Safe (P i) (H i) (D i) :=
  Regular.eventually h hp hη.fst_nhds (hη.snd_nhds.mul hΔ)

end

/-! ## Mesh identity -/

theorem Safe.wb_eq (h : Safe p η Δ) :
    wb p η Δ = √(p.1 ^ 2 + η.1 * rad p (η.2 * Δ)) - p.1 := by
  rw [wb, factor, ← mul_div_assoc, div_eq_iff (add_pos h.root_pos h.pos.1).ne']
  linear_combination - Real.sq_sqrt h.radius.le

theorem Safe.quadratic (h : Safe p η Δ) :
    wb p η Δ * (2 * p.1 + wb p η Δ) = η.1 * rad p (η.2 * Δ) := by
  rw [h.wb_eq]
  linear_combination Real.sq_sqrt h.radius.le

/-- Exact phase interpolation on the mesh. -/
theorem Safe.phase_wb (h : Safe p η Δ) (hm : IsMesh η) :
    phase p (wb p η Δ) + Δ = 2 * π / η.2 := by
  have hpow : ∀ t : ℝ, 0 ≤ t → √t ^ 3 = t ^ (3 / 2 : ℝ) := by
    intro t ht
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht]
    norm_num
  have hden := denom_pos h.lt
  have h2 := h.pos.2
  rw [phase, h.quadratic, hpow _ (mul_nonneg hm.fst_pos.le h.rad_pos.le),
    Real.mul_rpow hm.fst_pos.le h.rad_pos.le, ← hm.snd_eq,
    rad, ← Real.rpow_mul (div_pos h2 hden).le]
  norm_num
  have hm2 := hm.snd_pos
  field_simp
  ring

theorem Safe.phase_wb_nat (h : Safe p η Δ) (hm : IsMesh η) :
    ∃ n : ℕ, phase p (wb p η Δ) + Δ = 2 * π * n := by
  rw [h.phase_wb hm]
  obtain ⟨n, _, rfl⟩ := hm
  exact ⟨n, div_inv_eq_mul ..⟩

/-! ## Slopes -/

theorem Pos.rad_hasDerivAt (h : Pos p) (hq : q < 2 * π) :
    HasDerivAt (rad p) ((2 / 3) * rad p q / (2 * π - q)) q := by
  have h2 := h.2
  have hd := denom_pos hq
  have hden := ((hasDerivAt_id' q).div_const (2 * π)).const_sub 1
  have hquot := (hasDerivAt_const q p.2).div hden hd.ne'
  refine (hquot.rpow_const (p := 2 / 3) (Or.inl (div_pos h2 hd).ne')).congr_deriv ?_
  dsimp [rad]
  rw [Real.rpow_sub_one (div_pos h2 hd).ne', zero_mul, zero_sub, mul_neg, neg_neg]
  have he : 2 * π - q = (2 * π) * (1 - q / (2 * π)) := by field_simp
  rw [he]
  generalize 1 - q / (2 * π) = z at hd ⊢
  field_simp

/-- Derivative in the momentum gap. -/
theorem Safe.wb_hasDerivAt (h : Safe p η Δ) :
    HasDerivAt (wb p η) (η.1 * η.2 * slope p η.1 (η.2 * Δ)) Δ := by
  have hΔ := (hasDerivAt_id' Δ).const_mul η.2
  have hrad := ((h.pos.rad_hasDerivAt h.lt).comp Δ hΔ).const_mul η.1
  have hroot := ((hrad.const_add (p.1 ^ 2)).sqrt h.radius.ne').sub_const p.1
  refine (hroot.congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp [slope]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · exact (h.eventually tendsto_const_nhds tendsto_const_nhds tendsto_id).mono
      fun _ hi => hi.wb_eq

theorem Safe.deriv_wb (h : Safe p η Δ) :
    deriv (wb p η) Δ = η.1 * η.2 * slope p η.1 (η.2 * Δ) :=
  h.wb_hasDerivAt.deriv

theorem Safe.deriv_wb_pos (h : Safe p η Δ) (hm : IsMesh η) : 0 < deriv (wb p η) Δ := by
  rw [h.deriv_wb]
  exact mul_pos (mul_pos hm.fst_pos hm.snd_pos) h.slope_pos

/-- At zero dial, only changes in the first dial component affect the binding. -/
theorem fderiv_wb_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p η : E → Pair} {Δ : E → ℝ} {x : E}
    (hp : DifferentiableAt ℝ p x) (hη : DifferentiableAt ℝ η x)
    (hΔ : DifferentiableAt ℝ Δ x) (h : Pos (p x)) (h0 : η x = 0) (v : E) :
    fderiv ℝ (fun y => wb (p y) (η y) (Δ y)) x v =
      factor (p x) 0 0 * (fderiv ℝ η x v).1 := by
  have hr : Safe (p x) (η x) (Δ x) := h0.symm ▸ h.safe_zero (Δ x)
  have hc := contDiffAt_factor (x := (p x, (η x).1, (η x).2 * Δ x)) (k := 1)
    contDiffAt_id.fst contDiffAt_id.snd.fst contDiffAt_id.snd.snd hr
  have hcomp := (hc.differentiableAt one_ne_zero).comp x
    (hp.prodMk (hη.fst.prodMk (hη.snd.mul hΔ)))
  refine ((Dx.fderiv hη v).fst.mul (Dx.fderiv hcomp v)).eq.trans ?_
  dsimp
  rw [h0, Prod.fst_zero, Prod.snd_zero, zero_mul, zero_mul, add_zero, mul_comm]

theorem Pos.phase_hasDerivAt (h : Pos p) (hb : 0 < b) :
    HasDerivAt (phase p)
      (-(6 * π * p.2 * (p.1 + b) / √(b * (2 * p.1 + b)) ^ 5)) b := by
  have h1 := h.1
  have hp : 0 < b * (2 * p.1 + b) := by positivity
  have hs := Real.sqrt_pos_of_pos hp
  have hd := hasDerivAt_id' b
  have hden := (((hd.mul (hd.const_add (2 * p.1))).sqrt hp.ne').pow 3)
  refine ((hasDerivAt_const b (2 * π * p.2)).div hden (pow_ne_zero 3 hs.ne')).congr_deriv ?_
  dsimp
  simp only [zero_mul, zero_sub, one_mul, mul_one]
  generalize √(b * (2 * p.1 + b)) = s at hs ⊢
  field_simp
  ring

theorem Pos.deriv_phase_neg (h : Pos p) (hb : 0 < b) : deriv (phase p) b < 0 := by
  rw [(h.phase_hasDerivAt hb).deriv, neg_neg_iff_pos]
  obtain ⟨h1, h2⟩ := h
  positivity

end OAI.MathematicalPhysics.NewtonianGravity.Two.Wind

/-!
## Wind link equation

A wind is used to reach a required momentum at the next inlet. With the regular
interpolation, the equation to solve is

`b = wb p η (g b)`,

where `b` is the shared binding and `g` gives the required increment (gap). Here:
identities for the link equation and its derivatives. For existence and stability as
the dial `η` goes to zero, see `JoinConv`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Wind

open Filter
open scoped ContDiff FastNormed Real Topology

/-- The link equation, with regularity. -/
structure Matches (p η : Pair) (b Δ : ℝ) : Prop where
  eq : b = wb p η Δ
  safe : Safe p η Δ

section
variable (p η : Pair) (g : ℝ → ℝ) (b : ℝ)

def residual : ℝ := b - wb p η (g b)

/-- Link Jacobian denominator. -/
def jac : ℝ := 1 - deriv (wb p η) (g b) * deriv g b

/-- The unit factor in transmission formulas. -/
def atten : ℝ := slope p η.1 (η.2 * g b) / jac p η g b

/-- A good root of the link equation. -/
structure Root : Prop where
  joins : Matches p η b (g b)
  pos : 0 < jac p η g b
end

variable {p η : Pair} {g : ℝ → ℝ} {b Δ : ℝ}

theorem Safe.matches_wb (h : Safe p η Δ) : Matches p η (wb p η Δ) Δ := ⟨rfl, h⟩

theorem Matches.pos (h : Matches p η b Δ) (hm : IsMesh η) : 0 < b :=
  h.eq.symm ▸ h.safe.wb_pos hm.fst_pos

theorem Matches.phase (h : Matches p η b Δ) (hm : IsMesh η) :
    ∃ i : ℤ, Wind.phase p b + Δ = 2 * π * i := by
  rw [h.eq]
  obtain ⟨n, hn⟩ := h.safe.phase_wb_nat hm
  exact ⟨n, by simpa only [Int.cast_natCast]⟩

theorem Root.atten_pos (h : Root p η g b) : 0 < atten p η g b :=
  div_pos h.joins.safe.slope_pos h.pos

theorem hasDerivAt_residual (h : Safe p η (g b)) (hg : DifferentiableAt ℝ g b) :
    HasDerivAt (residual p η g) (jac p η g b) b := by
  rw [jac, h.deriv_wb]
  exact (hasDerivAt_id' b).sub (h.wb_hasDerivAt.comp b hg.hasDerivAt)

/-- If the second dial component is zero, binding is simply independent of gap. -/
theorem wb_const (h : η.2 = 0) (p : Pair) (Δ : ℝ) :
    wb p η Δ = wb p η 0 := by
  simp only [wb, h, zero_mul]

theorem Matches.eq_const (h : Matches p η b Δ) (hη : η.2 = 0) :
    b = wb p η 0 := h.eq.trans (wb_const hη p Δ)

@[simp] theorem jac_zero (p : Pair) (g : ℝ → ℝ) (b : ℝ) : jac p 0 g b = 1 := by
  rw [jac, show wb p 0 = fun _ => 0 from funext (wb_zero p), deriv_const, zero_mul, sub_zero]

@[simp] theorem atten_zero (p : Pair) (g : ℝ → ℝ) (b : ℝ) :
    atten p 0 g b = slope p 0 0 := by
  rw [atten, jac_zero, div_one, Prod.snd_zero, zero_mul]; rfl

theorem Pos.root_zero (h : Pos p) (g : ℝ → ℝ) : Root p 0 g 0 :=
  ⟨⟨(wb_zero ..).symm, h.safe_zero _⟩, by rw [jac_zero]; exact zero_lt_one⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {B : E → ℝ}

theorem fderiv_match {Δ : E → ℝ} (hd : DifferentiableAt ℝ Δ x)
    (hm : ∀ᶠ y in 𝓝 x, Matches p η (B y) (Δ y)) (v : E) :
    fderiv ℝ B x v = deriv (wb p η) (Δ x) * fderiv ℝ Δ x v := by
  have hs := hm.self_of_nhds.safe
  rw [hs.deriv_wb]
  exact (((Dx.fderiv hd v).postcomp hs.wb_hasDerivAt).congr_of_eventuallyEq
    (hm.mono fun _ h => h.eq)).eq

/-- Splitting the derivative into partial derivatives in the exterior variable
and at the binding. -/
theorem fderiv_pair {g : E → ℝ → F}
    (hg : DifferentiableAt ℝ (fun z : E × ℝ => g z.1 z.2) (x, b)) (v : E) (s : ℝ) :
    fderiv ℝ (fun z : E × ℝ => g z.1 z.2) (x, b) (v, s) =
      fderiv ℝ (fun y => g y b) x v + s • deriv (g x) b := by
  have h₁ : Dx x v (fun y => g y b) _ :=
    (Dx.fderiv hg (v, 0)).comp (f := fun y => (y, b)) ((Dx.id ..).prodMk (Dx.const _ _ b))
  have h₂ : Dx b 1 (g x) _ :=
    (Dx.fderiv hg (0, 1)).comp ((Dx.const _ _ x).prodMk (Dx.id ..))
  have he : (v, s) = (v, (0 : ℝ)) + s • ((0 : E), (1 : ℝ)) := by
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero, zero_add]
  rw [he, map_add, map_smul, h₁.eq, h₂.hasDerivAt.deriv]

theorem fderiv_link {g : E → ℝ → ℝ} (hb : DifferentiableAt ℝ B x)
    (hg : DifferentiableAt ℝ (fun z : E × ℝ => g z.1 z.2) (x, B x))
    (hm : ∀ᶠ y in 𝓝 x, Matches p η (B y) (g y (B y))) (v : E) :
    jac p η (g x) (B x) * fderiv ℝ B x v =
      deriv (wb p η) (g x (B x)) * fderiv ℝ (fun y => g y (B x)) x v := by
  have hd := (Dx.fderiv hg _).comp (f := fun y => (y, B y)) ((Dx.id ..).prodMk (Dx.fderiv hb v))
  have he := fderiv_match hd.diff hm v
  rw [hd.eq, fderiv_pair hg, smul_eq_mul, mul_add, mul_comm (fderiv ℝ B x v),
    ← mul_assoc] at he
  rw [jac, sub_mul, one_mul]
  exact sub_eq_of_eq_add he

theorem Root.cancel {u v : ℝ} (h : Root p η g b)
    (he : jac p η g b * u = deriv (wb p η) (g b) * v) :
    u = (η.1 * η.2 * atten p η g b) * v := by
  apply mul_left_cancel₀ h.pos.ne'
  rw [he, h.joins.safe.deriv_wb, atten, ← mul_assoc (jac ..),
    mul_left_comm (jac ..), mul_div_cancel₀ _ h.pos.ne']

theorem fderiv_root {g : E → ℝ → ℝ} (hb : DifferentiableAt ℝ B x)
    (hg : DifferentiableAt ℝ (fun z : E × ℝ => g z.1 z.2) (x, B x))
    (hm : ∀ᶠ y in 𝓝 x, Root p η (g y) (B y)) (v : E) :
    fderiv ℝ B x v =
      (η.1 * η.2 * atten p η (g x) (B x)) * fderiv ℝ (fun y => g y (B x)) x v :=
  hm.self_of_nhds.cancel (fderiv_link hb hg (hm.mono fun _ h => h.joins) v)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Wind
