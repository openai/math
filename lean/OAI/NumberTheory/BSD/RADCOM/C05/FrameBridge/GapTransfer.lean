module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Grade
public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.LaneMoment
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Signs
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Layer

/-!
# The sign gap survives Gaussianization
-/

noncomputable section
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy Gauss PermCharge
open MeasureTheory
open scoped BigOperators RealInnerProductSpace

universe u
namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge

namespace Grade

variable {A : Data.{u}} (G : Grade A)

/-- Twice the midpoint magnitude. -/
@[expose] public def m (v : A.lane.U) := size (cadd (G.p v) (G.p (-v)))

public theorem m_nonneg (v) : 0 ≤ G.m v := size_nonneg _

public theorem size_p (u) : size (G.p u) = ‖u‖ :=
  (G.c.size_gradeF _).trans (G.valid.size_p _)

theorem dist_p (u v) : dist (G.p u) (G.p v) ≤ dist u v :=
  (G.c.dist_gradeF_le ..).trans_eq (G.valid.dist_p ..)

public theorem pair_sum_le (u) (x) :
    pair x (G.p u) + pair x (G.p (-u)) ≤ G.m u * size x := by
  rw [pair_comm, pair_comm x]
  exact (pair_cadd ..).trans (pair_le ..)

theorem m_sq (v) : G.m v ^ 2 = 2 * G.defect v := by
  rw [m, defect, size_sq_cadd, size_p, size_p, norm_neg]
  ring

theorem lip (u v) : |G.m u - G.m v| ≤ 2 * dist u v := by
  refine (abs_size_sub ..).trans ((dist_cadd_le ..).trans ?_)
  exact (add_le_add (G.dist_p ..) (G.dist_p ..)).trans_eq (by rw [dist_neg_neg, two_mul])

@[local fun_prop] theorem pleasant : Pleasant G.m := by
  apply Pleasant.of_lipschitz (C := 2)
  exact LipschitzWith.of_dist_le_mul fun u v ↦ by simpa [Real.dist_eq] using G.lip u v

theorem smul {a : ℝ} (ha : 0 ≤ a) (u) : G.m (a • u) = a * G.m u := by
  unfold m p
  rw [← smul_neg, A.p_smul ha, A.p_smul ha, G.c.gradeF_dil, G.c.gradeF_dil, ← dil_cadd,
    size_dil ha]

theorem pair_ge (u v) : ⟪u, v⟫ ≤ pair (G.p u) (G.p v) := by
  have h := sq_le_sq₀ dist_nonneg dist_nonneg |>.mpr (G.dist_p u v)
  rw [dist_sq_eq, size_p, size_p, dist_eq_norm, norm_sub_sq_real] at h
  linarith

theorem mid_sq {w} (u v) (hw : u + v = w + w) :
    G.m w ^ 2 ≤ 2 * (G.m u + G.m v) * ‖w‖ := by
  have h₁ := G.pair_sum_le u (G.p (-w))
  have h₂ := G.pair_sum_le v (G.p w)
  rw [size_p, norm_neg] at h₁
  rw [size_p] at h₂
  have hd : dist (G.p u) (G.p (-v)) ≤ 2 * ‖w‖ :=
    (G.dist_p ..).trans (by rw [dist_eq_norm, sub_neg_eq_add, hw, two_mul]; exact norm_add_le ..)
  have h := (four_point (G.p w) (G.p (-w)) (G.p u) (G.p (-v))).trans
    (mul_le_mul_of_nonneg_left hd dist_nonneg)
  have hu := G.pair_ge (-w) (-u)
  have hv := G.pair_ge (-w) (-v)
  rw [inner_neg_neg] at hu hv
  have hsum : ⟪w, u⟫ + ⟪w, v⟫ = 2 * ‖w‖ ^ 2 := by
    rw [← inner_add_right, hw, inner_add_right, real_inner_self_eq_norm_sq, two_mul]
  have hd2 := dist_sq_eq (G.p w) (G.p (-w))
  rw [size_p, size_p, norm_neg] at hd2
  rw [m_sq, defect]
  linarith [G.pair_ge w u, G.pair_ge w v, sq_nonneg (dist (G.p w) (G.p (-w)) - 2*‖w‖)]

theorem mid_cost {k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) {w} (u v) (hw : u + v = w + w) :
    k * G.m w ^ 2 ≤ δ * ‖w‖ ^ 2 + (2 * k ^ 2 / δ) * (G.m u ^ 2 + G.m v ^ 2) := by
  refine (mul_le_mul_of_nonneg_left (G.mid_sq u v hw) hk).trans ?_
  field_simp
  linear_combination sq_nonneg (δ * ‖w‖ - k * (G.m u + G.m v))
    + sq_nonneg (k * (G.m u - G.m v))

theorem cmp (u v) :
    G.m u ^ 2 ≤ 8 * dist v u ^ 2 + 2 * G.m v ^ 2 := by
  have h := sq_le_sq' (abs_le.mp (G.lip v u)).1 (abs_le.mp (G.lip v u)).2
  linear_combination 2*h + sq_nonneg (G.m u - 2*G.m v)

/-! Average-cost estimate by repeated averaging of two independent copies. -/

def Claim (a b k : ℝ) : Prop :=
  ∀ {A : Data.{u}} (G : Grade A)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Std E] [Centered (gauss E)]
    {f : E → A.lane.U}, Pleasant f →
    let μ := gauss E
    let z := avg μ f
    let v := avg μ (fun x ↦ ‖f x‖ ^ 2)
    G.m z ^ 2 ≤ a * v + b * (v - ‖z‖ ^ 2) + k * avg μ (fun x ↦ G.m (f x) ^ 2)

theorem base {a : ℝ} (ha : 0 ≤ a) : Claim.{u} a 8 2 := by
  intro A G E _ _ _ _ _ _ _ f hf μ z v
  have hv : 0 ≤ v := avg_nonneg (by fun_prop) (fun _ ↦ sq_nonneg _)
  have h : G.m z ^ 2 ≤ avg μ (fun x ↦ 8 * dist (f x) z ^ 2 + 2 * G.m (f x) ^ 2) :=
    le_avg (by fun_prop) (fun x ↦ G.cmp z (f x))
  simp only [dist_eq_norm, norm_sub_sq_real, avg_pull] at h
  rw [show avg μ f = z from rfl, real_inner_self_eq_norm_sq] at h
  linear_combination h + mul_nonneg ha hv

theorem step {a b k δ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hδ : 0 < δ) (h : Claim.{u} a b k) :
    Claim.{u} (a + δ) (b / 2) (2 * (2 * k^2 / δ)) := by
  intro A G E _ _ _ _ _ _ _ f hf μ z v
  let w (x : E × E) := (2:ℝ)⁻¹ • (f x.1 + f x.2)
  let ν := gauss (E × E)
  have hw : Pleasant w := by unfold w; fun_prop
  have wz : avg ν w = z := by
    rw [gauss_fubini hw]
    simp only [w, avg_pull, z, μ]
    module
  have wv : avg ν (fun x ↦ ‖w x‖ ^ 2) = (v + ‖z‖ ^ 2) / 2 := by
    rw [gauss_fubini (by fun_prop)]
    simp only [w, norm_smul, mul_pow, norm_add_sq_real, avg_pull]
    rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (by positivity)]
    ring
  have vz : ‖z‖ ^ 2 ≤ v := norm_avg_sq_le hf
  have ih := h G hw
  dsimp only at ih
  rw [wz, wv] at ih
  have hc : avg ν (fun x ↦ k * G.m (w x) ^ 2) ≤
      avg ν (fun x ↦ δ * ‖w x‖ ^ 2 + (2 * k ^ 2 / δ) *
        (G.m (f x.1) ^ 2 + G.m (f x.2) ^ 2)) := by
    refine avg_mono (by fun_prop) (by fun_prop) fun x ↦ ?_
    exact G.mid_cost hk hδ _ _ (by unfold w; module)
  have haa :
      avg ν (fun x ↦ G.m (f x.1) ^ 2 + G.m (f x.2) ^ 2) =
      2 * avg μ (fun x ↦ G.m (f x) ^ 2) := by
    rw [gauss_fubini (by fun_prop)]
    simp only [avg_pull, two_mul, μ]
  rw [avg_const_mul, avg_add, avg_const_mul, wv, avg_const_mul, haa] at hc
  linear_combination ih + hc + (mul_le_mul_of_nonneg_left vz (add_nonneg ha hδ.le)) / 2

theorem iterative (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ k, 0 < k ∧ Claim.{u} a (8 / 2 ^ n) k := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, div_one]
    exact ⟨2, by norm_num, @base.{u} _ ha.le⟩
  | succ n ih =>
    obtain ⟨k, hk, h⟩ := ih (half_pos ha)
    have hs := @step _ _ _ _ (half_pos ha).le hk.le (half_pos ha) h
    rw [add_halves, show (8:ℝ) / 2 ^ n / 2 = 8 / 2 ^ (n+1) by rw [pow_succ]; field_simp] at hs
    exact ⟨_, by positivity, @hs⟩

theorem jensen {ε : ℝ} (hε : 0 < ε) :
    ∃ k, 0 < k ∧ Claim.{u} ε 0 k := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8/(ε/2)) (by norm_num : (1:ℝ) < 2)
  have hn' : 8 / 2 ^ n ≤ ε/2 :=
    (div_le_iff₀ (by positivity)).mpr
      ((div_lt_iff₀' (half_pos hε)).mp hn).le
  obtain ⟨k,hk,h⟩ := iterative.{u} n (half_pos hε)
  refine ⟨k,hk,?_⟩
  intro A G E _ _ _ _ _ _ _ f hf μ z v
  have hv : 0 ≤ v := avg_nonneg (by fun_prop) (fun _ ↦ sq_nonneg _)
  have ih := h G hf
  dsimp only at ih
  linear_combination ih + mul_le_mul_of_nonneg_right hn' hv +
    (8 / 2 ^ n) * (sq_nonneg ‖z‖)

/-! Sign coupling -/

open scoped Gauss.SignMetric

section

variable {r : ℕ}
local notation "H" => (Fin r → ℝ)
local notation "S" => (Fin r → ZMod 2)

def cond (z : S × S) (v : H × H) : H × H :=
  (signed z.1 v.1, signed z.2 v.2)

@[local fun_prop] theorem pleasant_cond (z : S × S) : Pleasant (cond z) := by
  unfold cond; fun_prop

theorem expect_cond {f : H × H → ℝ} (hf : Pleasant f) :
    𝔼 z : S × S, avg (gauss _) (fun v ↦ f (cond z v)) = avg (gauss _) f := by
  rw [← uniform_avg_real, uniform_prod, avg_prod (Pleasant.finite _), gauss_fubini hf,
    ← avg_signed_comp (by fun_prop)]
  apply avg_congr
  intro u
  simp_rw [gauss_fubini (hf.comp (pleasant_cond (u,_)))]
  rw [avg_comm (by unfold cond; fun_prop)]
  apply avg_congr
  intro x
  exact avg_signed_comp (f := fun y ↦ f (signed u x,y)) (by fun_prop)

end

attribute [local fun_prop] pleasant_cond

theorem avg_cond_slope (A : Data.{u}) (z : Signs (Fin A.r)) :
    avg (gauss _) (fun v ↦ A.lane.slope (cond z v)) =
      meanAbs ^ 2 • A.lane.sign z := by
  have hs : A.lane.sign z =
      A.lane.pack (A.lane.cBi (signVec z.1) (signVec z.2)) :=
    congrArg A.lane.pack (A.lane.center_raw (signVec z.1, signVec z.2))
  rw [gauss_fubini (by fun_prop), hs]
  change avg _ (fun x ↦ avg _ (fun y ↦
    A.lane.pack (A.lane.cBi (signed z.1 x) (signed z.2 y)))) = _
  simp only [avg_pull, avg_signed, map_smul, LinearMap.smul_apply, sq, mul_smul]

theorem sign_cost {ε k} (hε : 0 < ε) (h : Claim.{u} ε 0 k) :
    𝔼 z, (meanAbs ^ 2 * G.m (A.lane.sign z)) ^ 2 ≤
      ε + k * (2 * G.gap) := by
  calc
    _ ≤ 𝔼 z : Signs (Fin A.r),
        (ε * avg (gauss _) (fun v ↦ ‖A.lane.slope (cond z v)‖ ^ 2) +
          k * avg (gauss _) (fun v ↦ G.m (A.lane.slope (cond z v)) ^ 2)) := by
      refine Finset.expect_le_expect (fun z _ ↦ ?_)
      have hz := h G (f := fun v ↦ A.lane.slope (cond z v)) (by fun_prop)
      dsimp only at hz
      rwa [avg_cond_slope, G.smul (sq_nonneg _), zero_mul, add_zero] at hz
    _ ≤ _ := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
        expect_cond (f := fun v ↦ ‖A.lane.slope v‖ ^ 2) (by fun_prop),
        expect_cond (f := fun v ↦ G.m (A.lane.slope v) ^ 2) (by fun_prop)]
      simp_rw [m_sq]
      rw [avg_const_mul]
      apply add_le_add _ le_rfl
      exact mul_le_of_le_one_right hε.le G.valid.lane.avg_slope_sq

/-- A gap for signs implies a gap for Gaussians, uniformly. -/
public theorem transfer {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ, 0 < δ ∧ ∀ {A : Data.{u}} (G : Grade A),
      γ ≤ 𝔼 z, G.m (A.lane.sign z) → δ ≤ G.gap := by
  set r := meanAbs ^ 2 * γ
  have hr : 0 < r := mul_pos (pow_pos meanAbs_pos _) hγ
  have he := half_pos (pow_pos hr 2)
  obtain ⟨k,hk,h⟩ := jensen.{u} he
  refine ⟨(r ^ 2 / 2) / (2*k), by positivity, fun {A} G hG ↦ ?_⟩
  have hl : r ^ 2 ≤ 𝔼 z, (meanAbs ^ 2 * G.m (A.lane.sign z)) ^ 2 := by
    rw [← uniform_avg_real]
    refine le_trans ?_ (avg_sq_le (Pleasant.finite _))
    rw [uniform_avg_real, ← Finset.mul_expect]
    exact pow_le_pow_left₀ hr.le (mul_le_mul_of_nonneg_left hG (sq_nonneg _)) 2
  rw [div_le_iff₀ (by positivity)]
  linear_combination hl.trans (G.sign_cost he h)

end Grade
end OAI.NumberTheory.BSD.RADCOM.FrameBridge
