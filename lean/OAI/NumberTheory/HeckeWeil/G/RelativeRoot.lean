module
public import OAI.NumberTheory.HeckeWeil.G.Refraction
public import OAI.NumberTheory.HeckeWeil.G.TinyCLT
public import OAI.NumberTheory.HeckeWeil.G.ReplicationCLT
public import OAI.NumberTheory.HeckeWeil.G.Relative
public import OAI.NumberTheory.HeckeWeil.G.WebConvolution

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR MeasureTheory Web Third

lemma gauss_neg (s : ℝ) : (gauss s).map (-·) = gauss s := by
  simpa [gauss] using gauss_scale s (-1)

lemma both_scale {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    both (gauss s) (s * t) = s * both (gauss 1) t := by
  rw [both, both, gauss_neg, gauss_neg]
  rcases hs.eq_or_lt with rfl | hs
  · simp [gauss_zero, strike]
  have h : (gauss 1).map (s * ·) = gauss s := by rw [gauss_scale, mul_one]
  rw [← h, strike_scale hs, mul_div_cancel_left₀ _ hs.ne', mul_add]

lemma both_displ {X : Type*} [WBT X] [LawTheory X] (x y : X) (t : ℝ) :
    both (displ x y) t = call x y t + call y x t := by
  rw [both, displ_rev, displ_call, displ_call]

/-- Use the triangle inequality through the origin, splitting
strike `t` in proportion to the Gaussian scales. -/
lemma Normal.both_le {X : Type*} [WBT X] [LawTheory X] [StrikeAPI] {x y : X}
    (hx : Normal x) (hy : Normal y) (t : ℝ) :
    both (displ x y) t ≤ both (gauss (size x + size y)) t := by
  rcases (add_nonneg (size_nonneg x) (size_nonneg y)).eq_or_lt with e | p
  · obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (size_nonneg _) (size_nonneg _)).mp e.symm
    rw [a, zero_add, ← hy.displ_eq, size_eq_zero.mp a]
  obtain ⟨z, rfl⟩ : ∃ z, t = (size x + size y) * z :=
    ⟨_, (mul_div_cancel₀ t p.ne').symm⟩
  rw [both_scale p.le, add_mul _ _ (both _ _),
    ← both_scale (size_nonneg x), ← both_scale (size_nonneg y),
    ← hx.displ_eq, ← hy.displ_eq, both_displ, both_displ, both_displ, add_mul]
  have h := call_triangle y 0 x (size y * z) (size x * z)
  rw [add_comm (size y * z)] at h
  exact (add_le_add (call_triangle ..) h).trans_eq (by ring)

variable {F : Frame} {W : Web F} [Lat W] {A : F}

variable [AllTight W] [TrivialCenter W] [ProductDisplAPI.{1}]

variable [DisplAPI.{1}]

lemma charFun_pair_pow (x y : W A) (n : ℕ) (t : ℝ) :
    charFun (displ (powPt x n) (powPt y n)) t = charFun (displ x y) t ^ n := by
  induction n with
  | zero => simp [displ_self, Lat.rate_one]
  | succ n ih =>
    rw [powPt_succ, powPt_succ, displ_ten_pair, charFun_conv, ih, pow_succ']

variable [StrikeAPI]

lemma relative_of_roots {x y : W A}
    (h : ∀ n : ℕ, 0 < n → ∃ (B : F) (g : powReg B n ⟶ᵍ A) (u v : W B),
      Center u ∧ Center v ∧
      (∀ t, both (displ u v) t ≤ both (gauss (size u + size v)) t) ∧
      g ▷ᵍ powPt u n = x ∧ g ▷ᵍ powPt v n = y) :
    RelativeGaussian x y := by
  suffices e : displ x y = gauss (dist x y) by
    intro t
    rw [← displ_call, e]; rfl
  apply of_roots (C := size x + size y)
  intro n hn
  obtain ⟨B, g, u, v, hu, hv, b, rfl, rfl⟩ := h n hn
  exact ⟨{
    μ := displ u v
    prob := displ_prob ..
    mean_int := displ_int ..
    mean := by rw [displ_mean, hv.len_zero, hu.len_zero, sub_zero]
    var_int := displ_sq ..
    var := by rw [displ_area, area_bt, dist_act, hu.dist_sq_pow hv]
    both_le := fun t _ => by
      rw [size_act, size_act, hu.size_pow, hv.size_pow, ← mul_add,
        inv_mul_cancel_left₀ (by positivity : √(n : ℝ) ≠ 0)]
      exact b t
    pow := fun t => by rw [act_displ, charFun_pair_pow]
  }⟩

namespace Upgrade

variable {P : Type} {ν : P → ℝ} {T : Stage ν} (U : Upgrade T)
variable {A₀ : T.F} {x y : U.T.X (U.step.r A₀)}

lemma relative (hx : x ∈ U.X.set A₀) (hy : y ∈ U.X.set A₀) :
    RelativeGaussian x y := by
  apply relative_of_roots
  intro n hn
  obtain ⟨_, g, h⟩ := U.refine_all A₀ n hn
  obtain ⟨_, c, p, e⟩ := h x hx
  obtain ⟨_, d, q, f⟩ := h y hy
  exact ⟨_, g, _, _, c, d, p.both_le q, e, f⟩

lemma eval_relative (D : Refraction U.T) (v ω)
    (hx : x ∈ U.X.set A₀) (hy : y ∈ U.X.set A₀) :
    RelativeGaussian (D.R v ω x) (D.R v ω y) := by
  apply relative_of_roots
  intro n hn
  obtain ⟨B, g, h⟩ := U.refine_all A₀ n hn
  obtain ⟨a, c, p, rfl⟩ := h x hx
  obtain ⟨b, d, q, rfl⟩ := h y hy
  have rpow (z : U.T.X B) (k : ℕ) :
      D.R v ω (powPt z k) = powPt (D.R v ω z) k := by
    induction k with
    | zero => exact (D.solar ..).zero
    | succ k ih => rw [powPt_succ, powPt_succ, D.R_ten, ih]
  refine ⟨B, g, D.R v ω a, D.R v ω b, by rw [center_iff_len, (D.solar ..).len, c.len_zero],
    by rw [center_iff_len, (D.solar ..).len, d.len_zero], ?_, ?_, ?_⟩
  · intro t
    rw [(D.solar ..).size, (D.solar ..).size]
    refine le_trans ?_ (p.both_le q t)
    rw [both_displ, both_displ]
    exact add_le_add ((D.solar ..).call_le ..) ((D.solar ..).call_le ..)
  · rw [D.R_act, rpow]
  · rw [D.R_act, rpow]

end Upgrade

end OAI.NumberTheory.HeckeWeil.G
