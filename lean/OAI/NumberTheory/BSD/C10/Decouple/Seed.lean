module
public import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Topology

namespace OAI.NumberTheory.BSD.C10.Decoupling

/-- Coefficient in front of the penalty tail. -/
def fee (d : ℕ) (A : ℝ) := 2 * Real.exp (d * A)

theorem one_le_fee (d : ℕ) {A : ℝ} (hA : 0 ≤ A) : 1 ≤ fee d A := by
  have := Real.one_le_exp (show 0 ≤ (d : ℝ)*A from mul_nonneg (Nat.cast_nonneg _) hA)
  unfold fee; cash

structure Seed where
  A : ℝ
  u : ℝ
  η : ℝ
  s : ℝ
  h : ℝ
  ε : ℝ
  A_pos : 0 < A
  u_nn : 0 ≤ u
  η_pos : 0 < η
  s_pos : 0 < s
  h_pos : 0 < h
  h_le : h ≤ 1
  h_small : 10 * h ≤ s * η
  ε_pos : 0 < ε
  ε_lt : ε < 1
  ε_small : ε ≤ η / 2
  s_small : u * s ≤ min 1 A

namespace Seed
variable (S : Seed)

/-- Distinguished pivot. Called the second (loss-reading) endpoint. -/
def right := 1 - S.ε

/-- First endpoint pivot. -/
def left (κ : ℝ) := S.right / κ

def δ := S.s * S.right

def long (n : ℕ) := 1 + S.A / n

def w (n : ℕ) := max ((n:ℝ) / S.δ) (S.A / S.δ)

def σ (a d : ℕ) (r : ℝ) := ((r + S.ε) / r) ^ (a * d)

theorem right_pos : 0 < S.right := sub_pos.mpr S.ε_lt

theorem right_add : S.right + S.ε = 1 := sub_add_cancel ..

theorem δ_pos : 0 < S.δ := mul_pos S.s_pos S.right_pos

theorem δ_le : S.δ ≤ S.s :=
  mul_le_of_le_one_right S.s_pos.le (sub_le_self 1 S.ε_pos.le)

theorem δ_div_right : S.δ / S.right = S.s :=
  mul_div_cancel_right₀ _ S.right_pos.ne'

theorem δ_div_left (κ : ℝ) : S.δ / S.left κ = κ * S.s := by
  rw [left, div_div_eq_mul_div, mul_comm S.δ, mul_div_assoc, δ_div_right]

theorem one_le_long (n : ℕ) : 1 ≤ S.long n :=
  le_add_of_nonneg_right (div_nonneg S.A_pos.le (Nat.cast_nonneg n))

theorem long_pos (n : ℕ) : 0 < S.long n := zero_lt_one.trans_le (S.one_le_long n)

theorem u_le_n {n : ℕ} (hn : 0 < n) : S.u ≤ n / S.δ := by
  rw [le_div_iff₀ S.δ_pos]
  calc
    _ ≤ S.u * S.s := mul_le_mul_of_nonneg_left S.δ_le S.u_nn
    _ ≤ 1 := le_trans S.s_small (min_le_left ..)
    _ ≤ _ := Nat.one_le_cast.mpr hn

theorem u_le_A : S.u ≤ S.A / S.δ := by
  rw [le_div_iff₀ S.δ_pos]
  calc
    _ ≤ S.u * S.s := mul_le_mul_of_nonneg_left S.δ_le S.u_nn
    _ ≤ _ := le_trans S.s_small (min_le_right ..)

theorem u_le_w (n : ℕ) : S.u ≤ S.w n := S.u_le_A.trans (le_max_right ..)

theorem one_le_σ (a d : ℕ) {r : ℝ} (hr : 0 < r) : 1 ≤ S.σ a d r :=
  one_le_pow₀ ((one_le_div hr).mpr (le_add_of_nonneg_right S.ε_pos.le))

/-- Seed suitable at an endpoint. -/
structure Ready (a d : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  slack : S.σ a d r ≤ 1 + S.h
  fits : a * (r + S.ε - 1) < S.A
  tiny : d * S.δ * S.u ≤ S.η / (2 * (1 + S.η))

end Seed

/-- Scalar buffer at contraction κ. -/
def High (a : ℕ) (κ A : ℝ) := a * (1 / κ) < A

theorem exists_high (a : ℕ) (κ : ℝ) : ∃ A, High a κ A := exists_gt _

namespace High

variable {a : ℕ} {κ A : ℝ}

theorem pos (hA : High a κ A) (hκ : 0 < κ) : 0 < A :=
  lt_of_le_of_lt
    (mul_nonneg (Nat.cast_nonneg a) (div_nonneg zero_le_one hκ.le)) hA

private theorem ready {d : ℕ} (S : Seed)
    (hA : High a κ S.A)
    (ht : d * S.s * S.u ≤ S.η / (2 * (1 + S.η)))
    (hp : (1 / S.right) ^ (a * d) ≤ 1 + S.h)
    (r : ℝ) (hr : S.right ≤ r) (hr' : r ≤ 1 / κ) : S.Ready a d r := by
  have rpos := S.right_pos.trans_le hr
  refine ⟨rpos, ?_, ?_, ?_⟩
  · refine le_trans ?_ hp
    apply pow_le_pow_left₀
    · exact div_nonneg (add_nonneg rpos.le S.ε_pos.le) rpos.le
    · rw [add_div, div_self rpos.ne']
      calc
        _ ≤ 1 + S.ε / S.right :=
          add_le_add le_rfl (div_le_div_of_nonneg_left S.ε_pos.le S.right_pos hr)
        _ = 1 / S.right := by rw [one_add_div S.right_pos.ne', S.right_add]
  · refine lt_of_le_of_lt ?_ hA
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg a)
    exact le_trans (sub_le_iff_le_add.mpr (add_le_add le_rfl S.ε_lt.le)) hr'
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left S.δ_le
      (Nat.cast_nonneg d)) S.u_nn).trans ht

private theorem slack (m : ℕ) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε ≤ η / 2 ∧ (1 / (1 - ε)) ^ m ≤ 1 + h := by
  have he : Tendsto (fun ε : ℝ => (1 / (1 - ε)) ^ m) (𝓝[>] 0) (𝓝 1) := by
    have ht : Tendsto (fun ε => ε) (𝓝[>] 0) (𝓝 (0 : ℝ)) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    simpa only [sub_zero, div_one, one_pow, Pi.div_apply] using
      (((tendsto_const_nhds (x := 1)).div (tendsto_const_nhds.sub ht)
        (show (1:ℝ) - 0 ≠ 0 by rw [sub_zero]; exact one_ne_zero)).pow m)
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  exact Eventually.and self_mem_nhdsWithin
    (Eventually.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))
      (Eventually.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (half_pos hη)))
        (he.eventually (ge_mem_nhds (lt_add_of_pos_right _ hh)))))

/-- For any lower scale u and tolerance η, all sufficiently small
shifts s have good parameters for **both** endpoints. -/
theorem seed (hA : High a κ A) (hκ : κ ∈ Ioo 0 1) (d : ℕ)
    {u η : ℝ} (hu : 0 ≤ u) (hη : 0 < η) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ S : Seed, S.s = s ∧ S.η = η ∧ S.u = u ∧ S.A = A ∧
      S.Ready a d (S.left κ) ∧ S.Ready a d S.right := by
  have hid : Tendsto (fun s => s) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₁ : Tendsto (fun s => u * s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := u)).mul hid
  have h₂ : Tendsto (fun s => d * s * u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds (x := (d:ℝ))).mul hid).mul
      (tendsto_const_nhds (x := u))
  have hpos := hA.pos hκ.1
  have ht : 0 < η / (2 * (1 + η)) :=
    div_pos hη (mul_pos zero_lt_two (add_pos zero_lt_one hη))
  filter_upwards [self_mem_nhdsWithin, h₁.eventually (ge_mem_nhds (lt_min zero_lt_one hpos)),
    h₂.eventually (ge_mem_nhds ht)] with s hs hs₁ hs₂
  let h := min 1 (s * η / 10)
  have hh : 0 < h := lt_min zero_lt_one (div_pos (mul_pos hs hη) (by cash only))
  have hh' : 10 * h ≤ s * η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by cash only)).mp (min_le_right ..)
  obtain ⟨ε,hε,hε',hε'',hp⟩ := slack (a*d) hh hη
  let S : Seed := ⟨A, u, η, s, h, ε, hpos, hu, hη, hs, hh, min_le_left .., hh', hε, hε', hε'', hs₁⟩
  have r₁ : S.right ≤ S.left κ := le_div_self S.right_pos.le hκ.1 hκ.2.le
  have r₂ : S.left κ ≤ 1 / κ :=
    div_le_div_of_nonneg_right (sub_le_self 1 S.ε_pos.le) hκ.1.le
  exact ⟨S, rfl, rfl, rfl, rfl,
    ready S hA hs₂ hp _ r₁ r₂, ready S hA hs₂ hp _ le_rfl (r₁.trans r₂)⟩

end High

namespace Seed

/-- Price of a template (`g u` sum of finite-penalty costs). -/
def price (S : Seed) (d n : ℕ) (g : ℝ → ℝ) :=
  (1 + S.η) * g S.u + fee d S.A * (g (S.w n) - g S.u)

/-- Loss estimates for a single test template, at the right endpoint. -/
structure Cost (S : Seed) (d n : ℕ) (g : ℝ → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  low : S.s * ((1 - S.η) * g S.u) ≤ L
  high : L ≤ S.s * S.price d n g

namespace Ready
variable {S : Seed} {a d : ℕ}

private theorem slack_facts (η z : ℝ) (he : 0 < η)
    (hz : z ≤ η / (2 * (1 + η))) :
    z ≤ η / 2 ∧ 0 < 1 - z ∧ 1 ≤ (1 - z) * (1 + η) ∧ 1 ≤ (1 - z) * 2 := by
  have hn := (le_div_iff₀ (mul_pos zero_lt_two (add_pos zero_lt_one he))).mp hz
  refine ⟨?_,?_,?_,?_⟩ <;> cash only [he, hn]

private theorem low_coeff {Z η ε : ℝ} (hη : 0 ≤ η)
    (he : ε ≤ η / 2) (hz : 0 ≤ Z) (hZ : Z ≤ η / 2) :
    (1 + Z) * (1 - η) ≤ 1 - ε := by cash

private theorem high_coeff {z η G tail : ℝ}
    (h₁ : 1 ≤ (1 - z) * (1 + η)) (h₂ : 1 ≤ (1 - z) * 2)
    (hG : 0 ≤ G) (ht : 0 ≤ tail) :
    G + tail ≤ (1 - z) * ((1 + η) * G + 2 * tail) := by
  rw [mul_add, ← mul_assoc, ← mul_assoc _ 2]
  exact add_le_add (le_mul_of_one_le_left hG h₁) (le_mul_of_one_le_left ht h₂)

/-- Use the bounds from accumulated restrictions. Here `tail` denotes
the penalty sum at the pair of upper scales. -/
theorem cost (h : S.Ready a d S.right) {n : ℕ}
    {g : ℝ → ℝ} {tail L : ℝ}
    (h₀ : 0 ≤ g S.u) (ht₀ : g S.u ≤ g (S.w n)) (ht : tail ≤ g (S.w n))
    (hn : 0 ≤ L)
    (hl : S.δ * g S.u - d * S.δ * S.u * L ≤ L)
    (hr : L ≤ S.δ * (g S.u + Real.exp (d*S.A) * (tail - g S.u)) + d * S.δ * S.u * L) :
    S.Cost d n g L := by
  let z := d * S.δ * S.u
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg (Nat.cast_nonneg d) S.δ_pos.le) S.u_nn
  obtain ⟨hhalf,hsub,h₁,h₂⟩ := slack_facts S.η z S.η_pos h.tiny
  refine ⟨hn, ?_, ?_⟩
  · refine le_of_mul_le_mul_left ?_ (add_pos_of_pos_of_nonneg zero_lt_one hz)
    rw [mul_left_comm, ← mul_assoc _ _ (g S.u), ← mul_assoc _ _ (g S.u)]
    have hh : S.s * ((1 + z) * (1 - S.η)) ≤ S.δ :=
      mul_le_mul_of_nonneg_left (low_coeff S.η_pos.le S.ε_small hz hhalf) S.s_pos.le
    rw [add_mul _ _ L, one_mul]
    exact (mul_le_mul_of_nonneg_right hh h₀).trans (sub_le_iff_le_add.mp hl)
  · refine le_of_mul_le_mul_left ?_ hsub
    rw [sub_mul, one_mul, mul_left_comm _ S.s]
    let C := Real.exp (d*S.A)
    have hc : 0 ≤ C := (Real.exp_pos _).le
    have ht' := mul_nonneg hc (sub_nonneg.mpr ht₀)
    calc
      _ ≤ S.δ * (g S.u + C * (tail - g S.u)) := sub_le_iff_le_add.mpr hr
      _ ≤ S.δ * (g S.u + C * (g (S.w n) - g S.u)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub ht le_rfl) hc)) S.δ_pos.le
      _ ≤ _ := by
        apply mul_le_mul S.δ_le _ (add_nonneg h₀ ht') S.s_pos.le
        unfold price fee
        rw [mul_assoc 2]
        exact high_coeff h₁ h₂ h₀ ht'

end Ready
end Seed

variable {T : Type*} [Preorder T] [OrderTop T]

/-- Situation for rank comparisons at a single endpoint.

* `E` coefficient size.
* `ρ ρ'` original rank and its shifted value.
* `f` pulled-back rank before permanent installation.
* `p` further pullback to after installation.
* `t` transported to joint test (= shifted rank times `z`).
* `J` recovered rank after reprojecting.

All normalized.
-/
structure Comparison (S : Seed) (E σ z : ℝ) (ρ ρ' f p t J : T → ℝ) : Prop where
  E_nn : 0 ≤ E
  ρ_le : ∀ V, ρ V ≤ E
  ρ'_nn : ∀ V, 0 ≤ ρ' V
  ρ'_mono : Monotone ρ'
  ρ'_top : ρ' ⊤ = E
  σ_ok : σ ∈ Icc 1 (1 + S.h)
  z_low : 1 - S.h ≤ z
  t_eq : ∀ V, t V = z * ρ' V
  f_nn : ∀ V, 0 ≤ f V
  f_upper : ∀ V, f V ≤ ρ V + S.h * E
  tp : ∀ V, t V ≤ p V
  p_upper : ∀ V, p V ≤ σ * f V + S.h * E
  p_sub : ∀ {U V}, U ≤ V → p V - p U ≤ σ * (f V - f U)
  J_upper : ∀ V, J V - ρ' V ≤ p V - t V
  J_lower : ∀ V, p V ≤ J V + S.h * E

namespace Comparison
variable {S : Seed} {E σ z : ℝ} {ρ ρ' f p t J : T → ℝ}
  (c : Comparison S E σ z ρ ρ' f p t J)
include c

private theorem σf (V : T) : σ * f V ≤ f V + 2 * (S.h * E) := by
  have he : f V ≤ E + E :=
    (c.f_upper V).trans (add_le_add (c.ρ_le V)
      (mul_le_of_le_one_left c.E_nn S.h_le))
  have h₁ := mul_le_mul_of_nonneg_right c.σ_ok.2 (c.f_nn V)
  have h₂ := mul_le_mul_of_nonneg_left he S.h_pos.le
  cash only [h₁, h₂]

private theorem pf (V : T) : p V ≤ f V + 3 * (S.h * E) := by
  cash only [c.p_upper V, c.σf V]

private theorem pf_sub {U V : T} (h : U ≤ V) :
    p V - p U ≤ f V - f U + 2 * (S.h * E) := by
  cash only [c.p_sub h, c.σf V,
    show f U ≤ σ * f U from le_mul_of_one_le_left (c.f_nn U) c.σ_ok.1]

private theorem ρ'_le (V : T) : ρ' V ≤ E :=
  (c.ρ'_mono le_top).trans c.ρ'_top.le

private theorem z_scale {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ E) :
    x ≤ z * x + S.h * E := by
  cash only [mul_le_mul_of_nonneg_right c.z_low hx,
    mul_le_mul_of_nonneg_left hx' S.h_pos.le]

private theorem ρ't (V : T) : ρ' V ≤ t V + S.h * E := by
  rw [c.t_eq]
  exact c.z_scale (c.ρ'_nn V) (c.ρ'_le V)

private theorem ρ't_sub {U V : T} (h : U ≤ V) : ρ' V - ρ' U ≤ t V - t U + S.h * E := by
  rw [c.t_eq, c.t_eq, ← mul_sub]
  exact c.z_scale (sub_nonneg.mpr (c.ρ'_mono h))
    ((sub_le_self _ (c.ρ'_nn _)).trans (c.ρ'_le _))

private theorem fp (V : T) : f V ≤ p V + 4 * (S.h * E) := by
  cash only [c.pf_sub (show V ≤ ⊤ from le_top), c.f_upper ⊤,
    c.ρ_le ⊤, c.tp ⊤, c.ρ't ⊤, c.ρ'_top]

private theorem error₄ : 4 * (S.h * E) ≤ S.s * S.η * E := by
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ c.E_nn
  exact (mul_le_mul_of_nonneg_right (by cash only) S.h_pos.le).trans S.h_small

private theorem error₅ : 5 * (S.h * E) ≤ S.s * S.η * E := by
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ c.E_nn
  exact (mul_le_mul_of_nonneg_right (by cash only) S.h_pos.le).trans S.h_small

theorem upper (V : T) : J V ≤ ρ V + S.s * S.η * E := by
  cash only [c.J_upper V, c.ρ't V, c.pf V, c.f_upper V, c.error₅]

variable {V K : T} {d n : ℕ} {g : ℝ → ℝ}

theorem lower (h : S.Cost d n g (ρ V - f V)) :
    ρ V - S.s * S.price d n g - S.s * S.η * E ≤ J V := by
  cash only [c.J_lower V, c.fp V, c.error₅, h.high]

theorem slope_le (h : S.Cost d n g (ρ V - f V)) :
    (ρ' V - ρ V) / S.s ≤ -((1 - S.η) * g S.u) + S.η * E := by
  apply (div_le_iff₀ S.s_pos).mpr
  cash only [c.ρ't V, c.tp V, c.pf V, c.error₄, h.low]

theorem slope_ge
    (h : S.Cost d n g (ρ K - f K)) (hKV : K ≤ V) (hV : ρ' V = ρ V)
    (hexcess : t V - t K ≤ p V - p K + S.h * E) :
    - S.price d n g - S.η * E ≤ (ρ' K - ρ K) / S.s := by
  apply (le_div_iff₀ S.s_pos).mpr
  cash only [c.ρ't_sub hKV, hexcess, c.pf_sub hKV, c.f_upper V,
    c.error₅, hV, h.high]

end Comparison

/-!
### Squeezing pointwise derivatives

`Upper` and `Lower` express the estimates after division,
for a function `q` (the slope) and `g` (the sum of cap costs).
-/

def Upper (E : ℝ) (g q : ℝ → ℝ) : Prop :=
  ∀ u, 0 ≤ u → ∀ η, 0 < η →
    ∀ᶠ s in 𝓝[>] (0 : ℝ), q s ≤ -((1 - η) * g u) + η * E

def Lower (E : ℝ) (g q : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ u, 0 ≤ u → ∀ η, 0 < η →
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ w ≥ u,
      -((1 + η) * g u + C * (g w - g u)) - η * E ≤ q s

variable {E : ℝ} {g q : ℝ → ℝ}

theorem Upper.bounded (h : Upper E g q) {b : ℝ}
    (hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), b ≤ q s) :
    ∃ M, ∀ u, 0 ≤ u → g u ≤ M := by
  refine ⟨E - 2 * b, fun u hu => ?_⟩
  obtain ⟨_, hs, h'⟩ := (hb.and (h _ hu _ (half_pos zero_lt_one))).exists
  cash only [hs, h']

theorem Upper.eventually_lt (h : Upper E g q) {b : ℝ}
    (hg : Tendsto g atTop (𝓝 (-b))) {c : ℝ} (hc : b < c) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), q s < c := by
  obtain ⟨u, hu, huc⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hg.eventually (lt_mem_nhds (neg_lt_neg hc)))).exists
  have ht : Tendsto (fun η => η) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun η => -((1 - η) * g u) + η * E) (𝓝[>] 0) (𝓝 (-g u)) := by
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using
      (((tendsto_const_nhds (x := 1)).sub ht).mul
        (tendsto_const_nhds (x := g u))).neg.add (ht.mul (tendsto_const_nhds (x := E)))
  obtain ⟨η, hη, hηc⟩ := (eventually_mem_nhdsWithin.and
    (hl.eventually (gt_mem_nhds (neg_lt.mp huc)))).exists
  exact (h u hu η hη).mono fun s hs => hs.trans_lt hηc

theorem Lower.eventually_gt (h : Lower E g q) {b : ℝ}
    (hg : Tendsto g atTop (𝓝 (-b))) {c : ℝ} (hc : c < b) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), c < q s := by
  obtain ⟨C, h⟩ := h
  have ht : Tendsto (fun η => η) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun η => -((1 + η) * -b) - η * E) (𝓝[>] 0) (𝓝 b) := by
    simpa only [add_zero, one_mul, neg_neg, zero_mul, sub_zero] using
      (((tendsto_const_nhds (x := 1)).add ht).mul
        (tendsto_const_nhds (x := -b))).neg.sub (ht.mul (tendsto_const_nhds (x := E)))
  obtain ⟨η, hη, hηc⟩ := (eventually_mem_nhdsWithin.and
    (hl.eventually (lt_mem_nhds hc))).exists
  have hul : Tendsto (fun uw : ℝ × ℝ =>
      -((1 + η) * g uw.1 + C * (g uw.2 - g uw.1)) - η * E) (atTop ×ˢ atTop)
      (𝓝 (-((1 + η) * -b) - η * E)) := by
    simpa only [Function.comp_def, sub_self, mul_zero, add_zero] using
      (((hg.comp tendsto_fst).const_mul (1+η)).add
        (((hg.comp tendsto_snd).sub (hg.comp tendsto_fst)).const_mul C)).neg.sub_const (η*E)
  have huv := hul.eventually (lt_mem_nhds hηc)
  rw [prod_atTop_atTop_eq] at huv
  obtain ⟨⟨i,j⟩, huv⟩ := eventually_atTop.1 huv
  let u := max 0 (max i j)
  refine (h u (le_max_left ..) η hη).mono ?_
  rintro s ⟨w, hw, hs⟩
  exact lt_of_lt_of_le
    (huv (u,w) ⟨le_max_of_le_right (le_max_left ..),
      le_trans (le_max_of_le_right (le_max_right ..)) hw⟩)
    hs

theorem Lower.limit (h : Lower E g q) (h' : Upper E g q) {b : ℝ}
    (hg : Tendsto g atTop (𝓝 (-b))) :
    Tendsto q (𝓝[>] 0) (𝓝 b) :=
  tendsto_order.2 ⟨fun _ => h.eventually_gt hg, fun _ => h'.eventually_lt hg⟩

end OAI.NumberTheory.BSD.C10.Decoupling
