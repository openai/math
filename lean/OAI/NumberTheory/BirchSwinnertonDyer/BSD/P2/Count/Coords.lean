module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountDefs

/-!
# Admissible coordinates at a scale
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter Topology
namespace Count

variable {σ : Scale}

theorem Scale.k_real (σ : Scale) : Tendsto (fun n => (σ.k n : ℝ)) σ.f atTop :=
  tendsto_natCast_atTop_atTop.comp σ.k_top

/-- Admissible coordinates: the count times k is O(s). -/
structure Coords (σ : Scale) extends Index where
  fits : toIndex.Fits σ

namespace Coords

instance : CoeFun (Coords σ) (fun _ => ℕ → Type) := ⟨fun c => c.val⟩

def volume (c : Coords σ) : ℝ := c.toIndex.volume σ

theorem tendsto (c : Coords σ) :
    Tendsto (fun n => (σ.k n : ℝ) * c.card n / σ.s n) σ.f (𝓝 c.volume) := c.fits

theorem volume_nonneg (c : Coords σ) : 0 ≤ c.volume :=
  ge_of_tendsto' c.tendsto fun n => by have := σ.s_pos n; positivity

theorem volume_eq (c : Coords σ) {x : ℝ}
    (h : Tendsto (fun n => (σ.k n : ℝ) * c.card n / σ.s n) σ.f (𝓝 x)) :
    c.volume = x := tendsto_nhds_unique c.tendsto h

theorem small (c : Coords σ) :
    Tendsto (fun n => (c.card n : ℝ) / σ.s n) σ.f (𝓝 0) := by
  apply (c.tendsto.div_atTop σ.k_real).congr
  intro n
  have := σ.k_pos n
  rw [div_right_comm, mul_div_cancel_left₀ _ (by positivity)]

end Coords

namespace Index

variable {I : Index}

theorem fits_of_tendsto {x : ℝ}
    (h : Tendsto (fun n => (σ.k n : ℝ) * I.card n / σ.s n) σ.f (𝓝 x)) : I.Fits σ :=
  by simpa only [Fits, volume, h.limUnder_eq]

theorem fits_of_bounded {B : ℝ}
    (h : ∀ᶠ n in σ.f, (σ.k n : ℝ) * I.card n / σ.s n ≤ B) : I.Fits σ := by
  let f (n : ℕ) := (σ.k n : ℝ) * I.card n / σ.s n
  have : Set.Icc 0 B ∈ (σ.u.map f).toFilter :=
    h.mono fun n hn => ⟨by have := σ.s_pos n; positivity, hn⟩
  obtain ⟨x,-,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (σ.u.map f) (le_principal_iff.mpr this)
  exact fits_of_tendsto hx

theorem fits_of_le (c : Coords σ) (h : I.card ≤ᶠ[σ.f] c.card) : I.Fits σ := by
  apply fits_of_bounded (B := c.volume+1)
  filter_upwards [h, c.tendsto.eventually_le_const (show c.volume < c.volume+1 by simp)]
    with n hn hn'
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hn) (by positivity)) (σ.s_pos n).le) hn'

end Index

namespace Scale

variable (σ : Scale)

/-- Radius at a given log-scale. -/
def rad (n : ℕ) (h : ℝ) : ℝ := Real.exp ((σ.k n : ℝ) * h)

@[simp] theorem rad_zero (n) : σ.rad n 0 = 1 := by simp [rad]
theorem rad_add (n) (x y) : σ.rad n (x+y) = σ.rad n x * σ.rad n y := by
  simp only [rad,mul_add,Real.exp_add]
theorem rad_neg (n) (x) : σ.rad n (-x) = (σ.rad n x)⁻¹ := by simp [rad,Real.exp_neg]
theorem rad_pos (n) (x) : 0 < σ.rad n x := Real.exp_pos _
theorem rad_mono (n) : Monotone (σ.rad n) :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
theorem rad_top {x} (hx : 0 < x) : Tendsto (fun n => σ.rad n x) σ.f atTop :=
  Real.tendsto_exp_atTop.comp (σ.k_real.atTop_mul_const' hx)
theorem le_rad {x} (hx : 0 < x) (C : ℝ) : ∀ᶠ n in σ.f, C ≤ σ.rad n x :=
  σ.rad_top hx |>.eventually (eventually_ge_atTop C)
theorem mul_rad_le {x y} (h : x < y) (C : ℝ) :
    ∀ᶠ n in σ.f, C * σ.rad n x ≤ σ.rad n y := by
  filter_upwards [σ.le_rad (sub_pos.mpr h) C] with n hn
  exact (mul_le_mul_of_nonneg_right hn (σ.rad_pos n x).le).trans (by
    rw [← rad_add, sub_add_cancel])

end Scale

/-- Slow growth of a cardinality or bound. -/
def Slow (σ : Scale) (m : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in σ.f, (m n : ℝ) ≤ σ.rad n ε

namespace Slow

variable {a b : ℕ → ℕ}

theorem const (σ : Scale) (c : ℕ) : Slow σ (fun _ => c) :=
  fun _ h => σ.le_rad h _

theorem mono (h : Slow σ b) (h' : a ≤ᶠ[σ.f] b) : Slow σ a :=
  fun ε hε => ((h ε hε).and h').mono fun _ ⟨h1,h2⟩ => (Nat.cast_le.mpr h2).trans h1

theorem mul (ha : Slow σ a) (hb : Slow σ b) : Slow σ (fun n => a n * b n) := by
  intro ε hε
  filter_upwards [ha _ (half_pos hε), hb _ (half_pos hε)] with n ha' hb'
  rw [Nat.cast_mul]
  exact (mul_le_mul ha' hb' (Nat.cast_nonneg _) (σ.rad_pos ..).le).trans (by
    rw [← Scale.rad_add, add_halves])

theorem add (ha : Slow σ a) (hb : Slow σ b) : Slow σ (fun n => a n + b n) := by
  intro ε hε
  filter_upwards [ha _ (half_pos hε), hb _ (half_pos hε),
    σ.mul_rad_le (half_lt_self hε) 2] with n ha' hb' hn
  rw [Nat.cast_add]
  exact (add_le_add ha' hb').trans (by rwa [← two_mul])

theorem iff_tendsto :
    Slow σ a ↔ Tendsto (fun n => Real.log (a n) / σ.k n) σ.f (𝓝 0) := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h _ (half_pos hε)] with n hn
    rcases (a n).eq_zero_or_pos with hz | hp
    · simpa [hz]
    have hk : 0 < (σ.k n : ℝ) := by exact_mod_cast σ.k_pos n
    rw [Real.dist_0_eq_abs, abs_of_nonneg (div_nonneg
      (Real.log_nonneg (by exact_mod_cast hp)) hk.le)]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    rw [div_le_iff₀ hk, mul_comm, Real.log_le_iff_le_exp (by positivity)]
    exact hn
  · intro h ε hε
    filter_upwards [h.eventually_le_const hε] with n hn
    rcases (a n).eq_zero_or_pos with hz | hp
    · simpa [hz] using (σ.rad_pos n ε).le
    rwa [div_le_iff₀ (by exact_mod_cast σ.k_pos n), mul_comm,
      Real.log_le_iff_le_exp (by positivity)] at hn

end Slow

theorem Scale.slow_k (σ : Scale) : Slow σ σ.k :=
  Slow.iff_tendsto.mpr (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp σ.k_real)

theorem Coords.slow (c : Coords σ) : Slow σ c.card := by
  intro ε hε
  filter_upwards [c.small.eventually_le_const zero_lt_one, σ.slow.eventually_le_const hε]
    with n hn hn'
  rw [div_le_one (σ.s_pos n)] at hn
  rw [div_le_iff₀ (by exact_mod_cast σ.k_pos n), mul_comm,
    Real.log_le_iff_le_exp (σ.s_pos n)] at hn'
  exact hn.trans hn'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
