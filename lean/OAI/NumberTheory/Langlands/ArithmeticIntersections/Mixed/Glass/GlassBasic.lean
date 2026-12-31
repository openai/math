module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass
public import OAI.NumberTheory.Langlands.Profile.Step
public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.RectangularProfile

/-!
# Reading operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Glass

open Multiplicative

variable (g : Glass)

theorem age_coe : (g.age : ℝ) = g.a := rfl

theorem mul_exp_shift : g.a * Real.exp g.shift = g.d := by
  rw [shift, Real.exp_sub, Real.exp_log g.depth_pos, Real.exp_log g.age_pos]
  exact mul_div_cancel₀ _ g.age_pos.ne'

theorem shift_zoom (c) : (zoom c).shift = c := by simp [zoom, shift]

theorem shift_scale (c) : (scale c).shift = -Real.log c := by simp [scale, shift]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (f h : Profile G)

theorem read_apply (x k) :
    g.read f (ofAdd x,k) = g.a * f (ofAdd (x - g.shift), k) := by
  simp [read, age_coe, sub_eq_neg_add]

theorem read_add : g.read (f + h) = g.read f + g.read h := by
  ext
  simp [read,mul_add]

theorem read_sup : g.read (f ⊔ h) = g.read f ⊔ g.read h := by
  ext
  simp [read]
  exact mul_max_of_nonneg _ _ g.age.2

theorem read_step {f : Profile G} (hf : f.Step) : (g.read f).Step :=
  (hf.left _).smul _

theorem mass_read [CompactSpace G] : (g.read f).mass = g.a * f.mass := by
  rw [read, Profile.mass_smul, age_coe]
  congr 1
  exact MeasureTheory.integral_mul_left_eq_self _ _

variable [CompactSpace G]

open _root_.MeasureTheory

theorem moment_read : (g.read f).moment = g.d * f.moment := by
  let b : TimeGroup G := (ofAdd g.shift,1)
  rw [Profile.moment, Profile.moment, ← integral_mul_left_eq_self _ b,
      ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have ha : g.read f (b*z) = g.a * f z := by
    rw [read, Profile.smul_apply, Profile.left_apply, age_coe]
    change _ * f (b⁻¹*(b*z)) = _
    rw [inv_mul_cancel_left]
  rw [ha, Prod.fst_mul, toAdd_mul, Real.exp_add]
  change (Real.exp g.shift * _) * _ = _
  rw [← g.mul_exp_shift]
  ring

theorem read_bar (x y : ℝ) {S : Set G} (hS : MeasurableSet S) (c) :
    g.read (Profile.bar x y hS c) = Profile.bar (x+g.shift) (y+g.shift) hS (g.a*c) := by
  classical
  ext ⟨t,k⟩
  obtain ⟨u,htu⟩ : ∃ r, t = ofAdd r := ⟨_,rfl⟩
  rw [htu, read_apply, Profile.coe_bar, Profile.coe_bar]
  simp [Set.indicator, TimeGroup.rect, lt_sub_iff_add_lt]
  split
  · rw [mul_max_of_nonneg _ _ g.age_pos.le, mul_zero]
  · rfl

theorem read_band [DiscreteMeasurableSpace G] (x ℓ : ℝ) (S : Set G) (c) :
    g.read (Profile.colored x (x+ℓ) S c) =
      Profile.colored (x+g.shift) (x+g.shift+ℓ) S (g.a*c) := by
  unfold Profile.colored
  rw [read_bar, add_right_comm x]

end Glass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
