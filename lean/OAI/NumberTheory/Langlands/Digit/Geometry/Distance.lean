module

public import OAI.NumberTheory.Langlands.Digit.Geometry.Gap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The squared displacement formula
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.Geometry

open MeasureTheory Set

variable {X : Type} (g : Geometry X)

lemma dSq_comm (x y : X) : g.dSq x y = g.dSq y x := by
  unfold dSq
  simp_rw [add_comm]

variable [Lattice X] [g.Laws] {x y : X}

/-- Integrability uses just bounded support on a half-line. -/
lemma integrableOn_gap_delta (hx : g.valid x) (hy : g.valid y) (s : ℝ) :
    IntegrableOn (fun t => g.gap (g.delta t x) y) (Ioi s) := by
  obtain ⟨a,b,_,wx,wy⟩ := g.exists_window_pair hx hy
  let c := max s (b-a)
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_left s (b-a))]
  apply IntegrableOn.union (g.continuous_gap_delta hx hy).integrableOn_Ioc
  refine (integrableOn_zero (s := Ioi c)).congr_fun (fun t ht => ?_) measurableSet_Ioi
  exact (wx.gap_delta_zero wy ((le_max_right s (b-a)).trans (le_of_lt ht))).symm

lemma dSq_nonneg (hx : g.valid x) (hy : g.valid y) : 0 ≤ g.dSq x y :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ =>
    add_nonneg (g.gap_nonneg (g.valid_delta _ hx) hy) (g.gap_nonneg (g.valid_delta _ hy) hx))

lemma dSq_split (hx : g.valid x) (hy : g.valid y) :
    g.dSq x y = 2 * ((∫ t in Ioi (0:ℝ), g.gap (g.delta t x) y) +
                     ∫ t in Ioi (0:ℝ), g.gap (g.delta t y) x) := by
  rw [dSq, integral_add (g.integrableOn_gap_delta hx hy _) (g.integrableOn_gap_delta hy hx _)]

lemma dSq_eq_interval {H : ℝ} (hx : g.valid x) (hy : g.valid y)
    (h : ∀ t > H, g.gap (g.delta t x) y + g.gap (g.delta t y) x = 0) :
    g.dSq x y = 2 * ∫ t in 0..H, (g.gap (g.delta t x) y + g.gap (g.delta t y) x) := by
  have h0 : (∫ t in Ioi H, g.gap (g.delta t x) y + g.gap (g.delta t y) x) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) (fun t ht => h t ht),
      integral_zero]
  have hi (a : ℝ) : IntegrableOn (fun t => g.gap (g.delta t x) y + g.gap (g.delta t y) x)
      (Ioi a) := (g.integrableOn_gap_delta hx hy a).add (g.integrableOn_gap_delta hy hx a)
  rw [dSq, ← intervalIntegral.integral_Ioi_sub_Ioi' (hi 0) (hi H), h0, sub_zero]

lemma Window.dSq_eq {a b : ℝ} {g : Geometry X} [g.Laws]
    (hx : g.Window a b x) (hy : g.Window a b y) :
    g.dSq x y = 2 * ∫ t in 0..(b-a), (g.gap (g.delta t x) y + g.gap (g.delta t y) x) :=
  g.dSq_eq_interval hx.valid hy.valid fun _ ht => by
    rw [hx.gap_delta_zero hy ht.le, hy.gap_delta_zero hx ht.le, add_zero]

private lemma integral_Ioi_shift (f : ℝ → ℝ) (s : ℝ) :
    (∫ t in Ioi (0:ℝ), f (t+s)) = ∫ t in Ioi s, f t := by
  have he : (fun t => t + s) ⁻¹' Ioi s = Ioi 0 := by ext; simp
  rw [← he]
  exact (measurePreserving_add_right volume s).setIntegral_preimage_emb
    (MeasurableEquiv.addRight s).measurableEmbedding _ _

/-- Shift one endpoint. No differentiation or smoothness of gaps is needed. -/
lemma dSq_delta (hx : g.valid x) (hy : g.valid y) (s : ℝ) :
    g.dSq (g.delta s x) y =
      g.dSq x y + 2 * s * (g.cost x - g.cost y) + s^2 * g.mass := by
  let f (t : ℝ) := g.gap (g.delta t x) y
  let f' (t : ℝ) := g.gap (g.delta t y) x
  have h (t : ℝ) : g.gap (g.delta t (g.delta s x)) y = f (t+s) :=
    g.gap_congr_left (g.valid_delta _ (g.valid_delta _ hx)) (g.valid_delta _ hx) hy
      (g.rank_delta_delta_add hx t s)
  have h' (t : ℝ) : g.gap (g.delta t y) (g.delta s x) = f' (t + -s) :=
    g.gap_shift hy hx t s
  rw [g.dSq_split (g.valid_delta _ hx) hy, g.dSq_split hx hy]
  simp_rw [h, h']
  rw [integral_Ioi_shift f s, integral_Ioi_shift f' (-s)]
  have e₁ : (∫ t in Ioi (0:ℝ), f t) - (∫ t in Ioi s, f t) = ∫ t in 0..s, f t :=
    intervalIntegral.integral_Ioi_sub_Ioi' (g.integrableOn_gap_delta hx hy _)
      (g.integrableOn_gap_delta hx hy _)
  have e₂ : (∫ t in Ioi (-s), f' t) - (∫ t in Ioi (0:ℝ), f' t) = ∫ t in 0..s, f' (-t) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
    exact intervalIntegral.integral_Ioi_sub_Ioi' (g.integrableOn_gap_delta hy hx _)
      (g.integrableOn_gap_delta hy hx _)
  have cf : Continuous f := g.continuous_gap_delta hx hy
  have cn : Continuous (fun t => f' (-t)) := (g.continuous_gap_delta hy hx).comp continuous_neg
  have e₃ : (∫ t in 0..s, f t) - (∫ t in 0..s, f' (-t)) =
      s * (g.cost y - g.cost x) - s^2/2 * g.mass := by
    rw [← intervalIntegral.integral_sub (cf.intervalIntegrable ..) (cn.intervalIntegrable ..)]
    simp_rw [f, f', g.gap_shift_cost hx hy]
    have c : Continuous (fun t => t * g.mass) := by fun_prop
    rw [intervalIntegral.integral_sub intervalIntegrable_const (c.intervalIntegrable ..),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
    simp
  unfold f f' at *
  linarith only [e₁, e₂, e₃]

lemma dSq_delta_delta (hx : g.valid x) (hy : g.valid y) (s t : ℝ) :
    g.dSq (g.delta s x) (g.delta t y) =
      g.dSq x y + 2 * (s-t) * (g.cost x - g.cost y) + (s-t)^2 * g.mass := by
  rw [g.dSq_delta hx (g.valid_delta _ hy), g.dSq_comm x, g.dSq_delta hy hx, g.dSq_comm y,
    g.cost_delta _ hy]
  ring

lemma gap_increment {x' : X} (hx : g.valid x) (hx' : g.valid x') (hy : g.valid y)
    (h : x ≤ x') :
    g.gap x' y = g.gap x y + g.gap x' (x ⊔ y) := by
  have h1 := g.valid_sup hx hy
  have h2 := g.valid_sup hx' hy
  rw [← g.gap_sup hx' hy, ← g.gap_sup hx hy, ← g.gap_sup hx' h1, ← sup_assoc,
    sup_eq_left.mpr h,
    g.gap_eq_cost_sub hy h2 (g.gap_of_le hy h2 le_sup_right),
    g.gap_eq_cost_sub hy h1 (g.gap_of_le hy h1 le_sup_right),
    g.gap_eq_cost_sub h1 h2 (g.gap_of_le h1 h2 (sup_le_sup_right h _))]
  ring

lemma gap_square {x' y' : X} (hx : g.valid x) (hy : g.valid y)
    (hx' : g.valid x') (hy' : g.valid y') (h : x ≤ x') (h' : y ≤ y') :
    g.gap x y + g.gap x' y' ≤ g.gap x y' + g.gap x' y := by
  rw [g.gap_increment hx hx' hy h, g.gap_increment hx hx' hy' h]
  have h1 := g.valid_sup hx hy
  have h2 := g.valid_sup hx hy'
  linarith only [g.gap_le_right hx' h1 h2 (g.gap_of_le h1 h2 (sup_le_sup le_rfl h'))]

lemma gap_add_gap_lower (hx : g.valid x) (hy : g.valid y) {t : ℝ} (ht : 0 ≤ t) :
    g.rank x y - t * g.mass ≤ g.gap (g.delta t x) y + g.gap (g.delta t y) x := by
  have h (z : X) : g.delta t z ≤ z := (g.delta_antitone z ht).trans_eq (g.delta_zero z)
  have hy' := g.valid_delta t hy
  have e := g.gap_square (g.valid_delta _ hx) hy' hx hy (h x) (h y)
  rw [g.gap_delta_delta _ hx hy] at e
  rw [rank]
  linarith only [e, g.cost_sub hx hy, g.cost_sub hx hy', g.cost_delta t hy]

lemma dSq_lower (hx : g.valid x) (hy : g.valid y) {H : ℝ} (hH : 0 ≤ H) :
    2 * H * g.rank x y - H^2 * g.mass ≤ g.dSq x y := by
  let f (t : ℝ) := g.gap (g.delta t x) y + g.gap (g.delta t y) x
  have hi : IntegrableOn f (Ioi 0) :=
    (g.integrableOn_gap_delta hx hy _).add (g.integrableOn_gap_delta hy hx _)
  have hc : Continuous f := (g.continuous_gap_delta hx hy).add (g.continuous_gap_delta hy hx)
  have c : Continuous (fun t => t * g.mass) := by fun_prop
  have e : (∫ t in 0..H, g.rank x y - t * g.mass) ≤ (∫ t in Ioi (0:ℝ), f t) := by
    calc
      _ ≤ ∫ t in 0..H, f t :=
        intervalIntegral.integral_mono_on hH
          ((continuous_const.sub c).intervalIntegrable ..)
          (hc.intervalIntegrable ..) (fun _ ht => g.gap_add_gap_lower hx hy ht.1)
      _ ≤ _ := by
        rw [intervalIntegral.integral_of_le hH]
        apply setIntegral_mono_set hi
        · exact Filter.Eventually.of_forall fun _ =>
            add_nonneg (g.gap_nonneg (g.valid_delta _ hx) hy)
              (g.gap_nonneg (g.valid_delta _ hy) hx)
        · exact Filter.Eventually.of_forall fun _ ht => ht.1
  rw [intervalIntegral.integral_sub intervalIntegrable_const (c.intervalIntegrable ..),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id,
    smul_eq_mul] at e
  change _ ≤ 2 * (∫ t in Ioi (0:ℝ), f t)
  linarith only [e]

lemma rank_sq_le (hx : g.valid x) (hy : g.valid y) :
    g.rank x y ^ 2 ≤ g.mass * g.dSq x y := by
  rcases g.mass_nonneg.eq_or_lt with h | h
  · obtain ⟨a,b,_,wx,wy⟩ := g.exists_window_pair hx hy
    have hr : g.rank x y ≤ 0 := (add_le_add (wx.gap_le wy) (wy.gap_le wx)).trans_eq
      (by rw [← h, mul_zero, add_zero])
    rw [le_antisymm hr (g.rank_nonneg hx hy), ← h]
    simp
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (g.dSq_lower hx hy (div_nonneg (g.rank_nonneg hx hy) h.le)) h.le)
    field_simp
    ring

lemma Window.dSq_upper {a b : ℝ} {g : Geometry X} [g.Laws]
    (hx : g.Window a b x) (hy : g.Window a b y) (h : a ≤ b) :
    g.dSq x y ≤ 2 * (b-a) * g.rank x y := by
  rw [hx.dSq_eq hy, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hr : (b-a) * g.rank x y = (∫ _ in (0:ℝ)..(b-a), g.rank x y) := by simp
  rw [hr]
  refine intervalIntegral.integral_mono_on (by linarith)
    (((g.continuous_gap_delta hx.valid hy.valid).add
      (g.continuous_gap_delta hy.valid hx.valid)).intervalIntegrable ..)
    intervalIntegrable_const ?_
  intro t ht
  have he := add_le_add (g.antitone_gap_delta hx.valid hy.valid ht.1)
    (g.antitone_gap_delta hy.valid hx.valid ht.1)
  simpa only [g.delta_zero, rank] using he

lemma dSq_eq_zero_iff (hx : g.valid x) (hy : g.valid y) : g.dSq x y = 0 ↔ g.rank x y = 0 := by
  constructor
  · intro h
    have he := g.rank_sq_le hx hy
    rw [h, mul_zero] at he
    exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))
  · intro h
    obtain ⟨_,_,hab,wx,wy⟩ := g.exists_window_pair hx hy
    exact le_antisymm (by simpa [h] using wx.dSq_upper wy hab) (g.dSq_nonneg hx hy)

lemma dSq_self (hx : g.valid x) : g.dSq x x = 0 :=
  (g.dSq_eq_zero_iff hx hx).mpr (g.rank_self hx)

lemma Window.dSq_sub_le {a b : ℝ} {g : Geometry X} [g.Laws] {x' y' : X}
    (hx : g.Window a b x) (hy : g.Window a b y) (hx' : g.Window a b x')
    (hy' : g.Window a b y') (h : a ≤ b) :
    g.dSq x y - g.dSq x' y' ≤ 2 * (b-a) * (g.rank x x' + g.rank y y') := by
  let f (x y : X) (t : ℝ) := g.gap (g.delta t x) y + g.gap (g.delta t y) x
  have hi {x y : X} (hx : g.Window a b x) (hy : g.Window a b y) :
      IntervalIntegrable (f x y) volume 0 (b-a) :=
    ((g.continuous_gap_delta hx.valid hy.valid).add
      (g.continuous_gap_delta hy.valid hx.valid)).intervalIntegrable ..
  have aux {x y x' y' : X} (hx : g.Window a b x) (hy : g.Window a b y)
      (hx' : g.Window a b x') (hy' : g.Window a b y') (t : ℝ) :
      g.gap (g.delta t x) y - g.gap (g.delta t x') y' ≤ g.gap x x' + g.gap y' y := by
    have ht := g.valid_delta t hx'.valid
    rw [← g.gap_delta_delta t hx.valid hx'.valid]
    linarith only [g.gap_triangle (g.valid_delta t hx.valid) ht hy.valid,
      g.gap_triangle ht hy'.valid hy.valid]
  rw [hx.dSq_eq hy, hx'.dSq_eq hy', ← mul_sub, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change (∫ t in 0..(b-a), f x y t) - (∫ t in 0..(b-a), f x' y' t) ≤ _
  have hr (C : ℝ) : (b-a) * C = ∫ _ in (0:ℝ)..(b-a), C := by simp
  rw [← intervalIntegral.integral_sub (hi hx hy) (hi hx' hy'), hr]
  refine intervalIntegral.integral_mono_on (by linarith) ((hi hx hy).sub (hi hx' hy'))
    intervalIntegrable_const (fun t _ => ?_)
  change f x y t - f x' y' t ≤ _
  unfold f rank
  linarith only [aux hx hy hx' hy' t, aux hy hx hy' hx' t]

end OAI.NumberTheory.Langlands.Digit.Geometry
