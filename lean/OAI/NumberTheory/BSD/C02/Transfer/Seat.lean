module

public import OAI.NumberTheory.BSD.C02.Transfer.Reading
public import OAI.NumberTheory.HeckeWeil.AR.Solar
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
public import Mathlib.Analysis.Convex.Function
import OAI.NumberTheory.HeckeWeil.AR.Busemann
import OAI.NumberTheory.HeckeWeil.AR.Displ
import OAI.NumberTheory.BSD.Prob.Law.Tail
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Transfer

open HeckeWeil.AR Filter Topology MeasureTheory

attribute [local instance] HeckeWeil.AR.displAPI

public section

universe u
variable {X : Type u} [BT X]

structure Seat (d : Desk) (g : ℝ → ℝ → ℝ) (r : Tits X) (y : X) : Prop where
  rate_eq : rate X = 1
  len_ray : len (r 1) = -d.m
  speed : size (r 1) = d.v
  len_y : len y = d.a
  bound : size y ≤ d.B
  order : 0 ≤ shift y d.B
  g_le : ∀ {J L}, 0 < J → 0 < L → g J L ≤ d.B
  convex : ∀ {J}, 0 < J → ConvexOn ℝ (Set.Ioi 0) (g J)
  coarse : ∀ {J}, 0 < J → d.q g J 1 ≤ d.f (J/2) + d.a + d.K / J
  mgf_origin : ∀ {J L}, 0 < J → 0 < L →
    (∫ z, Real.exp (z/(L*J)) ∂displ (r L) 0) = Real.exp ((L*d.f J)/(L*J))
  mgf : ∀ {J L}, 0 < J → 0 < L →
    Integrable (fun z => Real.exp (z/(L*J))) (displ (r L) y) ∧
    (∫ z, Real.exp (z/(L*J)) ∂displ (r L) y) ≤
      Real.exp ((d.q g J L + d.K/(L*J))/(L*J))
  second_origin : ∃ C, ∀ L, 0 < L → ∀ᶠ J in atTop,
    |jet (L*J) (L*d.f J) (L*d.m) - dist (r L) 0 ^ 2 / 2| ≤ C
  second : ∃ C, ∀ L, 0 < L → ∀ᶠ J in atTop,
    jet (L*J) (d.q g J L) (L*d.m + d.a) ≤ dist (r L) y ^ 2 / 2 + C

end

section Stochastic

variable {X : Type*} [WBT X]

public theorem integral_displ_mono {x y z : X} {f : ℝ → ℝ} (h : y ≤ z)
    (hf : Monotone f)
    (iy : Integrable f (displ x y)) (iz : Integrable f (displ x z)) :
    (∫ t, f t ∂displ x y) ≤ ∫ t, f t ∂displ x z := by
  let law (v : X) : BSD.Law := ⟨displ x v, Displ.int x v⟩
  have hc v t : (law v).call t = call x v t := displ_call ..
  have ht : (law y).tail ≤ (law z).tail := BSD.Law.tail_le_iff_call_sub_le.mpr (by
    intro s t hst
    have e := gap_sort y z (shift x t) (shift x s)
    rw [inf_of_le_left h, sup_of_le_right h, inf_of_le_right (monotone_shift x hst),
      sup_of_le_left (monotone_shift x hst)] at e
    rw [hc, hc, hc, hc]
    unfold call
    linarith)
  let g (b t : ℝ) := max (f t) b
  have ig {v} (i : Integrable f (displ x v)) (b) : Integrable (g b) (displ x v) :=
    i.sup (integrable_const _)
  have tg {v} (i : Integrable f (displ x v)) :
      Tendsto (fun b => ∫ t, g b t ∂displ x v) atBot (𝓝 (∫ t, f t ∂displ x v)) := by
    apply tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun b => (ig i b).1) _ i.norm
    · exact .of_forall fun t => tendsto_const_nhds.congr'
        ((eventually_le_atBot (f t)).mono fun _ e => (max_eq_left e).symm)
    · filter_upwards [eventually_le_atBot 0] with b hb
      exact .of_forall fun t => by cash only [hb] unfold [g]
  refine le_of_tendsto_of_tendsto' (tg iy) (tg iz) fun b => ?_
  have hi : (∫ t, g b t - b ∂displ x y) ≤ ∫ t, g b t - b ∂displ x z :=
    BSD.Law.integral_le_of_tail_le_nonneg ht
      (fun _ _ e => sub_le_sub (max_le_max (hf e) le_rfl) le_rfl)
      (fun _ => sub_nonneg.mpr (le_max_right ..))
      ((ig iy b).sub (integrable_const _)) ((ig iz b).sub (integrable_const _))
  rwa [integral_sub (ig iy b) (integrable_const _), integral_sub (ig iz b) (integrable_const _),
    integral_const, integral_const, displ_mass, displ_mass, sub_le_sub_iff_right] at hi

end Stochastic

universe v
variable {X : Type v} [BT X]

namespace Remainder

variable {H q s : ℝ}

/-- Exponential admits this tangent minorant. -/
lemma tangent (hH : 0 < H) :
    q - s + H ≤ H * Real.exp (q/H) / Real.exp (s/H) := by
  have e := Real.add_one_le_exp (q/H - s/H)
  rw [Real.exp_sub] at e
  field_simp at e ⊢
  exact e

/-- Centered remainder up to constants. -/
def remd (H s z : ℝ) :=
  (H^2 / Real.exp (s/H)) * Real.exp (z/H) - (H-s)*z - z^2/2

lemma monotone_remd (s : ℝ) (hH : 0 < H) : Monotone (remd H s) := by
  apply monotone_of_hasDerivAt_nonneg
  · exact fun z =>
      ((((hasDerivAt_id' z).div_const _).exp.const_mul _).sub
        ((hasDerivAt_id' z).const_mul _)).sub
        (((hasDerivAt_id' z).pow 2).div_const _)
  · intro z
    simp only [Pi.zero_apply, mul_one, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    have h := tangent (q := z) (s := s) hH
    field_simp at h ⊢
    cash

lemma integral_remd (s : ℝ) {x y : X}
    (i : Integrable (fun z => Real.exp (z/H)) (displ x y)) :
    Integrable (remd H s) (displ x y) ∧
    (∫ z, remd H s z ∂displ x y) =
      (H^2 / Real.exp (s/H)) * (∫ z, Real.exp (z/H) ∂displ x y)
        - (H-s)*(len y - len x) - dist x y ^ 2/2 := by
  have i₁ := i.const_mul (H^2 / Real.exp (s/H))
  have i₂ := (Displ.int x y).const_mul (H-s)
  have i₃ := (Displ.sq x y).div_const 2
  refine ⟨(i₁.sub i₂).sub i₃, ?_⟩
  unfold remd
  rw [integral_sub (i₁.sub' i₂) i₃, integral_sub i₁ i₂, integral_const_mul,
    integral_const_mul, integral_div, displ_mean, displ_area, area_bt]

def Upper (x y : X) (H q : ℝ) : Prop :=
  Integrable (fun z => Real.exp (z/H)) (displ x y) ∧
  (∫ z, Real.exp (z/H) ∂displ x y) ≤ Real.exp (q/H)

variable {x y z : X}

lemma of_eq (h : (∫ t, Real.exp (t/H) ∂displ x y) = Real.exp (q/H)) :
    Upper x y H q :=
  ⟨by
    by_contra hn
    exact (Real.exp_pos _).ne ((integral_undef hn).symm.trans h),
   h.le⟩

lemma Upper.shifted (h : Upper x y H q) (B : ℝ) : Upper x (shift y B) H (q+B) := by
  have sh (t : ℝ) : Real.exp ((t+B)/H) = Real.exp (t/H) * Real.exp (B/H) := by
    rw [add_div, Real.exp_add]
  rw [Upper, displ_shift_right, integral_map (by fun_prop) (by fun_prop),
    integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, sh, integral_mul_const]
  exact ⟨h.1.mul_const _, mul_le_mul_of_nonneg_right h.2 (Real.exp_pos _).le⟩

lemma Upper.ge (h : Upper x y H q) (hH : 0 < H) (hr : rate X = 1) :
    len y - len x ≤ q := by
  have hi := integral_mono (f := fun t => t-q+H) (((Displ.int x y).sub' (integrable_const q)).add
      (integrable_const H)) ((h.1.const_mul H).div_const (Real.exp (q/H)))
    (fun _ => tangent hH)
  rw [integral_add ((Displ.int x y).sub' (integrable_const q)) (integrable_const H),
    integral_sub (Displ.int x y) (integrable_const q),
    displ_mean, integral_const, integral_const, displ_mass, hr, one_smul, one_smul,
    integral_div, integral_const_mul] at hi
  cash only [hi, h.2, Real.exp_pos (q/H), hH]

/-- Fundamental comparison: remainder monotonicity centered at the upper mgf price. -/
lemma difference (hH : 0 < H) (hyz : y ≤ z)
    (hy : (∫ t, Real.exp (t/H) ∂displ x y) = Real.exp (q/H))
    (hz : Upper x z H s) :
    (H-s)*(len z - len y) + (dist x z ^ 2 - dist x y ^ 2) / 2 ≤ H*(s-q) := by
  obtain ⟨iy, ey⟩ := integral_remd s (of_eq hy).1
  obtain ⟨iz, ez⟩ := integral_remd s hz.1
  have hi := integral_displ_mono hyz (monotone_remd _ hH) iy iz
  rw [ey, ez, hy] at hi
  cash only [hi, hz.2, tangent (s := s) (q := q) hH, hH, Real.exp_pos (s/H)]

end Remainder

namespace Seat

variable {d : Desk} {g : ℝ → ℝ → ℝ} {r : Tits X} {y : X}

lemma regular (h : Seat d g r y) : d.Regular where
  lower {J} hJ := by
    have e := (Remainder.of_eq (h.mgf_origin hJ zero_lt_one)).ge
      (mul_pos zero_lt_one hJ) h.rate_eq
    simpa only [len_zero, h.len_ray, zero_sub, neg_neg, one_mul] using e
  upper := by
    obtain ⟨C, hC⟩ := h.second_origin
    refine ⟨dist (r 1) 0 ^ 2 / 2 + C, ?_⟩
    filter_upwards [hC 1 zero_lt_one] with J hj
    simp only [one_mul] at hj
    cash

lemma jet_difference (h : Seat d g r y) :
    ∃ C, ∀ L, 0 < L → ∀ᶠ J in atTop,
      jet (L*J) (d.q g J L) (L*d.m + d.a) - jet (L*J) (L*d.f J) (L*d.m) ≤
        L*(-rayPair r y) + C := by
  obtain ⟨C, hC⟩ := h.second_origin
  obtain ⟨D, hD⟩ := h.second
  refine ⟨size y ^ 2 / 2 + C + D, fun L hL => ?_⟩
  filter_upwards [hC L hL, hD L hL] with J e₀ e
  rw [dist_origin] at e₀
  cash only [e₀, e, (rayPair_sandwich r y hL.le).1] unfold [pair]

lemma anti (h : Seat d g r y) {J L L' : ℝ} (hJ : 0 < J) (hL : 0 < L) (hL' : L ≤ L') :
    g J L' ≤ g J L := by
  rcases hL'.eq_or_lt with rfl | hlt
  · exact le_rfl
  suffices (g J L' - g J L) / (L' - L) ≤ 0 by cash only [this, hlt]
  apply ge_of_tendsto ((tendsto_const_nhds (x := d.B - g J L)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (L' - L)] with t ht
  have hlt' := sub_lt_iff_lt_add.mp ht
  have ht' := hL.trans (hlt.trans hlt')
  apply ((h.convex hJ).secant_mono_aux2 hL ht' hlt hlt').trans
  rw [add_sub_cancel_right]
  exact div_le_div_of_nonneg_right (sub_le_sub (h.g_le hJ ht') le_rfl) (by cash)

lemma lower (h : Seat d g r y) {J L : ℝ} (hJ : 0 < J) (hL : 0 < L) :
    -rayPair r y ≤ d.corrected g J L + d.error J L := by
  have hi := Remainder.difference (mul_pos hL hJ) h.order (h.mgf_origin hJ hL)
    ((Remainder.Upper.shifted (h.mgf hJ hL)) d.B)
  have hpos := len_mono h.order
  rw [len_zero, len_shift, h.len_y, h.rate_eq, one_mul] at hi hpos
  have he := (rayPair_sandwich r (shift y d.B) hL.le).2
  rw [pair, rayPair_shift, h.len_ray] at he
  rw [dist_origin, Desk.q] at hi
  have hb := mul_le_mul_of_nonneg_right (h.g_le hJ hL) hpos
  rw [← mul_le_mul_iff_right₀ hL, mul_add, Desk.error, mul_add L,
    mul_div_cancel₀ _ hL.ne', ← mul_assoc L (_ + _/L), mul_add L (_ - _),
    mul_div_cancel₀ _ hL.ne']
  cash only [hi, he, hb, mul_div_cancel₀ d.K (mul_pos hL hJ).ne'] unfold [Desk.corrected]

lemma single (h : Seat d g r y) : d.Single g (-rayPair r y) where
  regular := h.regular
  bound := by
    rw [abs_neg, ← h.speed]
    exact (abs_rayPair r y).trans (mul_le_mul_of_nonneg_left h.bound (size_nonneg _))
  lower := h.lower
  antitone := h.anti
  coarse := h.coarse
  second := h.jet_difference

public theorem reads (h : Seat d g r y) : d.Reads g (-rayPair r y) :=
  h.single.reads

end Seat
end OAI.NumberTheory.BSD.C02.Transfer
