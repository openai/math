module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Calculus
import OAI.NumberTheory.Langlands.BlochKato.S7.Variation
import OAI.NumberTheory.Langlands.BlochKato.S7.Repacks
import OAI.NumberTheory.Langlands.FlagChain.FuelTangent
import OAI.NumberTheory.Langlands.FlagReadout
import OAI.NumberTheory.Langlands.LovaszMajorant
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Raw ascending slope via fuel tangent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Set _root_.Filter Topology MeasureTheory
open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {p : L → Prop} {d : L → ℝ} {X Y : Score2 L}

private theorem young {r b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : ∀ a : ℝ, 0 < a → 2 * (a * r) - (a * d)^2 ≤ b^2) :
    r ≤ b * d := by
  by_contra! lt
  have hr := lt_of_le_of_lt (mul_nonneg hb hd) lt
  rcases hd.eq_or_lt with hd | hd
  · subst d
    obtain ⟨a,ha⟩ := exists_gt (b^2 / (2*r))
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*r)).mp ha,
      h a (lt_of_le_of_lt (by positivity) ha)]
  · have hs := h (r / d^2) (by positivity)
    have hs' := mul_le_mul_of_nonneg_right hs (sq_nonneg d)
    have eq : (2*(r/d^2*r) - (r/d^2*d)^2)*d^2 = r^2 := by field_simp; ring
    rw [eq,← mul_pow] at hs'
    exact lt.not_ge (le_of_sq_le_sq hs' (by positivity))

private theorem sq_coe (a : ℝ≥0∞) (b : ℝ) :
    a ≤ ENNReal.ofReal (b^2) ↔ (a : EReal) ≤ ↑(b^2 : ℝ) := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff,EReal.coe_ennreal_ofReal,
    max_eq_left (sq_nonneg _)]

private theorem scale_dist {a : ℝ} (ha : 0 ≤ a) :
    dist (X.scale a) (Y.scale a) = a * dist X Y := Score.d2_scale _ _ ha

private theorem level_test (h : GoodRaw p d) {b : ℝ} (hb : 0 ≤ b) :
    fuel p d ≤ ENNReal.ofReal (b ^ 2) ↔ ∀ X, Test p X → wage d X ≤ b * dist X 0 := by
  rw [sq_coe, variational h]
  simp only [iSup_le_iff, EReal.coe_le_coe_iff]
  constructor
  · intro H X hx
    refine young hb dist_nonneg (fun a ha => ?_)
    obtain ⟨hat,eq⟩ := hx.scale_wage d ha.le
    rw [← eq, ← scale_dist ha.le, Score2.zero_scale]
    exact H _ hat
  · intro H X hx
    linarith [H X hx, sq_nonneg (b - dist X 0)]

variable {n : ℕ} (C : FlagChain L n)

private theorem pay_bonus (hx : Test p X) {s} (hs : Antitone s) :
    wage (C.bonus s) X = (C.point s).pair X := by
  apply EReal.coe_eq_coe_iff.mp
  rw [← Score.lovasz_degree (C.point s).l2.l1 ((C.point s).l2.pairable X.l2)]
  symm
  refine hx.lovasz _ (fun x _ => ?_)
  rw [Score.degree_apply (C.point s).l2.l1, C.pair_point_ind hs]

private theorem pair_dist (X Y : Score2 L) :
    dist Y X ^ 2 = dist X 0 ^ 2 + dist Y 0 ^ 2 - 2 * X.pair Y := by
  rw [dist_comm Y X]
  convert! Score.d2_sq X.l2 Y.l2 using 1
  rw [← X.d2_zero_sq, ← Y.d2_zero_sq]
  rfl

private theorem bound_tilt (h : GoodRaw p d) {s} (hs : Antitone s) (c : ℝ) :
    (fuel p (fun x => d x + C.bonus s x) : EReal) ≤
      ↑c + ↑(2 * C.readout d s + C.normSq s : ℝ) ↔
    ∀ Y, Test p Y →
      2 * (wage d Y - wage d (C.point s)) - dist Y (C.point s)^2 ≤ c := by
  rw [variational (C.goodRaw_add_bonus hs h), ← EReal.coe_add]
  simp only [iSup_le_iff,EReal.coe_le_coe_iff]
  refine forall_congr' fun Y => forall_congr' fun hy => ?_
  change 2 * wage (d + C.bonus s) Y - _ ≤ _ ↔ _
  rw [hy.add_wages, pay_bonus C hy hs, wage_point _ _ hs, pair_dist (C.point s),
    normSq_eq _ hs]
  constructor <;> intro H <;> linarith

private theorem scale_rise (hx : Test p X) {b} (hr : Rise p d X b) {a : ℝ} (ha : 0 < a) :
    Rise p d (X.scale a) b := by
  rintro Z hz
  let Y := Z.scale a⁻¹
  have hy : Test p Y := (hz.scale_wage d (inv_nonneg.mpr ha.le)).1
  have eq : Y.scale a = Z := by
    apply Score2.ext ∘ congrArg Score.ge
    rw [Score2.toScore_scale]
    unfold Y
    rw [Score2.toScore_scale, Score.scale_scale (ha := by positivity) (hb := ha.le),
       mul_inv_cancel₀ ha.ne', Score.scale_one]
  rw [← eq, (hy.scale_wage d ha.le).2, (hx.scale_wage d ha.le).2, scale_dist ha.le]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (hr Y hy) ha.le
    _ = _ := by ring

variable (h : GoodRaw p d) (hc : ∀ k, p (C.cut k))
  {s : Fin n → ℝ} {b : ℝ}

include h hc in
private theorem slope_of (hs : Antitone s) (hb : 0 ≤ b)
    (he : (C.chainFuel p d : EReal) ≤ ↑(b^2 : ℝ)) :
    Rise p d (C.point s) b := by
  intro Y hy
  rw [← sub_le_iff_le_add']
  refine young hb dist_nonneg fun a ha => ?_
  have m : Antitone (fun i => a * s i) := fun _ _ hij =>
    mul_le_mul_of_nonneg_left (hs hij) ha.le
  have e := (bound_tilt C h m (b^2)).mp
    ((C.fuel_add_bonus_le h hc m).trans (add_le_add he le_rfl)) _ (hy.scale_wage d ha.le).1
  rwa [← scale_point _ _ ha.le,
    ((test_point C hc s).scale_wage d ha.le).2, (hy.scale_wage d ha.le).2,
    scale_dist ha.le, ← mul_sub] at e

include h hc in
private theorem of_slope (hs : StrictAnti s) (hr : Rise p d (C.point s) b) :
    (C.chainFuel p d : EReal) ≤ ↑(b^2 : ℝ) := by
  have gap (i j) (lt : i < j) :
      Tendsto (fun a : ℝ => a * s i - a * s j) atTop atTop := by
    simp only [← mul_sub]
    exact tendsto_id.atTop_mul_const (sub_pos.mpr (hs lt))
  refine le_of_tendsto (C.fuel_tangent_gaps h hc (s := fun a i => a * s i) gap) ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have m : Antitone (fun i => a * s i) := fun _ _ hij =>
    mul_le_mul_of_nonneg_left (hs.antitone hij) ha.le
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)), bound_tilt C h m,
    ← scale_point _ _ ha.le]
  intro Y hy
  have e := scale_rise (test_point C hc s) hr ha Y hy
  linarith [sq_nonneg (b - dist Y ((C.point s).scale a))]

theorem calculus (h : GoodRaw p d) : Calculus p d where
  raw := h
  point C hc _ hs := ⟨test_point C hc _, wage_point C d hs⟩
  variational := variational h
  level := level_test h
  add := add_tests h
  scale hx := hx.scale_wage d
  coarsen C hc := C.fuel_le_chainFuel h hc
  slope C hc _ hs _ hb := by
    rw [sq_coe]
    exact ⟨of_slope C h hc hs, slope_of C h hc hs.antitone hb⟩

end OAI.NumberTheory.Langlands.BlochKato.S7
