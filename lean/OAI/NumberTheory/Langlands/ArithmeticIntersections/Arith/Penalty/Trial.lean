module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Split
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.Dist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-! Trial cuts for the minimization

Given a fit at threshold m on some spectator, suppose neither endpoint
upstairs on the original neutral base meets m. Then m is feasible with
arbitrarily nearly neutral spectators.

Indeed choose a success with threshold near maximum. Slice by sign,
then at ±ε. On a successful slice outside ±ε, shifting back by ε still
retains the same sign; this necessarily improves our score unless our
cut is already close to one endpoint (empty for negative sign or full
for positive). But such closeness is impossible as our threshold
beats the endpoints. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

open scoped Ac
open Bundle

variable {R : Arith}

private theorem twist_d (P U : R.Bundle) (D : R.Twist) (T : (P.tensor U).Cut) :
    (P.tensor (U.twist D)).d T = (P.tensor U).d T + ↑(D.deg * rk T : ℝ) := by
  rw [show rk T = R.rank T.obj from rfl, ← d_twist,
    ← d_form, ← d_form, ← tensor_form, form_twist, form_twist, Form.tensor_vadd, tensor_form]

private theorem twist_price [Coherent R] (U : R.Bundle) {D : R.Twist} {t : ℝ} (hd : D.deg = -t) :
    (U.twist D).dPlus 0 = U.dPlus t := by
  apply EReal.coe_eq_coe_iff.mp
  rw [← tiltSup_nil, ← tiltSup_nil, tiltSup_nil_eq, tiltSup_nil_eq]
  congr 1
  funext x
  rw [Degree.net, Degree.net, degree_apply, degree_apply, d_twist, hd]
  rw [zero_mul, EReal.coe_zero, sub_zero, neg_mul, EReal.coe_neg]
  rfl

namespace Query

private def viable (q : Query R) (l m : ℝ) : Prop :=
  ∃ U : R.Bundle, 0 < U.rank ∧ ∃ T, q.Fit l m U T

variable [ChargeTensorAPI] [Ambient R] {q : Query R} {l m : ℝ}
  {U : R.Bundle} {T : (q.P.tensor U).Cut}

omit [ChargeTensorAPI] in
private theorem translate (h : q.Fit l m U T) (hu : 0 < U.rank) (v : R.Place) (t : ℝ)
    {z : ℝ} (hz : z * U.rank ≤ q.P.rank * (U.dPlus 0 - U.dPlus t) - t * rk T) :
    viable q l (m + z) := by
  let D := v.twist (-t / v.weight)
  have hd : D.deg = -t := by rw [Place.deg_twist, mul_div_cancel₀ _ v.weight_pos.ne']
  refine ⟨U.twist D, hu, T, ?_⟩
  rw [Fit, rank_twist, twist_d, hd, twist_price U hd]
  refine le_trans ?_ (add_le_add h le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

private theorem spread (h : q.Fit l m U T) (hl : 0 ≤ l) {Y : q.P.Cut} {δ : ℝ}
    (hy : (l + 1) * δ ≤ m + l * q.e Y) :
    δ * U.rank ≤ dist T ((tRight U.gen).sub Y) := by
  have k := q.err_le T ((tRight U.gen).sub Y)
  rw [q.err_cyl, show R.rank U.gen = U.rank from rfl] at k
  apply le_of_mul_le_mul_left _ (show 0 < l + 1 by linarith)
  linarith only [mul_le_mul_of_nonneg_right hy (nonneg_rank U), mul_le_mul_of_nonneg_left k hl,
    dist_nonneg (x := T) (y := (tRight U.gen).sub Y), h.limit]

private theorem middle (h : viable q l m) (hl : 0 ≤ l) (v : R.Place)
    {δ ε : ℝ} (hbot : (l + 1) * δ ≤ m + l * q.e ⊥) (htop : (l + 1) * δ ≤ m + l * q.e ⊤)
    (he : 0 < ε) (ng : ¬ viable q l (m + ε * δ)) :
    ∃ V : R.Bundle, 0 < V.rank ∧ V.dAbs 0 ≤ ε * V.rank ∧ ∃ T, q.Fit l m V T := by
  obtain ⟨U₀, h₀, _, f₀⟩ := h
  obtain ⟨U, _, hu, f, _, _, hs⟩ := f₀.slice h₀ hl 0
  rcases hs with hn|hp
  · obtain ⟨V, T, hv, g, j, _, s⟩ := f.slice hu hl (-ε)
    have z := le_antisymm (j.trans hn.le) (dPlus_nonneg ..)
    rcases s with s|s
    · have dist : δ * V.rank ≤ rk T := by
        have k := spread g hl hbot
        rw [AF.sub_bot] at k
        change _ ≤ rdist _ _ at k
        rwa [rdist_eq, inf_bot_eq, sup_bot_eq, Sb.rk_bot, sub_zero] at k
      exfalso
      apply ng
      apply translate g hv v (-ε)
      rw [s, z]
      linarith only [mul_le_mul_of_nonneg_left dist he.le]
    · refine ⟨V, hv, ?_, T, g⟩
      unfold dAbs dNeg
      unfold dNeg at s
      linarith only [s, z, V.dPlus_nonneg (-ε)]
  · obtain ⟨V, T, hv, g, _, j, s⟩ := f.slice hu hl ε
    have z := le_antisymm (j.trans hp.le) (dNeg_nonneg ..)
    rcases s with s|s
    · refine ⟨V, hv, ?_, T, g⟩
      have b := V.dNeg_nonneg ε
      rw [dAbs, z]
      unfold dNeg at z b
      linarith only [s, z, b]
    · have dist : δ * V.rank ≤ q.P.rank * V.rank - rk T := by
        have k := spread g hl htop
        rw [AF.sub_top] at k
        change _ ≤ rdist _ _ at k
        rw [rdist_eq, inf_top_eq, sup_top_eq, Sb.rk_top] at k
        rwa [← rank_product]
      have gain : V.dPlus 0 - V.dPlus ε = ε * V.rank := by
        unfold dNeg at s z; linarith
      exfalso
      apply ng
      apply translate g hv v ε
      rw [gain]
      linarith only [mul_le_mul_of_nonneg_left dist he.le]

theorem Fit.trial (h : q.Fit l m U T) (hl : 0 ≤ l) (hu : 0 < U.rank) (v : R.Place)
    (miss : ¬ ∃ Y, q.Hit l m Y) {ε : ℝ} (he : 0 < ε) :
    ∃ V : R.Bundle, 0 < V.rank ∧ V.dAbs 0 ≤ ε * V.rank ∧ ∃ T, q.Fit l m V T := by
  have pos (Y : q.P.Cut) (y : q.P.d Y = 0) : 0 < m + l * q.e Y := by
    by_contra! hy
    apply miss
    exact ⟨Y, by rw [Hit, y, EReal.coe_nonpos]; exact hy⟩
  let r := min (m + l * q.e ⊥) (m + l * q.e ⊤)
  have hr : 0 < r :=
    lt_min (pos _ (d_bot _)) (pos _ (by rw [d_top, q.hp.deg, EReal.coe_zero]))
  let δ := r / (l + 1)
  have hl1 : 0 < l + 1 := by linarith
  have hδ : 0 < δ := div_pos hr hl1
  have dr : (l + 1) * δ = r := mul_div_cancel₀ _ hl1.ne'
  let S := {m' : ℝ | m ≤ m' ∧ viable q l m'}
  have ne : S.Nonempty := ⟨m, le_rfl, U, hu, T, h⟩
  have bd : BddAbove S := by
    use 0
    rintro _ ⟨_, _, ha, _, g⟩
    exact g.nonpos ha hl
  obtain ⟨m', ⟨hm, g⟩, low⟩ := exists_lt_of_lt_csSup ne (sub_lt_self _ (mul_pos he hδ))
  obtain ⟨V, hv, ha, Y, f⟩ := middle g hl v
    (dr.le.trans ((min_le_left ..).trans (by linarith)))
    (dr.le.trans ((min_le_right ..).trans (by linarith))) he
    (fun f => (sub_lt_iff_lt_add.mp low).not_ge (le_csSup bd ⟨by linarith [mul_pos he hδ], f⟩))
  exact ⟨V, hv, ha, Y, f.mono hm⟩

end Query
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty
