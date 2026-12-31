module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinSep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinConditions
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn

/-!
# Ribbon scales and time buffers

Helpers for testing ribbon estimates. `v : T.Valid` gives `v.sep` to
pass to `dominance only [v.sep, ...]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public noncomputable section

open scoped Dominance Price

variable {u t t' : ℋ ℝ} {x y : ℋ (X 4)} {s : ℋ Span}

variable {ι : Type} {T : Test ι}

namespace Test.Valid
variable (v : T.Valid)
include v

/-- Pass to `dominance only` to use all the scale separation assumptions. -/
theorem sep : GoodSpan.Sep T.K T.s T.R := v.good.sep

theorem r_pos : Ev (0 < T.s.r) := v.sep.1
theorem B_pos : Ev (0 < T.s.B) := v.sep.2.1
theorem R0_pos : Ev (0 < T.s.R0) := v.sep.2.2.1
theorem R_pos : Ev (0 < T.R) := v.sep.2.2.2.1
theorem ℓ_pos : Ev (0 < T.s.ℓ) := v.sep.2.2.2.2.1

theorem B_wide : ¬ T.K.g.Dom T.s.B 1 := by dominance only [v.sep]
theorem B_modt : T.K.Modt T.s.B := by dominance only [v.sep]
theorem R0_wide : ¬ T.K.g.Dom T.s.R0 1 := by dominance only [v.sep]
theorem R_wide : ¬ T.K.g.Dom T.R 1 := by dominance only [v.sep]

theorem width_pos : Ev (0 < T.s.width) :=
  v.R0_pos.mono fun h ↦ Real.rpow_pos_of_pos h _

theorem lam_pos : Ev (0 < T.s.lam) := by
  evt [v.B_pos, v.ℓ_pos] with hb hl
  unfold Span.lam
  positivity

/-! ## Time -/

theorem lo : T.At T.s.lo := by
  have hw : Ev (T.s.width < 1) := by
    unfold Span.width; dominance only [v.sep]
  refine ⟨0, ?_⟩
  evt [v.hi_lo, hw] with h hw
  price

theorem le_hi (ht : T.At t) : Ev (t ≤ T.hi) := by
  obtain ⟨n, hn⟩ := ht
  evt [hn, v.width_pos] with hn h
  exact hn.2.trans (sub_le_self _ (by positivity))

/-- The width-scale margin to the top cut makes the prefix robust. -/
theorem buffer (ht : T.At t) (hl : Ev (T.s.lo ≤ t'))
    (hd : ¬ T.K.g.Dom T.s.width (t'-t)) : T.At t' := by
  obtain ⟨n, hn⟩ := ht
  refine ⟨n+1, ?_⟩
  let b : ℝ := 1 / (n+1 : ℝ) - 1 / ((n:ℝ)+1+1)
  have hb : 0 < b := by unfold b; price
  have e : Ev (t'-t < T.s.width*b) := by dominance only [hb, v.width_pos, hd]
  evt [hn, e, hl]
  price! only [hn, e, hl]

theorem κ_pos : Ev (0 < T.s.κ) := v.good.κ_pos

theorem d_bd (ht : T.At t) : T.K.g.Dom (T.s.d t) 1 := by
  dominance only [v.good.d_mono (v.le_hi ht), Span.ev_d_pos T.s t, v.hi_d]

theorem time_bd (ht : T.At t) : T.K.g.Dom t 1 := by
  obtain ⟨c, hc, h⟩ := v.good.κ_lower
  have e : Ev (|t| ≤ |T.s.lo| + T.s.d t / c) := by
    evt [ht.lo_le, h] with hl h
    unfold Span.d
    price +logs only [hc, hl, h, Real.add_one_le_exp (T.s.κ*t)]
  dominance only [e, hc, v.good.lo_small, v.d_bd ht]

theorem ti_size (ht : T.At t) (i : Fin 2) :
    Ev (0 < T.s.ti t i) ∧ T.K.g.Dom (T.s.ti t i) 1 ∧ T.K.g.Dom (T.s.d t) (T.s.ti t i) := by
  have bd := v.d_bd ht
  have e := v.good.ti (t := t) (by dominance only [bd]) i
  exact ⟨e.1, by dominance only [bd, e, Span.ev_d_pos T.s t],
    by dominance only [bd, e, Span.ev_d_pos T.s t]⟩

theorem d_size (ht : T.At t) : Ev (0 < T.s.d t) ∧ T.K.g.Dom (T.s.d t) 1 :=
  ⟨Ev.all (Real.exp_pos _), v.d_bd ht⟩

end Test.Valid

/-! ## Points -/

/-- Shutter range, as in `Span.Cross`. -/
abbrev InLabel (s : ℋ Span) (u : ℋ ℝ) : Prop :=
  Ev (|u| ≤ 8 * s.r)

namespace InTube
variable {hi : ℋ ℝ} (hx : InTube s hi x)
include hx
theorem label : InLabel s (x 0) := hx.1.mono fun h ↦ h.1
theorem time : InTime s hi (x 3) := hx.2
theorem width : Ev (‖xx x‖ ≤ s.width) := hx.1.mono fun h ↦ h.2
end InTube

variable {z : ℋ (X 2)}

theorem inTube_ixt {hi : ℋ ℝ} (hu : InLabel s u)
    (hz : Ev (‖z‖ ≤ s.width)) (ht : InTime s hi t) :
    InTube s hi (ixt u z t) := by
  simp only [InTube, Span.Cross, ixt_zero, xx_ixt, ixt_last]
  exact ⟨Ev.and hu hz, ht⟩

namespace Test.Valid
variable (v : T.Valid)
include v

theorem axisPt_in (hu : InLabel T.s u) (ht : T.At t) :
    T.In (axisPt (u, t)) :=
  inTube_ixt hu (v.width_pos.mono fun h ↦ by simpa using h.le) ht

theorem axis_in (hx : T.In x) :
    T.In (axisPt (axisKey x)) :=
  v.axisPt_in hx.label hx.time

theorem xx_bd (hx : T.In x) : T.K.g.Dom (xx x) 1 := by
  have w := hx.width
  unfold Span.width at w
  dominance only [v.sep, w]

theorem core_in (hu : InLabel T.s u) (hz : T.K.g.Dom z (T.s.B^2)) (ht : T.At t) :
    T.In (ixt u (T.s.ℓ • z) t) :=
  inTube_ixt hu (by unfold Span.width; dominance only [v.sep, hz]) ht

/-! ## Estimates to pass to dominance -/

theorem par (ht : T.At (x 3)) (i : Fin 4) :
    Ev (0 < T.s.par x i) ∧ T.K.g.Dom (T.s.par x i) 1 ∧ T.K.g.Dom (T.s.d (x 3)) (T.s.par x i) := by
  unfold Span.par
  cases i using tx_cases <;> simp only [ixt_zero, ixt_tx, ixt_last]
  case zero | last => exact ⟨Ev.all zero_lt_one, .refl, v.d_bd ht⟩
  case tx j => exact v.ti_size ht j

theorem W (x : ℋ (X 4)) :
    Ev (0 < T.s.W T.R x) ∧ T.K.g.Dom T.R (T.s.W T.R x) ∧ T.K.g.Dom (T.s.W T.R x) T.s.ℓ⁻¹ := by
  unfold Span.W
  refine ⟨?_, ?_, ?_⟩ <;> dominance only [v.sep]

theorem V (x : ℋ (X 4)) :
    Ev (0 < T.s.V T.R x) ∧ T.K.g.Dom T.R (T.s.V T.R x) ∧ T.K.g.Dom (T.s.V T.R x) T.s.ℓ⁻¹ := by
  unfold Span.V
  refine ⟨?_, ?_, ?_⟩ <;> dominance only [v.sep]

/-- At a depth-loss and a cap power, one can use Edge-size inputs
in place of the parabolic RHS weights. -/
theorem W_to_V (ht : T.At (x 3)) :
    T.K.g.Dom (T.s.W T.R x) (T.s.V T.R x * T.R / T.s.d (x 3)) := by
  have h : T.K.g.Dom (fun i ↦ xx x i / T.s.ti (x 3) i) (‖xx x‖ / T.s.d (x 3)) := by
    refine .tuple fun i ↦ ?_
    have z : T.K.g.Dom (xx x i) ‖xx x‖ :=
      (show T.K.g.Dom (xx x) _ from .self_norm).coord i
    dominance only [z, v.d_size ht, v.ti_size ht i]
  unfold Span.W Span.V
  dominance +defeq only [h, v.sep, v.d_size ht]

theorem rc (hx : T.In x) :
    Ev (0 < T.s.rc x) ∧ T.K.g.Dom (T.s.rc x) 1 ∧ T.K.g.Dom T.s.R0⁻¹ (T.s.rc x) := by
  have hl : Ev (|x 0| ≤ 8*T.s.r) := hx.label
  unfold Span.rc
  refine ⟨?_, ?_, ?_⟩ <;> dominance +defeq only [v.sep, hl, v.xx_bd hx]

theorem rh (hx : T.In x) :
    Ev (0 < T.s.rh x) ∧ T.K.g.Dom (T.s.rh x) 1 ∧ T.K.g.Dom T.s.ℓ (T.s.rh x) := by
  unfold Span.rh
  refine ⟨?_, ?_, ?_⟩ <;> dominance only [v.sep, v.xx_bd hx]

theorem rh_W (x : ℋ (X 4)) :
    T.K.g.Dom (T.s.rh x) (T.s.ℓ * T.s.W T.R x) := by
  unfold Span.rh Span.W
  dominance only [v.sep]

theorem core (i : Fin 4) :
    Ev (0 < T.s.core T.R i) ∧ T.K.g.Dom T.R (T.s.core T.R i) ∧
      T.K.g.Dom (T.s.core T.R i) T.s.ℓ⁻¹ := by
  unfold Span.core
  have h : T.K.g.Dom T.R T.s.ℓ⁻¹ := by dominance only [v.sep]
  cases i using tx_cases <;> simp only [ixt_zero, ixt_tx, ixt_last]
  case zero | last => exact ⟨v.R_pos, .refl, h⟩
  case tx => exact ⟨v.ℓ_pos.mono (inv_pos.mpr ·), h, .refl⟩

/-- Fact pack: ordering of frequency caps, and their parabolic rescalings. -/
theorem caps (ht : T.At (x 3)) (i : Fin 4) :
    Ev (0 < T.s.slow T.R x i) ∧ Ev (0 < T.s.edge T.R x i) ∧
    T.K.g.Dom T.R (T.s.slow T.R x i) ∧
    T.K.g.Dom (T.s.slow T.R x i) (T.s.edge T.R x i) ∧
    T.K.g.Dom (T.s.edge T.R x i) (T.s.core T.R i) ∧
    T.K.g.Dom (T.s.slow T.R x i * T.s.par x i) T.R ∧
    T.K.g.Dom (T.s.edge T.R x i * T.s.par x i) (T.s.W T.R x) := by
  unfold Span.slow Span.edge Span.cap Span.core Span.par
  cases i using tx_cases <;> simp only [ixt_zero, ixt_tx, ixt_last, mul_one]
  case zero | last =>
    exact ⟨v.R_pos, v.R_pos, .refl, .refl, .refl, .refl, (v.W x).2.1⟩
  case tx i =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dominance +defeq only [v.ℓ_pos, v.W x, v.ti_size ht i, v.R_pos]

/-! ## Near points -/

theorem rc_near_coords (hu : T.K.g.Dom (x 0 - y 0) (T.s.R0 ^ (-0.25 : ℝ)))
    (hz : T.K.g.Dom (xx x - xx y) (T.s.R0 ^ (-0.25 : ℝ))) :
    T.K.g.Dom (T.s.rc x) (T.s.rc y) := by
  let r : ℋ (X 4 → ℝ) := fun z ↦ max (|z 0| - T.s.r) 0 + ‖xx z‖
  have p (z : ℋ (X 4)) : Ev (0 ≤ r z) := by evt []; dsimp only [r]; positivity
  have e : Ev (r y ≤ r x + |x 0 - y 0| + ‖xx x - xx y‖) := by
    evt []
    price! only [norm_sub_norm_le (xx y) (xx x), norm_sub_rev (xx y) (xx x)]
  change T.K.g.Dom (1 + T.s.R0 ^ (0.25 : ℝ) * r x)⁻¹
    (1 + T.s.R0 ^ (0.25 : ℝ) * r y)⁻¹
  dominance only [hu, hz, p x, p y, e, v.R0_pos]

/-- Useful even across bounded differences in t. -/
theorem depth_near (h : ordinary.Dom (t-t') 1)
    {e : ℋ ℝ} (he : ordinary.Dom e 1) :
    T.K.g.Dom (T.s.d t ^ e) (T.s.d t' ^ e) := by
  have a : ordinary.Dom (T.s.κ * (t-t') * e) 1 := by
    dominance only [v.good.κ_bound, h, he]
  obtain ⟨c, hc⟩ := a
  have b : Ev (|T.s.d t ^ e| ≤ Real.exp c * T.s.d t' ^ e) := by
    evt [hc]
    unfold Span.d
    rw [abs_of_nonneg (by positivity), ← Real.exp_mul, ← Real.exp_mul,
      ← Real.exp_add, Real.exp_le_exp]
    price only [hc]
  dominance only [b]

theorem d_near (h : ordinary.Dom (t-t') 1) :
    T.K.g.Dom (T.s.d t) (T.s.d t') := by
  simpa only [Real.rpow_one] using v.depth_near h (e := 1) .refl

theorem ti_near (h : ordinary.Dom (t-t') 1) (i : Fin 2) :
    T.K.g.Dom (T.s.ti t i) (T.s.ti t' i) := by
  apply v.depth_near h
  apply Gauge.Dom.of_le
  evt [v.good.α_mem] with a
  price only [(a i).1, (a i).2]

end Test.Valid

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
