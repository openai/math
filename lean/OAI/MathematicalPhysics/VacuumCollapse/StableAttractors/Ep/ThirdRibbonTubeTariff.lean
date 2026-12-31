module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCatalog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

/-!
# Quantitative hierarchy for tube construction

Utility lemmas for the hierarchy of ribbon prices, for `Fleck`
(power-small), station rates, and centered time scales.

This includes `Tariff.span`, verification of the solver's scale hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section

open scoped Dominance Price

open Ribbon Set Filter

/-! ## Power-small distances -/

namespace Fleck

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y z : ℋ E} {a b : ℋ F}

theorem not_lo (h : Fleck x y) : ¬ K.Lo 0 (x - y) := by
  unfold Fleck at h
  dominance

theorem of_not_lo (h : ¬ K.Lo 0 (x - y)) : Fleck x y := by
  unfold Fleck
  dominance

theorem of_eq (h : Ev (x = y)) : Fleck x y := by
  have : Ev (x - y = 0) := by evt [h]; rw [h]; exact sub_self _
  exact of_not_lo (by dominance only [this])

theorem refl (x : ℋ E) : Fleck x x := of_eq (by evt []; rfl)

theorem cv (h : Fleck x y) : Cv (x - y) 0 :=
  cv_zero_iff.mpr (by dominance only [h.not_lo])

theorem ev (h : Fleck x y) {c : ℝ} (hc : 0 < c) : Ev (‖x - y‖ < c) := by
  dominance only [h.not_lo, hc]

theorem dom (h : Fleck x y) (h' : K.g.Dom (a - b) ‖x - y‖) : Fleck a b :=
  of_not_lo (by dominance only [h.not_lo, h'])

theorem of_le (h : Fleck x y) (h' : Ev (‖a - b‖ ≤ ‖x - y‖)) : Fleck a b :=
  h.dom (by dominance only [h'])

theorem symm (h : Fleck x y) : Fleck y x :=
  h.of_le (by evt []; exact le_of_eq (norm_sub_rev ..))

theorem trans (h : Fleck x y) (i : Fleck y z) : Fleck x z := by
  have : Ev (x - z = (x - y) + (y - z)) := by evt []; abel
  exact of_not_lo (by dominance only [this, h.not_lo, i.not_lo])

theorem zero_iff : Fleck x 0 ↔ ¬ K.Lo 0 x := by
  have : Fleck x 0 ↔ ¬ K.Lo 0 (x - 0) := ⟨not_lo, of_not_lo⟩
  simpa only [sub_zero]

theorem diff_zero (h : Fleck x y) : Fleck (x - y) 0 :=
  zero_iff.mpr h.not_lo

theorem neg (h : Fleck x y) : Fleck (-x) (-y) := by
  have : Ev (-x - -y = -(x - y)) := by evt []; abel
  exact of_not_lo (by dominance only [this, h.not_lo])

theorem add {w : ℋ E} (h : Fleck x y) (i : Fleck z w) : Fleck (x + z) (y + w) := by
  have : Ev (x + z - (y + w) = (x - y) + (z - w)) := by evt []; abel
  exact of_not_lo (by dominance only [this, h.not_lo, i.not_lo])

theorem sub {w : ℋ E} (h : Fleck x y) (i : Fleck z w) : Fleck (x - z) (y - w) := by
  simp only [sub_eq_add_neg]
  exact h.add i.neg

theorem norm (h : Fleck x y) : Fleck ‖x‖ ‖y‖ :=
  h.of_le (by evt []; exact abs_norm_sub_norm_le ..)

theorem smul_left [NormedSpace ℝ E] {r : ℋ ℝ} (h : Fleck x y) (hr : K.Bd 0 r) :
    Fleck (r • x) (r • y) := by
  have : Ev (r • x - r • y = r • (x - y)) := by evt []; rw [smul_sub]
  exact h.dom (by dominance only [this, hr])

theorem bd (h : Fleck x y) (hy : K.Bd 0 y) : K.Bd 0 x := by
  dominance only [h.not_lo, hy]

theorem cv_of (h : Fleck x y) {c : E} (hy : Cv y c) : Cv x c := by
  refine Cv.congr_ev ?_ (show Ev ((x - y) + y = x) by evt []; exact sub_add_cancel _ _)
  simpa only [zero_add] using Tendsto.add h.cv hy

theorem bounded (h : Fleck x y) (hy : ordinary.Dom y 1) :
    ordinary.Dom x 1 := by
  dominance only [h.not_lo, hy]

theorem seg [NormedSpace ℝ E] (h : Fleck x y)
    (hz : Ev (z ∈ segment ℝ x y)) : Fleck z x :=
  h.symm.of_le (hz.mono fun h => norm_sub_le_of_mem_segment h)

theorem pair (h : Fleck x y) (i : Fleck a b) :
    Fleck (x, a) (y, b) := by
  have : Ev (‖(x, a) - (y, b)‖ = max ‖x - y‖ ‖a - b‖) := by evt []; rfl
  exact of_not_lo (by dominance only [this, h.not_lo, i.not_lo])

theorem fst {p q : ℋ (E × F)} (h : Fleck p q) : Fleck p.1 q.1 :=
  h.of_le (by evt []; exact le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖)

theorem snd {p q : ℋ (E × F)} (h : Fleck p q) : Fleck p.2 q.2 :=
  h.of_le (by evt []; exact le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖)

variable {ι : Type} [Fintype ι] {f g : ℋ (ι → E)}

theorem coord (h : Fleck f g) (i : ℋ ι) : Fleck (f i) (g i) :=
  h.of_le (by evt []; exact norm_le_pi_norm (f - g) i)

theorem pi (h : ∀ i : ι, Fleck (f i) (g i)) : Fleck f g := by
  cases isEmpty_or_nonempty ι
  · exact of_eq (by evt []; funext i; exact isEmptyElim i)
  obtain ⟨i, hi⟩ : ∃ i : ι, Ev (‖f i - g i‖ = ‖f - g‖) :=
    Ev.exists_finite.mp (.all (IsGreatest.pi_norm (f - g)).1)
  exact (h i).of_le (hi.mono fun h => h.ge)

theorem tail {n : ℕ} {x y : ℋ (X (n + 1))} (h : Fleck x y) :
    Fleck x.tail y.tail :=
  pi fun i => h.coord i.succ

theorem cons {n : ℕ} {x y : ℋ (X n)} {t u : ℋ ℝ}
    (h : Fleck t u) (i : Fleck x y) : Fleck (X.cons t x) (X.cons u y) := by
  refine pi fun k => ?_
  cases k using Fin.cases
  · simpa only [X.cons, Fin.cons_zero]
  · simpa only [X.cons, Fin.cons_succ] using i.coord _

end Fleck

/-! ## Rates and span -/

namespace Tariff

theorem early (c : ℝ) : Ev (-(Real.log K.val) ^ 2 ≤ c) := by
  have : Ev (1 - c ≤ Real.log K.val) := K.log_tendsto.eventually (eventually_ge_atTop _)
  evt [this]
  price

theorem early_bd : K.Bd 0 (-(Real.log K.val) ^ 2) := by
  dominance only [K.log_mag]

variable [Epoch]

theorem lens (a : ℋ Port) : Ev (lensPrice a ∈ Icc 0.80 0.98) := by
  evt []
  unfold lensPrice
  split <;> price

theorem early_negl (pos : 0 < rates.κ) :
    K.Negl (Real.exp (rates.κ * (-(Real.log K.val) ^ 2))) := by
  intro p
  have hl : Ev (-p / rates.κ ≤ Real.log K.val) :=
    K.log_tendsto.eventually (eventually_ge_atTop _)
  have hb : Ev (Real.exp (rates.κ * (-(Real.log K.val) ^ 2)) ≤ K.val ^ p) := by
    evt [hl]
    rw [Real.rpow_def_of_pos K.pos, Real.exp_le_exp]
    price only [(div_le_iff₀ pos).mp hl, Real.log_pos K.one_lt]
  dominance only [hb]

section
variable (good : Source.Good cfg rates)
include good

theorem alpha (i : Fin 2) : rates.α i ∈ Icc 0 0.1 := by
  have h : 0 < cfg.α ∧ cfg.α < 0.001 := by
    unfold Source.Config.α
    price only [good.many]
  price only [good.near i, h]

theorem many : 10 ^ 10 ≤ Source.m rates := by
  have := good.reg
  unfold Source.Config.W at this
  unfold Source.m
  push_cast at this
  price! only [this, good.many, good.deep, alpha good 0, alpha good 1]

end

variable {h R : ℋ ℝ}

theorem waist_pos (h : ℋ ℝ) : Ev (0 < waist h) := by
  evt []
  price only [H.pos]

theorem waist_bounds (hh : Ev (h ∈ Icc 0.80 0.98)) :
    Ev (H.val ^ (-0.98 : ℝ) ≤ waist h ∧ waist h ≤ H.val ^ (-0.80 : ℝ)) := by
  evt [hh]
  price +logs only [H.one_lt, hh]

theorem waist_bd (hh : Ev (h ∈ Icc 0.80 0.98)) : H.Bd (-0.8) (waist h) := by
  dominance only [(waist_bounds hh).mono (fun hh => hh.2), waist_pos h]

theorem waist_lo (hh : Ev (h ∈ Icc 0.80 0.98)) : H.Lo (-0.98) (waist h) := by
  dominance only [(waist_bounds hh).mono (fun hh => hh.1)]

theorem salt_pos : Ev (0 < salt) := by
  evt []
  unfold salt
  price only [H.pos]

theorem small_salt : Fleck salt 0 :=
  Fleck.zero_iff.mpr (by unfold salt; dominance only [Epoch.tiny_pos 16400000])

theorem narrow : Fleck shutter 0 :=
  Fleck.zero_iff.mpr (by dominance only [show 0 < dr from Epoch.tiny_pos _])

theorem width : Fleck (R0 ^ (-0.1 : ℝ)) 0 :=
  Fleck.zero_iff.mpr (by dominance only [show 0 < σ0 from Epoch.tiny_pos _])

variable [Ladder]

theorem caps : Ev (1 < R0 ∧ R0 < RI ∧ RI < RX) := by
  evt []
  price +logs only [H.one_lt]

theorem span (good : Source.Good cfg rates) (hh : Ev (h ∈ Icc 0.80 0.98))
    (hr : Ev (RI ≤ R ∧ R ≤ RX)) : GoodSpan K (ribbonSpan h) R where
  lo_small := early_bd
  lo_deep := early_negl good.pos
  m_bound := cv_const.dom
  m_large := Ev.all (many good)
  κ_bound := cv_const.dom
  κ_lower := ⟨_, good.pos, Ev.all (le_refl _)⟩
  α_mem := Ev.all (alpha good)
  pos := by
    evt [hr]
    dsimp only [ribbonSpan]
    price +logs only [H.one_lt, hr]
  r_small := Fleck.zero_iff.mp narrow
  ℓ_inv := by
    change K.Modt (waist h)⁻¹
    dominance only [waist_lo hh]
  sep1 := by
    evt []
    dsimp only [ribbonSpan]
    price +logs only [H.one_lt]
  sep2 := by
    evt []
    dsimp only [ribbonSpan]
    price +logs only [H.one_lt]
  sep3 := by
    evt [hr]
    dsimp only [ribbonSpan]
    price +logs only [H.one_lt, hr]
  sep4 := by
    evt [hh, hr]
    dsimp only [ribbonSpan]
    price +logs only [H.one_lt, hh, hr]

end Tariff

/-! ## Clocks and depth ratios -/

namespace Frost

variable {A : ℋ Rail} {t u : ℋ ℝ}

theorem iff : Frost A t ↔ Fleck (A.c.s.d t) 0 := by
  unfold Frost Fleck
  simp only [sub_zero]
  constructor <;> intro h <;> dominance

theorem depth (h : Frost A t) : Fleck (A.c.s.d t) 0 := iff.mp h

theorem mono (h : Frost A t) (hk : Ev (0 ≤ A.c.s.κ)) (hu : Ev (u ≤ t)) :
    Frost A u := by
  refine iff.mpr (h.depth.of_le ?_)
  evt [hk, hu]
  unfold Span.d
  price +logs

theorem ratio_eq : Ev (A.c.s.d u = Real.exp (A.c.s.κ * (u - t)) * A.c.s.d t) := by
  evt []
  unfold Span.d
  rw [← Real.exp_add]
  congr 1
  ring

theorem near (h : Frost A t) (hk : ordinary.Dom A.c.s.κ 1)
    (hu : ordinary.Dom (u - t) 1) : Frost A u := by
  obtain ⟨c, hc⟩ := (show ordinary.Dom (A.c.s.κ * (u - t)) 1 by dominance).exists_cv
  have he := (hc.post Real.continuous_exp.continuousAt).dom
  have hr := ratio_eq (A := A) (u := u) (t := t)
  exact iff.mpr (Fleck.zero_iff.mpr (by dominance only [he, hr, Fleck.zero_iff.mp h.depth]))

theorem zero : ¬ Frost A 0 := by
  unfold Frost Span.d
  simp only [mul_zero, Real.exp_zero, not_not]
  dominance

theorem not_of_finite (hk : ordinary.Dom A.c.s.κ 1)
    (hu : ordinary.Dom u 1) : ¬ Frost A u :=
  fun h => zero (h.near hk (by dominance))

theorem lt (h : Frost A t) (hp : Ev (0 ≤ A.c.s.κ)) (hk : ordinary.Dom A.c.s.κ 1)
    (hu : ordinary.Dom u 1) : Ev (t < u) := by
  rw [← not_not (a := Ev _), ← Ev.not_iff]
  push Not
  exact fun hc => not_of_finite hk hu (h.mono hp hc)

end Frost

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
