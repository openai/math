module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Geometry of pulses [V] F2

Gauge estimates for active (audience) depths, audience size, and
scale factors. For pulse derivative bounds themselves see `PulseBounds`.

Active depth is comparable to radius, by homogeneity, since on the comoving
support range we have radius comparable to one. `StageLevel` uses box radius;
`StageScale` can use just angular radius.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance Price

open Set Filter Topology Cyl Wedge

variable {G : Gauge} {c : Config} {v : ℋ Rates}

theorem Good.wt_range {v : Rates} (h : Good c v) (i : Fin 3) :
    wt v i ∈ Icc (c.α / 2) 1 := /-impl-/ by
  refine ⟨?_, (h.weights.wt_mem i).2⟩
  cases i using Fin.cases with
  | zero => rw [wt_zero]; price only [h.α_small]
  | succ i => rw [wt_succ, αs_eq]; price only [h.α_bounds i, c.α_pos]

theorem Calibrated.wt_limited (h : Calibrated G c v) (i : Fin 3) :
    ordinary.Dom (wt v i) 1 := /-impl-/ by
  exact .of_le (h.good.mono fun hv => by
    obtain ⟨a, b⟩ := hv.weights.wt_mem i
    simpa [abs_of_pos a] using b)

theorem Calibrated.m_limited (h : Calibrated G c v) : ordinary.Dom (m v) 1 := /-impl-/ by
  have w (i : Fin 2) : ordinary.Dom (v.α i) 1 := by
    simpa only [wt_succ, αs_eq] using h.wt_limited i.succ
  unfold m Rates.s
  dominance! only [w 0, w 1, h.speed]

theorem Calibrated.gain_limited (h : Calibrated G c v) (w : Word) :
    ordinary.Dom (w.gain v) 1 := /-impl-/ by
  unfold Word.gain
  induction w with
  | nil => exact .zero
  | cons l w ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Gauge.Dom.add ?_ ih
    cases l with
    | mul i => exact h.wt_limited i
    | diff i => exact (h.wt_limited i).neg
    | prim => exact .refl

theorem Good.calibrated {v : Rates} (hv : Good c v) :
    Calibrated G c v := /-impl-/ by
  exact ⟨Ev.all hv, .const _, by dominance only [hv.pos]⟩

theorem Good.rho_sandwich {v : Rates} (h : Good c v) (θ : X 2) :
    rho v θ ^ (c.α / 2) ∈ uIcc 1 (len θ) := /-impl-/ by
  have z := h.weights.rho_compare θ
  rw [αs_eq] at z
  have ha (i) : c.α / 2 ≤ v.α i := by price only [c.α_pos, h.α_bounds i]
  have hp := h.weights.rho_nonneg θ
  have hb := (half_pos c.α_pos).le
  rw [mem_uIcc]
  rcases le_total 1 (rho v θ) with hu | hu
  · have hu' (i) := Real.rpow_le_rpow_of_exponent_le hu (ha i)
    exact .inl ⟨Real.one_le_rpow hu hb, (le_min (hu' 0) (hu' 1)).trans z.1⟩
  · have hu' (i) := Real.rpow_le_rpow_of_exponent_ge_of_imp hp hu (ha i)
      (fun _ h' => ((h.α_range i).1.ne' h').elim)
    exact .inr ⟨z.2.trans (max_le (hu' 0) (hu' 1)), Real.rpow_le_one hp hu hb⟩

theorem Calibrated.rho_dom (h : Calibrated G c v) {θ : ℋ (X 2)}
    (hθ : G.Dom θ 1) : G.Dom (rho v θ) 1 := /-impl-/ by
  have hp : Ev (0 ≤ rho v θ) := h.good.mono fun hv => hv.weights.rho_nonneg θ
  have hu : Ev (rho v θ ^ (c.α / 2) ≤ max 1 (len θ)) :=
    h.good.mono fun hv => (hv.rho_sandwich θ).2
  have hn : Ev (0 ≤ len θ) := Ev.all (len_nonneg _)
  have hl : Ev (len θ ≤ √(Fintype.card (Fin 2)) * ‖θ‖) := Ev.all (len_le _)
  dominance only [c.α_pos, hp, hu, hn, hl, hθ]

theorem Calibrated.rho_lo (h : Calibrated G c v) {θ : ℋ (X 2)}
    (hθ : G.Dom (1 : ℋ ℝ) ‖θ‖) : G.Dom (1 : ℋ ℝ) (rho v θ) := /-impl-/ by
  have hp : Ev (0 ≤ rho v θ) := h.good.mono fun hv => hv.weights.rho_nonneg θ
  have hu : Ev (min 1 ‖θ‖ ≤ rho v θ ^ (c.α / 2)) :=
    h.good.mono fun hv => (min_le_min_left 1 (norm_le_len θ)).trans (hv.rho_sandwich θ).1
  dominance only [c.α_pos, hp, hu, hθ]

theorem dil_locate {v : Rates} {t d : ℝ} {x : X 3} (hd : d = Real.exp (v.κ * t)) :
    dil v d (locate v t x) = x - focus := /-impl-/ by
  subst d; exact dil_dil_inv (Real.exp_pos _)

-- begin internal

private lemma locate_radii {v : Rates} {t d : ℝ} {x : X 3}
    (h : Good c v) (hd : d = Real.exp (v.κ * t)) :
    let y := locate v t x
    rho v (X.tail (x - focus)) = d * rho v (X.tail y) ∧
      boxRadius v (x - focus) = d * boxRadius v y := by
  intro y
  have ex : x - focus = dil v d y := (dil_locate hd).symm
  have hd' : 0 ≤ d := hd ▸ (Real.exp_pos _).le
  unfold boxRadius
  rw [ex, tail_dil, h.weights.rho_adil hd', mul_max_of_nonneg _ _ hd', dil_apply,
    wt_zero, Real.rpow_one, abs_mul, abs_of_nonneg hd']
  exact ⟨rfl, rfl⟩

private lemma stage_exp_bound (x : ℝ) : x ≤ Real.exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

-- end internal

namespace StageScale

variable {B : ℋ (Set (X 3))} {L t : ℋ ℝ} {x : ℋ (X 3)}
  (h : StageScale G c v L B)
include h

theorem rho_compare {y : ℋ (X 3)} (hy : Ev (y ∈ B)) :
    G.Dom (rho v (X.tail y)) 1 ∧ G.Dom (1 : ℋ ℝ) (rho v (X.tail y)) := /-impl-/ by
  exact ⟨h.toCalibrated.rho_dom ((h.limited_box y hy).mono_left (Ev.all (X.norm_tail_le y))),
    h.toCalibrated.rho_lo (h.off y hy)⟩

section
variable {n : ℋ ℤ} {d : ℋ ℝ} (hn : Ev (n ∈ audience B v L t x))
  (hd : Ev (d = depth v (n * L) t))
include hn hd

/-- An active depth is comparable to angular radius. -/
theorem depth_rho :
    G.Dom d (rho v (X.tail (x - focus))) ∧ G.Dom (rho v (X.tail (x - focus))) d := /-impl-/ by
  let y : ℋ (X 3) := locate v (t - n * L) x
  obtain ⟨a, b⟩ := h.rho_compare (y := y) hn
  have e : Ev (rho v (X.tail (x - focus)) = d * rho v (X.tail y)) := by
    evt [h.good, hd] with hv he
    exact (locate_radii hv he).1
  constructor <;> dominance only [a, b, e]

end

/-- Quantitative separation from origin follows from that from axis. -/
theorem level : StageLevel G c v L B := /-impl-/ by
  exact ⟨h.toCalibrated, h.pos, h.step, h.tight, h.limited_box,
    fun y hy => (h.off y hy).mono (by evt []; simpa using X.norm_tail_le y)⟩

end StageScale

theorem Calibrated.box_dom (h : Calibrated G c v) {y : ℋ (X 3)}
    (hy : G.Dom y 1) : G.Dom (boxRadius v y) 1 := /-impl-/ by
  have a := hy.mono_left (Ev.all (norm_le_pi_norm y 0))
  have b := h.rho_dom (hy.mono_left (Ev.all (X.norm_tail_le y)))
  exact a.abs_left.max b

theorem Calibrated.box_lo (h : Calibrated G c v) {y : ℋ (X 3)}
    (hy : G.Dom (1 : ℋ ℝ) ‖y‖) : G.Dom (1 : ℋ ℝ) (boxRadius v y) := /-impl-/ by
  have e : Ev (‖y‖ ≤ |y 0| ∨ ‖y‖ ≤ ‖X.tail y‖) := by
    evt []
    rw [← le_max_iff]
    simpa using le_of_eq (X.norm_cons (y 0) (X.tail y))
  have hp : Ev (0 ≤ rho v (X.tail y)) := h.good.mono fun g => g.weights.rho_nonneg _
  unfold boxRadius
  rcases Ev.or_iff.mp e with e | e
  · dominance! only [hy, e, hp]
  · have a := h.rho_lo (θ := X.tail y) (by dominance only [hy, e])
    dominance only [a, hp]

namespace StageLevel

variable {B : ℋ (Set (X 3))} {L t : ℋ ℝ} {x : ℋ (X 3)}
  (h : StageLevel G c v L B)
include h

section
variable {n : ℋ ℤ} {d : ℋ ℝ} (hn : Ev (n ∈ audience B v L t x))
  (hd : Ev (d = depth v (n * L) t))
include hn hd

/-- An active depth is comparable to (centered) box radius. -/
theorem depth_box :
    G.Dom d (boxRadius v (x - focus)) ∧ G.Dom (boxRadius v (x - focus)) d := /-impl-/ by
  let y : ℋ (X 3) := locate v (t - n * L) x
  have a := h.box_dom (h.limited_box y hn)
  have b := h.box_lo (h.off y hn)
  have e : Ev (boxRadius v (x - focus) = d * boxRadius v y) := by
    evt [h.good, hd] with hv he
    exact (locate_radii hv he).2
  constructor <;> dominance only [a, b, e]

theorem compare {j : ℋ ℤ} (hj : Ev (j ∈ audience B v L t x)) :
    G.Dom d (depth v (j * L) t) ∧ G.Dom (depth v (j * L) t) d := /-impl-/ by
  obtain ⟨a, b⟩ := h.depth_box hn hd
  obtain ⟨s, t⟩ := h.depth_box hj (Ev.all rfl)
  exact ⟨a.trans t, s.trans b⟩

theorem depth_dom (hx : G.Dom x 1) : G.Dom d 1 := /-impl-/ by
  exact (h.depth_box hn hd).1.trans (h.box_dom (hx.sub (.const focus)))

theorem displacement (i : Fin 3) :
    G.Dom ((x - focus) i) (d ^ wt v i) := /-impl-/ by
  let y : ℋ (X 3) := locate v (t - n * L) x
  have hy : G.Dom (y i) 1 := (h.limited_box y hn).mono_left (Ev.all (norm_le_pi_norm y i))
  have e : Ev (d ^ wt v i * y i = (x - focus) i) :=
    hd.mono fun he => congrFun (dil_locate he) i
  dominance only [e, hy]

end

/-- Index differences bounded, since depth ratio gets exponential in their size. -/
theorem width {i j : ℋ ℤ} (hi : Ev (i ∈ audience B v L t x))
    (hj : Ev (j ∈ audience B v L t x)) (hle : Ev (i ≤ j)) :
    G.Dom (j - (i : ℝ)) 1 := /-impl-/ by
  have e := (h.compare hi (Ev.all rfl) hj).1
  have hm := Ev.all (depth_mul v (i * L) (j * L) t)
  have hp := Ev.all (depth_pos v (j * L) t)
  have hd : G.Dom (depth v (i * L) (j * L)) 1 := by dominance only [e, hm, hp]
  have hlo : Ev (0 ≤ v.κ * ((j : ℝ) - i) * L) := by
    evt [hle, h.good, h.pos] with he hv hl
    exact mul_nonneg (mul_nonneg hv.pos.le (sub_nonneg.mpr (by exact_mod_cast he))) hl.le
  have hu : Ev (v.κ * ((j : ℝ) - i) * L ≤ depth v (i * L) (j * L)) := by
    evt []
    rw [mul_assoc, sub_mul]
    exact stage_exp_bound _
  dominance only [hd, hlo, hu, h.speed, h.step]

/-- Gauge bound on cardinality. -/
theorem card_bound {S : ℋ (Finset ℤ)}
    (hS : Ev ((S : Set ℤ) ⊆ audience B v L t x)) :
    G.Dom (S.card : ℋ ℝ) 1 := /-impl-/ by
  by_cases hs : Ev (S = ∅)
  · exact Gauge.Dom.zero.congr (hs.mono fun e => by simp [e])
  have hp : Ev (∃ i j : ℤ,
      i ∈ audience B v L t x ∧ j ∈ audience B v L t x ∧ i ≤ j ∧ (S.card : ℝ) ≤ j - (i : ℝ) + 1) := by
    evt [hS, Ev.not_iff.mpr hs] with hS hs
    have he := Finset.nonempty_iff_ne_empty.mpr hs
    have hle := S.min'_le _ (S.max'_mem he)
    refine ⟨_, _, hS (S.min'_mem he), hS (S.max'_mem he), hle, ?_⟩
    have hb : S ⊆ Finset.Icc (S.min' he) (S.max' he) :=
      fun x hx => Finset.mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
    have hc := Finset.card_le_card hb
    rw [Int.card_Icc] at hc
    have h' : (S.card : ℤ) ≤ S.max' he - S.min' he + 1 := by omega
    exact_mod_cast h'
  obtain ⟨i, hp⟩ := Ev.exists_iff.mp hp
  obtain ⟨j, hp⟩ := Ev.exists_iff.mp hp
  simp only [Ev.and_iff] at hp
  obtain ⟨hi, hj, he, hc⟩ := hp
  refine ((h.width hi hj he).add .refl).mono_left ?_
  evt [hc] with hc
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hc.trans (le_abs_self _)

end StageLevel

/-! ## Variable exponents and pulse costs

The exponents have ordinary bounds at calibrated rates. So positive
depths comparable in gauge stay comparable on raising to these powers.
`power_small`, `power_anti`, `power_mono` give variants used in other files.
-/
namespace Radio

open Gauge

section Powers

variable {d e r s : ℋ ℝ}

lemma pos_power (hd : Ev (0 < d)) (r : ℋ ℝ) : Ev (0 < d ^ r) := /-impl-/
  hd.mono fun h => Real.rpow_pos_of_pos h _

lemma power_small (hd : Ev (0 < d)) (hd₁ : G.Dom d 1) (hr : ordinary.Dom r 1)
    (hl : Ev (0 ≤ r) ∨ G.Dom (1 : ℋ ℝ) d) :
    G.Dom (d ^ r) 1 := /-impl-/ by
  obtain ⟨C, hC⟩ := hr
  have hb : Ev (|r| ≤ |C|) := hC.mono fun h => by
    simpa using h.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))
  by_cases h' : Ev (1 ≤ d)
  · have hm : Ev (d ^ r ≤ d ^ |C|) := by
      evt [hb, h'] with h h'
      exact Real.rpow_le_rpow_of_exponent_le h' ((le_abs_self r).trans h)
    dominance only [hd, hd₁, hm, pos_power hd r]
  have he : Ev (d ≤ 1) := (Ev.not_iff.mpr h').mono fun h => le_of_not_ge h
  rcases hl with hr | h
  · have hm : Ev (d ^ r ≤ 1) := by
      evt [he, hd, hr] with h hp hr
      exact Real.rpow_le_one hp.le h hr
    dominance only [hm, pos_power hd r]
  · have hm : Ev (d ^ r ≤ d ^ (-|C|)) := by
      evt [hb, he, hd] with hb he hp
      exact Real.rpow_le_rpow_of_exponent_ge hp he (abs_le.mp hb).1
    dominance only [hd, h, hm, pos_power hd r]

lemma power_anti (hd : Ev (0 < d)) (hd₁ : G.Dom d 1)
    (hr : ordinary.Dom r 1) (hs : ordinary.Dom s 1) (hle : Ev (s ≤ r)) :
    G.Dom (d ^ r) (d ^ s) := /-impl-/ by
  have h := power_small hd hd₁ (hr.sub hs) (.inl (hle.mono fun h => sub_nonneg.mpr h))
  have e := hd.mono fun h => Real.rpow_sub h r s
  dominance! only [h, e, pos_power hd s]

lemma power_mono (hd : Ev (0 < d)) (he : Ev (0 < e)) (h : G.Dom d e)
    (hr : ordinary.Dom r 1) (hl : Ev (0 ≤ r) ∨ G.Dom e d) :
    G.Dom (d ^ r) (e ^ r) := /-impl-/ by
  have hp : Ev (0 < d / e) := by evt [hd, he] with h h'; exact div_pos h h'
  have hb : G.Dom ((d / e) ^ r) 1 :=
    power_small hp (by dominance only [h, hd, he]) hr
      (hl.imp_right fun h => by dominance only [h, hd, he])
  have hm : Ev ((d / e) ^ r = d ^ r / e ^ r) := by
    evt [hd, he] with h h'; exact Real.div_rpow h.le h'.le _
  dominance only [hb, hm, pos_power he r]

end Powers

/-- Pay for polynomial losses in relative time with arbitrarily small depth loss,
at gauge-bounded depths. -/
lemma time_loss {v : ℋ Rates} {t d : ℋ ℝ}
    (hg : Calibrated G c v) (hd : Ev (d = Real.exp (v.κ * t))) (hd₁ : G.Dom d 1)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    G.Dom ((1 + |t|) ^ n) (d ^ (-ε)) := /-impl-/ by
  have hp : Ev (0 < d) := hd.mono fun h => h ▸ Real.exp_pos _
  by_cases hn : n = 0
  · subst n; dominance only [hd₁, hp, hε]
  let δ := ε / (n : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have ha : Ev (|v.κ * t * δ| ≤ max (d ^ δ) (d ^ (-δ))) := by
    evt [hd] with e
    rw [e, ← Real.exp_mul, ← Real.exp_mul, mul_neg]
    rw [abs_eq_max_neg]
    exact max_le_max (stage_exp_bound _) (stage_exp_bound _)
  have ht : G.Dom (1 + |t|) (d ^ (-δ)) := by
    dominance only [ha, hp, hδ, hd₁, hg.speed]
  have he : (n : ℝ) * δ = ε := by unfold δ; field_simp
  dominance only [hp, ht, he]

section Costs

variable {v : ℋ Rates} (hg : Calibrated G c v)
    {d : ℋ ℝ} (hd : Ev (0 < d))

lemma pulseCost_zero (v : Rates) (d R : ℝ) : pulseCost v d R 0 = R := /-impl-/ by
  simp [pulseCost]

lemma pulseCost_succ (v : Rates) (d R : ℝ) (i : Fin 3) :
    pulseCost v d R i.succ = R * d ^ (-wt v i) := /-impl-/ by simp [pulseCost]

include hg hd

lemma pulseCost_compare {e : ℋ ℝ} (he : Ev (0 < e))
    (h : G.Dom d e) (i : Fin 4) (R : ℋ ℝ) :
    G.Dom (pulseCost v e R i) (pulseCost v d R i) := /-impl-/ by
  cases i using Fin.cases with
  | zero => simpa only [pulseCost_zero] using Dom.refl
  | succ i =>
    have hw : Ev (0 ≤ wt v i) := hg.good.mono fun g => (g.weights.wt_mem i).1.le
    have hp := power_mono hd he h (hg.wt_limited i) (.inl hw)
    have hd' := hd.mono fun h => Real.rpow_neg h.le (wt v i)
    have he' := he.mono fun h => Real.rpow_neg h.le (wt v i)
    simp only [pulseCost_succ]
    dominance only [hp, hd', he', pos_power hd (wt v i)]

variable (hd₁ : G.Dom d 1)
include hd₁

lemma pulseCost_lower (i : Fin 4) (R : ℋ ℝ) :
    G.Dom R (pulseCost v d R i) := /-impl-/ by
  have h := pulseCost_compare hg hd (Ev.all zero_lt_one) hd₁ i R
  refine Dom.trans ?_ h
  cases i using Fin.cases <;>
    simpa only [pulseCost_zero, pulseCost_succ, Real.one_rpow, mul_one] using Dom.refl

lemma wt_floor (i : Fin 3) : G.Dom d (d ^ wt v i) := /-impl-/ by
  have hw : Ev (wt v i ≤ 1) := hg.good.mono fun g => (g.weights.wt_mem i).2
  simpa using power_anti hd hd₁ (.const 1) (hg.wt_limited i) hw

end Costs

end Radio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
