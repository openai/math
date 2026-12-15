module

public import OAI.NumberTheory.Beal.Calibration.TreeDefinitions
public import OAI.NumberTheory.Beal.Calibration.TaperDefinitions

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A : Type}

open Filter OAI.NumberTheory.Transcendence.Arith

/-- Sharp selection target. -/
@[expose] def Selection (s : Input K) (C : TestPrice K) : Prop :=
  ∀ (D : ℕ), 1 < D → 1 ≤ log D → ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ g : Rate in atTop, ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (base : ℝ), Sharp S C D g ε base

variable {U t : ℝ}

private def gap (s : Input K) (t : ℝ) (v : FinPlace K) : ℝ :=
  finrank ℚ K * (2 * s.band.len * t + (s.flag v).w * s.S v)

section Algebra

variable {q : ℕ} [Fintype A] {S : State s q A} {base : ℝ}

/-- Rebate-adjusted cost of new markers. -/
private def markers (S : State s q A) (t : ℝ) : ℝ :=
  2 * finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - t)

/-- Predicted increment for the pure move. -/
private def target (S : State s q A) (U t : ℝ) : ℝ :=
  S.b * (Fintype.card (XCoord s.m) * U + 2 * t) +
  (U-t) * finrank ℚ K * s.j + markers S t

private theorem lower [Nonempty A] (h : Sharp S C D g ε base)
    (pol : Polar s C) (T : Trans s) (m : ℕ)
    (hD : (D^2) ≠ 0) (hdvd : m * T.N ∣ D^2)
    (ht : 0 ≤ t) (htu : t ≤ U) (hU : g.r 12000 + U ≤ g.r 500000)
    (htaper :
      S.resNet C (.pure s U t) m (g.r 500000) + markers S t - g.r (-10000) ≤
        S.cost C (S.pureTest U t))
    (V : (Act.neg s U t T).Vol (-2 * log D))
    (hp : V.pred ≤ (U-t) * finrank ℚ K * (2 * log T.N - s.j) + ε / 7)
    (hm : (Move.neg V).Small g)
    (he : g.r (-1500) ≤ ε / 7) :
    base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7) := by
  have : NeZero q := ⟨((g.n_pos _).trans_le h.q_lo).ne'⟩
  have hpol := pol S U t T m (D^2) (g.r 500000) ht htu
    (fun a => (add_le_add_left (h.d_bounds a).2 U).trans hU) hD hdvd
  have hn := h.upper _ hm
  simp only [Move.test, Move.charge, Move.neg, Bool.false_eq_true, ite_false, Act.neg_h,
    Finset.sum_neg_distrib, Act.pure_h_sum] at hn
  have e : g.r (-10000) ≤ g.r (-1500) := g.r_strictMono.monotone (by decide)
  unfold target
  linear_combination 2*h.lower + hpol + hn + hp + htaper + 4*he + e

private theorem pure_charge (htu : t ≤ U)
    (V : (Act.pure s U t).Vol (-2 * log D))
    (hp : V.pred = (U-t) * finrank ℚ K * s.j) :
    (Move.pure htu V).charge S = target S U t := by
  rw [target, markers]
  simp only [Move.charge, Move.pure, ite_true, Act.pure_h_sum, hp]

private theorem minus (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7))
    (he : g.r (-1500) ≤ ε / 7)
    (w : ℝ) (ht : t - w ≤ U)
    (V : (Act.pure s U (t - w)).Vol (-2 * log D))
    (hp : V.pred = (U-(t-w)) * finrank ℚ K * s.j)
    (hm : (Move.pure ht V).Small g) :
    S.cost C (S.pureTest U (t - w)) ≤
      S.cost C (S.pureTest U t) -
        w * (2 * S.b - finrank ℚ K * (s.j + 2 * s.band.len)) + ε := by
  have hh := h.upper _ hm
  rw [pure_charge _ V hp] at hh
  change S.cost C (S.pureTest U (t - w)) ≤ _ at hh
  unfold target markers at hh hl
  linear_combination hh + hl + 2*he + (g.r_pos (-1500)).le

private theorem pureBare (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7))
    (htu : t ≤ U)
    (V : (Act.pure s U t).Vol (-2 * log D))
    (hp : V.pred = (U-t) * finrank ℚ K * s.j)
    (hm : (Move.pure htu V).Small g)
    (hg : g.r 30000 + 5 * (ε / 7) ≤ g.r 40000) :
    S.cost C (S.taps (.pure s U t)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000 := by
  have hh := h.bare _ hm rfl
  rw [pure_charge _ V hp] at hh
  change S.cost C (S.taps (.pure s U t)) ≤ _ at hh
  linear_combination hh + hl + hg

private theorem idle (h : Sharp S C D g ε base)
    (he : g.r (-1500) ≤ ε / 7)
    (hm : (Move.idle s D).Small g) :
    S.cost C (S.oldMarks + S.taps .idle) +
        S.resCost .idle (D^2) (g.r 500000) ≤
      S.cost C (S.oldMarks + S.taps .idle + S.reserve .idle (D^2) (g.r 500000)) + ε := by
  have hl := h.lower
  have hh := h.upper _ hm
  have hid : (Move.idle s D).charge S = 0 := by
    simp only [Move.charge, Move.idle, Bool.false_eq_true, ite_false, Act.idle_pred]
    simp [Act.idle]
  rw [hid] at hh
  change S.cost C (S.oldMarks + S.taps .idle) ≤ _ at hh
  unfold State.resNet at hl
  linear_combination hh + hl + 7*he + 5*(g.r_pos (-1500)).le

private theorem mixed (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7))
    (he : g.r (-1500) ≤ ε / 7)
    (v : FinPlace K)
    (ht : 0 ≤ t - (s.flag v).w / 2) (htu : t + (s.flag v).w / 2 ≤ U)
    (V : (Act.mix s U t v).Vol (-2 * log D))
    (hp : V.pred ≤ (U-t) * finrank ℚ K * s.j +
      finrank ℚ K * (s.flag v).w * s.S v + ε / 7)
    (hm : (Move.mix ht htu V).Small g)
    (hg : g.r 30000 + (gap s t v + 6 * (ε / 7)) ≤ g.r 40000) :
    S.cost C (S.mixTest U t v) ≤ S.cost C (S.pureTest U t) + gap s t v + ε ∧
    S.cost C (S.taps (.mix s U t v)) ≤ S.cost C (S.pureTest U t) - S.budget + g.r 40000 := by
  have hv : (Move.mix ht htu V).charge S ≤ target S U t + gap s t v + ε / 7 := by
    unfold target markers gap
    simp only [Move.charge, Move.mix, Act.mix_h_sum, ite_true]
    linear_combination hp
  constructor
  · have hh := h.upper _ hm
    change S.cost C (S.mixTest U t v) ≤ _ at hh
    linear_combination hh + hv + hl + he
  · have hh := h.bare _ hm rfl
    change S.cost C (S.taps (.mix s U t v)) ≤ _ at hh
    linear_combination hh + hv + hl + hg

end Algebra

private theorem absorb {i j : ℤ} (x : ℝ) (hi : 1 ≤ i) (hij : i < j) :
    ∀ᶠ g : Rate in atTop, g.r i + x ≤ g.r j := by
  filter_upwards [Rate.big_r x, Rate.big_r 2] with g hx h2
  calc g.r i + x
    _ ≤ g.r i + g.r i := add_le_add le_rfl (hx.trans (g.r_strictMono.monotone hi))
    _ = g.r i * 2 := (mul_two _).symm
    _ ≤ g.r i * g.r 1 := mul_le_mul_of_nonneg_left h2 (g.r_pos _).le
    _ ≤ g.r j := by rw [← g.r_add]; exact g.r_strictMono.monotone (by omega)

private theorem multiple {P : ℕ → Prop} {m : ℕ} (hm : 0 < m) (h : ∀ᶠ d in atTop, P d) :
    ∃ D : ℕ, m ∣ D ∧ 1 < D ∧ 1 ≤ log D ∧ P D := by
  have hl : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨d,hd⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 1).and ((hl.eventually (eventually_ge_atTop 1)).and h))
  exact ⟨m*d, dvd_mul_right .., hd (m*d) (Nat.le_mul_of_pos_left _ hm)⟩

theorem calibration_of_selection (sel : Selection s C) (mv : MovesAPI s) (pol : Polar s C)
    (tap : Taper s C.cost) : Calibrated s C := by
  intro U t hwt htu hv hva small M hM
  have ht : 0 ≤ t := (s.band.width_pos.trans hwt).le
  have hw := (sub_le_self t s.band.width_pos.le).trans htu.le
  have h₁ := fun v => sub_nonneg.mpr (hv v).le
  have h₂ := fun v => (hva v).le
  refine .of_forall fun r => ?_
  let ε := r.r (-500)
  have hε : 0 < ε := r.r_pos _
  have hε' : ε ≤ 1 := r.r_zero ▸ r.r_strictMono.monotone (by decide)
  have he : 0 < ε / 7 := by positivity
  -- Choose a negative move and a taper modulus; then the width step.
  obtain ⟨T,hT⟩ := mv.neg U t _ ht htu.le he
  obtain ⟨p,hp,htap⟩ := tap
  obtain ⟨D,hD,hD1,hDl,hMix⟩ := multiple
      (Nat.mul_pos hM (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hp) 2) T.pos))
      (eventually_all.mpr (fun v : ↥small => mv.mix U t v _ (h₁ v) (h₂ v) he))
  choose V hV using hMix
  obtain ⟨N,hN⟩ := hT (-2 * log D)
  obtain ⟨P,hP⟩ := mv.pure U t ht htu.le (-2 * log D)
  obtain ⟨B,hB⟩ := mv.pure U _ (sub_nonneg.mpr hwt.le) hw (-2 * log D)
  -- All required moves are fixed before g.
  filter_upwards [sel D hD1 hDl ε hε, htap, Rate.small he, Rate.big_r U,
    absorb U (by decide : (1:ℤ) ≤ 12000) (by decide : (12000:ℤ) < 500000),
    (Move.idle s D).small_eventually, (Move.neg N).small_eventually,
    (Move.pure htu.le P).small_eventually, (Move.pure hw B).small_eventually,
    absorb (i := 30000) (j := 40000) (5 * (ε / 7)) (by decide) (by decide),
    eventually_all.mpr (fun v : ↥small =>
      ((Move.mix (h₁ v) (h₂ v) (V v)).small_eventually).and
       (absorb (i := 30000) (j := 40000) (gap s t v + 6 * (ε / 7)) (by decide) (by decide)))]
    with g hs htap' he' hU hU' i n p' b hb m
  have herr : g.r (-1500) ≤ ε / 7 := (g.r_strictMono.monotone (by decide)).trans he'
  have hpos : 0 < D^2 := pow_pos (Nat.zero_lt_one.trans hD1) _
  have hdvd : p^2 * T.N ∣ D := (dvd_mul_left ..).trans hD
  have hdvdp : p ∣ D := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _) hdvd
  obtain ⟨q,A,f,ne,S,base,h⟩ := hs
  refine ⟨q,A,f,ne,S,D^2,hpos,dvd_pow ((dvd_mul_right ..).trans hD) (by decide),?_⟩
  -- Match the polar lower bound with markers using tapering.
  have hδ : ∃ n : ℕ, (p : 𝓞 K) ∣ S.P.stage.δ ^ n := by
    obtain ⟨k,hk⟩ := h.dvd_pow
    exact ⟨k,(Nat.cast_dvd_cast hdvdp).trans hk⟩
  have hl := lower h pol T (p^2) hpos.ne' (dvd_pow hdvd (by decide)) ht htu.le hU'
    (htap' p hp dvd_rfl S hε' h.toRegular hδ ht htu.le
      (hU.trans (g.r_strictMono.monotone (by decide))))
    N hN n herr
  have hm := fun v : ↥small =>
    mixed h hl herr v (h₁ v) (h₂ v) (V v) (hV v) (m v).1 (m v).2
  exact ⟨h.toRegular, minus h hl herr _ hw B hB b, fun v hv => (hm ⟨v,hv⟩).1,
    pureBare h hl htu.le P hP p' hb, fun v hv => (hm ⟨v,hv⟩).2, idle h herr i⟩

end OAI.NumberTheory.Beal.Calibration.Tree
