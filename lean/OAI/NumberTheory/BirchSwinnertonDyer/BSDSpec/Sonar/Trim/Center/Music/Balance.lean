module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Music.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment.API

/-!
# Energy profile of the Toeplitz coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Sonar.Trim.Center.Music

open Abelian Choir Filter Set Real
open scoped Topology ComplexConjugate
open Recovery Matrix


lemma Q_pos : 0 < Moment.Q := zero_lt_one.trans_le Moment.diagonals.one_le_Q
lemma P_pos : 0 < Moment.P := Q_pos.trans_le Moment.diagonals.Q_le_P
lemma fee_pos : 0 < Moment.fee := mul_pos (by positivity) P_pos
lemma dial_pos : 0 < dial := sqrt_pos.mpr (mul_pos (by norm_num) Q_pos)
lemma dial_sq : dial^2 = 6 * Moment.Q := sq_sqrt (by have := Q_pos; positivity)

abbrev Grid (R : ℝ) := Fin (Moment.d R (L R))
abbrev Sheet (R : ℝ) := Sq (Moment.d R (L R))

def amp (R Y t : ℝ) : ℂ := Complex.exp (-Complex.I*Y*t) / (↑(dial * L R) : ℂ)

def level (R Y : ℝ) (p : Site) : ℂ :=
  amp R Y (log (q p)) * ↑(-log (q p) / sqrt (q p))

variable {R : ℝ} {I : Type} [Fintype I] {X : I → Voice}

lemma amp_norm (h : Wide R) (Y t : ℝ) : ‖amp R Y t‖ = 1/(dial * L R) := by
  simp [amp, Complex.norm_exp, abs_of_pos h.Lpos, abs_of_pos dial_pos]

lemma level_norm (h : Wide R) (Y : ℝ) (p : Site) :
    ‖level R Y p‖ ^ 2 = toll R p / dial^2 := by
  rw [level, norm_mul, mul_pow, amp_norm h, Complex.norm_real, norm_eq_abs, sq_abs,
    div_pow (-_), neg_sq, sq_sqrt (q_pos p).le, toll, weight, pitch]
  ring

lemma pitch_pos (h : Wide R) (p) : 0 < pitch R p := div_pos (log_pos p) h.Lpos

lemma level_ne (h : Wide R) (Y : ℝ) (p : Site) : level R Y p ≠ 0 := by
  have hp := div_pos (mul_pos (h.weight_pos p) (pitch_pos h p)) (sq_pos_of_pos dial_pos)
  change 0 < toll R p / dial^2 at hp
  rw [← level_norm h Y] at hp
  intro hn; rw [hn, norm_zero] at hp; linarith

def coeff (R Y : ℝ) (X : I → Voice) (a : I → ℂ) (n : ℕ) : ℂ :=
  if log n ∈ Icc (4*L R) (8*L R)
  then amp R Y (log n) * broadcast X a n else 0

lemma term_in {n : ℕ} (hn : 0 < n) (hb : log n ≤ 8*L R) : n ∈ Moment.terms (L R) :=
  Finset.mem_Icc.mpr ⟨hn, Nat.le_floor
    ((log_le_iff_le_exp (by positivity : (0 : ℝ) < n)).mp hb)⟩

lemma tray_in {p : Site} (hp : p ∈ tray R 4 8) : q p ∈ Moment.primes (L R) :=
  Finset.mem_filter.mpr ⟨term_in (q_prime p).pos (mem_tray.mp hp).2, q_prime p⟩

variable {Y : ℝ} {a : I → ℂ}

lemma prime_coeff {p : Site} (hp : p ∈ tray R 4 8) :
    coeff R Y X a (q p) = level R Y p * truth X a p := by
  rw [coeff, ite_eq_left (mem_tray.mp hp), broadcast_q, level, mul_assoc]

def scoreMass (R : ℝ) (g : ℝ → ℝ) (c : ℕ → ℂ) : ℝ :=
  ∑ n ∈ Moment.primes (L R), ‖c n‖ ^ 2 * g (log n / L R)

lemma mass_flat (c : ℕ → ℂ) :
    scoreMass R (fun _ => 1) c = Moment.energy c (Moment.primes (L R)) := by
  simp [scoreMass, Moment.energy]

lemma dynamic_mass (h : Wide R) (g : ℝ → ℝ) :
    dynamic X R g a = dial^2 * scoreMass R g (coeff R Y X a) := by
  rw [scoreMass, ← Finset.sum_preimage _ (Moment.primes (L R)) q_inj.injOn _ (fun n hn hn' =>
    (hn' (range_q.mpr (Finset.mem_filter.mp hn).2)).elim)]
  rw [← Finset.sum_subset (s₁ := tray R 4 8)
    (fun p hp => Finset.mem_preimage.mpr (tray_in hp)) (by
      intro p _ hnp
      rw [coeff, ite_eq_right (mt mem_tray.mpr hnp)]
      simp)]
  rw [dynamic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [prime_coeff hp, norm_mul, mul_pow, level_norm h, pitch]
  have := dial_pos; field_simp

lemma ticket_mass (X : I → Voice) {g : ℝ → ℝ} {m ε : ℝ} (t : Ticket 4 8 g m)
    (hε : 0 < ε) : ∀ᶠ R in atTop, ∀ Y a,
      |dial^2 * scoreMass R g (coeff R Y X a) - m * h X a ^ 2| ≤ ε * h X a ^ 2 := by
  filter_upwards [eventually_wide, t.dynamic_accuracy X hε] with R h d Y a
  rw [← dynamic_mass h, mul_comm m]
  exact d a

lemma proper_small (X : I → Voice) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ Y a,
      Moment.energy (coeff R Y X a) (Moment.rest (L R)) ≤ ε * h X a ^ 2 := by
  obtain ⟨D, _, b⟩ := broadcast_proper X
  have t : Tendsto (fun R => (1/(dial * L R)) ^ 2 * D) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
      (L_tendsto.const_mul_atTop dial_pos)).pow 2).mul_const D
  filter_upwards [eventually_wide, t.eventually (ge_mem_nhds hε)] with R hR hD Y a
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (b a (Moment.rest (L R)) fun n hn => (Finset.mem_filter.mp hn).2) (sq_nonneg _))
  rw [Finset.mul_sum, Moment.energy]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [coeff]
  split
  · rw [norm_mul, amp_norm hR, mul_pow]
  · rw [norm_zero, zero_pow (by decide)]; positivity

structure Resonates (R : ℝ) (c : ℕ → ℂ) (s ε : ℝ) : Prop where
  band : dial^2 * Moment.energy c (Moment.primes (L R)) ≤ 25 * s^2
  peak : |Moment.Q * scoreMass R tent c - s^2| ≤ ε * s^2
  rest : Moment.energy c (Moment.rest (L R)) ≤ ε * s^2

lemma resonates (X : I → Voice) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ Y a, Resonates R (coeff R Y X a) (h X a) ε := by
  filter_upwards [ticket_mass X flat zero_lt_one, ticket_mass X peaked
    (mul_pos (by norm_num : (0:ℝ) < 6) hε), proper_small X hε] with R f p r Y a
  refine ⟨?_, ?_, r Y a⟩
  · rw [← mass_flat]
    linarith [(abs_le.mp (f Y a)).2]
  · have t := p Y a
    rw [dial_sq, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<6),
      mul_assoc, mul_le_mul_iff_right₀ (by norm_num)] at t
    exact t

lemma energy_nonneg (c : ℕ → ℂ) (s) : 0 ≤ Moment.energy c s := Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {c : ℕ → ℂ} {s ε : ℝ}

lemma Resonates.basic (t : Resonates R c s ε) :
    Moment.energy c (Moment.primes (L R)) ≤ 5 * s^2 := by
  have h6 : 6 ≤ dial^2 := by rw [dial_sq]; linarith [Moment.diagonals.one_le_Q]
  linarith [(mul_le_mul_of_nonneg_right h6 (energy_nonneg ..)).trans t.band, sq_nonneg s]

lemma Resonates.full (t : Resonates R c s ε) (he : ε ≤ 1) :
    Moment.energy c (Moment.terms (L R)) ≤ 6 * s^2 := by
  have e : Moment.energy c (Moment.primes (L R)) + Moment.energy c (Moment.rest (L R)) =
      Moment.energy c (Moment.terms (L R)) :=
    Finset.sum_filter_add_sum_filter_not ..
  linarith [t.basic, t.rest, mul_le_mul_of_nonneg_right he (sq_nonneg s)]

end BSDSpec.Sonar.Trim.Center.Music

/-!
# Second and fourth Toeplitz moments
-/

namespace BSDSpec.Sonar.Trim.Center.Music

open Abelian Choir Filter Set Real
open scoped Topology ComplexConjugate
open Recovery Matrix

abbrev Env (R : ℝ) (F : ℝ → ℂ) := Moment.Envelope R 1 1 1 F
abbrev count (R : ℝ) : ℝ := Moment.d R (L R)
abbrev key (R : ℝ) (F : ℝ → ℂ) (n : ℕ) : Sheet R := Moment.B R (L R) (6*L R) F n
abbrev full (R : ℝ) (F : ℝ → ℂ) (c : ℕ → ℂ) : Sheet R :=
  Moment.total R (L R) (6*L R) F c
abbrev core (R : ℝ) (F : ℝ → ℂ) (c : ℕ → ℂ) : Sheet R :=
  Moment.core R (L R) (6*L R) F c

def ratio := 10 * Moment.P / dial

lemma ratio_ge : 1 ≤ ratio := by
  have p1 := Moment.diagonals.one_le_Q.trans Moment.diagonals.Q_le_P
  rw [ratio, le_div_iff₀ dial_pos, one_mul]
  nlinarith [dial_sq, Moment.diagonals.Q_le_P]

lemma hs_norm {R : ℝ} (A : Sheet R) : hs A^2 = Moment.hs A / count R := by
  rw [hs, sq_sqrt]
  · rfl
  · positivity

lemma fee_tendsto : Tendsto (fun R => Moment.fee / sqrt R) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_sqrt_atTop

variable {R : ℝ} {F : ℝ → ℂ} (r : Wide R) (hf : Env R F)

include r hf

lemma estimates : Moment.Estimates R (L R) (6*L R) 1 1 1 F :=
  Moment.diagonals.estimates r.scale hf _

lemma key_error (n : ℕ) :
    |hs (key R F n)^2 - Moment.Q * tent (log n / L R)| ≤ Moment.fee / sqrt R := by
  have l := (estimates r hf).lower n
  have u := (estimates r hf).upper n
  rw [one_pow, mul_one, sub_div, mul_div_cancel_right₀ _ r.Lpos.ne'] at l u
  rw [hs_norm, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add', div_le_iff₀' r.scale.dpos]; exact u
  · rw [sub_le_comm, le_div_iff₀' r.scale.dpos]; exact l

lemma core_error (c : ℕ → ℂ) :
    |hs (core R F c)^2 - Moment.Q * scoreMass R tent c| ≤
      Moment.energy c (Moment.primes (L R)) * (Moment.fee / sqrt R) := by
  rw [hs_norm, (estimates r hf).second, Finset.sum_div, scoreMass, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Moment.energy, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [mul_div_assoc, mul_left_comm Moment.Q, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg _), ← hs_norm (key R F p)]
  exact mul_le_mul_of_nonneg_left (key_error r hf p) (sq_nonneg _)

variable {c : ℕ → ℂ} {s ε : ℝ}

lemma second (t : Resonates R c s ε) :
    |hs (core R F c)^2 - s^2| ≤ (5*(Moment.fee / sqrt R) + ε) * s^2 := by
  rw [add_mul, mul_right_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((core_error r hf _).trans (mul_le_mul_of_nonneg_right t.basic
      (div_nonneg fee_pos.le (sqrt_nonneg _)))) t.peak)

lemma fourth_raw (t : Resonates R c s ε) :
    hs (core R F c * (core R F c)ᴴ) ^ 2 ≤
      2 * Moment.P ^ 4 * (25 * s^2 / dial^2) ^ 2 := by
  have h := (estimates r hf).fourth c
  rw [one_mul, mul_comm 2, mul_assoc, mul_assoc] at h
  rw [hs_norm, mul_assoc]
  refine le_trans ((div_le_iff₀' r.scale.dpos).mpr h) ?_
  gcongr
  · exact energy_nonneg ..
  · exact (le_div_iff₀' (sq_pos_of_pos dial_pos)).mpr t.band

lemma hs_loss (t : Resonates R c s ε) (he : ε ≤ 1) :
    hs (full R F c - core R F c) ^ 2 ≤ Moment.fee * (ε + 6/R) * s^2 := by
  have h := (estimates r hf).error c
  rw [one_pow, mul_one, mul_assoc] at h
  rw [hs_norm, mul_assoc, add_mul, div_mul_eq_mul_div]
  refine le_trans ((div_le_iff₀' r.scale.dpos).mpr h) ?_
  exact mul_le_mul_of_nonneg_left (add_le_add t.rest
    (div_le_div_of_nonneg_right (t.full he) r.Rpos.le)) fee_pos.le

lemma fourth (t : Resonates R c s ε) (hb : s^2 ≤ 2 * hs (core R F c)^2) :
    sqrt (hs (core R F c * (core R F c)ᴴ)) ≤ ratio * hs (core R F c) := by
  have tn := dial_pos
  have h0 (A : Sheet R) : 0 ≤ hs A := sqrt_nonneg _
  apply sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by linarith [ratio_ge]) (h0 _), ?_⟩
  rw [← sq_le_sq₀ (h0 _) (sq_nonneg _)]
  refine (fourth_raw r hf t).trans ?_
  set x := hs (core R F c)
  calc
    _ ≤ 2 * Moment.P ^ 4 * (25 * (2 * x^2) / dial^2) ^ 2 := by gcongr
    _ = ((ratio * x)^2)^2 / 2 := by unfold ratio; ring
    _ ≤ _ := half_le_self (sq_nonneg _)

omit r hf

structure Loud (A B : Sheet R) (s η : ℝ) : Prop where
  second : |hs A ^ 2 - s^2| ≤ η * s^2
  upper : hs A ≤ 2*s
  fourth : sqrt (hs (A * Aᴴ)) ≤ ratio * hs A
  loss : hs (B - A) ≤ η * s

lemma to_loud (r : Wide R) (hf : Env R F) (t : Resonates R c s ε) (he : ε ≤ 1)
    (hs0 : 0 ≤ s) {η : ℝ} (hη : 0 < η)
    (h1 : 5*(Moment.fee/sqrt R) + ε ≤ min η (1/2))
    (h2 : Moment.fee * (ε + 6/R) ≤ η ^ 2) :
    Loud (core R F c) (full R F c) s η := by
  obtain ⟨a, b⟩ := le_min_iff.mp h1
  have h := second r hf t
  obtain ⟨l, u⟩ := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right b (sq_nonneg _)))
  refine ⟨h.trans (mul_le_mul_of_nonneg_right a (sq_nonneg _)), ?_,
    fourth r hf t (by linarith), ?_⟩
  · nlinarith
  · apply le_of_sq_le_sq _ (mul_nonneg hη.le hs0)
    rw [mul_pow]
    exact (hs_loss r hf t he).trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

variable {I : Type} [Fintype I] (X : I → Voice)

lemma loud {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, ∀ Y F, Env R F → ∀ a, Loud
      (core R F (coeff R Y X a)) (full R F (coeff R Y X a)) (h X a) η := by
  have := fee_pos
  obtain ⟨ε, hε, hb⟩ := exists_between
    (by positivity : 0 < min (min η (1/2)) (η^2 / Moment.fee))
  obtain ⟨a, b⟩ := lt_min_iff.mp hb
  have t1 : Tendsto (fun R => 5*(Moment.fee/sqrt R) + ε) atTop (𝓝 ε) := by
    simpa using (fee_tendsto.const_mul 5).add_const ε
  have t2 : Tendsto (fun R => Moment.fee * (ε + 6/R)) atTop (𝓝 (Moment.fee * ε)) := by
    simpa using (((tendsto_const_nhds (x := (6:ℝ))).div_atTop tendsto_id).const_add ε).const_mul
      Moment.fee
  filter_upwards [eventually_wide, resonates X hε, t1.eventually (ge_mem_nhds a),
    t2.eventually (ge_mem_nhds ((lt_div_iff₀' fee_pos).mp b))] with R r rs h1 h2 Y F hf u
  exact to_loud r hf (rs Y u) (by linarith [(lt_min_iff.mp a).2]) (h_nonneg ..) hη h1 h2

end BSDSpec.Sonar.Trim.Center.Music

end OAI.NumberTheory.BirchSwinnertonDyer
