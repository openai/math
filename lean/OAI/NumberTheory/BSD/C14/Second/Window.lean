module

public import OAI.NumberTheory.BSD.C14.Second.Transfer
public import OAI.NumberTheory.BSD.C07.Pair.Base
public import OAI.NumberTheory.BSD.LogPrime
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C14.Second
open HeckeWeil.AR BSD.C07

/-! ### Parameters -/

/-- Log-band length. -/
def ell : ℝ := 1e-801

def dOne (R : ℝ) := 1e-13 * R

/-- Our common tape width. -/
def w (R : ℝ) := 0.9999 * dOne R

/-- Tape score on the vertical packet. -/
def score (R : ℝ) := 1.00001 * dOne R

def target : ℝ := 0.00100005

/-- Window choice; `b` is the horizontal marker width. -/
structure Fit (B : Box) (b : ℝ) (p : Nat.Primes) : Prop where
  lower : B.band.lower = b
  band : B.band.ell = ell
  age : B.h ≤ ell
  thin : B.h * logp p ≤ 1e-6

lemma ell_pos : 0 < ell := by cash unfold [ell]
lemma target_pos : 0 < target := by cash unfold [target]
lemma target_lt : target < 1 := by cash unfold [target]
lemma dOne_pos {R : ℝ} (hR : 0 < R) : 0 < dOne R := by cash unfold [dOne]
lemma w_pos {R : ℝ} (hR : 0 < R) : 0 < w R := by cash unfold [w, dOne]
lemma score_pos {R : ℝ} (hR : 0 < R) : 0 < score R := by cash unfold [score, dOne]

lemma tape_ratio {R : ℝ} (hR : 0 < R) :
    score R * target / w R ≤ 0.001001 := by
  rw [div_le_iff₀ (w_pos hR)]
  cash unfold [score, target, w, dOne]

variable {B : Box} {b R : ℝ} {p : Nat.Primes}

lemma Fit.pos (h : Fit B b p) : 0 < b := h.lower ▸ B.band.lower_pos

lemma Fit.upper (h : Fit B b p) :
    B.band.upper ≤ (1 + 2 * ell) * b := by
  -- Use the standard inequality ell · upper ≥ upper − lower.
  cash only [h.lower, h.band, B.band.avg_le_upper, B.band.avg_mul_ell,
    h.pos] unfold [ell]

lemma Fit.upper' (h : Fit B b p) : B.band.upper ≤ 2 * b := by
  cash only [h.pos, h.upper] unfold [ell]

lemma Fit.mass_small (h : Fit B b p) : B.m ≤ 1e-6 := by
  cash only [h.band, h.age] unfold [Box.m, ell]

lemma Fit.tape_width (h : Fit B b p) (hR : 1 ≤ dOne R) : B.m ≤ w R := by
  cash only [h.mass_small, hR] unfold [w]

lemma Fit.reception (h : Fit B b p) (hR : 1 ≤ dOne R) :
    dOne R * b ≤ (score R - B.h * logp p) * B.band.lower := by
  rw [h.lower]
  refine mul_le_mul_of_nonneg_right ?_ h.pos.le
  cash only [h.thin, hR] unfold [score]

/-! ### Box choices for the crossing -/

lemma Fit.exists_low (p : Nat.Primes) (hb : 0 < b) : ∃ B, Fit B b p := by
  let I : Band := ⟨Real.log b, Real.log b + ell,
    by cash unfold [ell], by cash unfold [ell]⟩
  have e : 0 < (1e-6 : ℝ) := by cash
  refine ⟨⟨I, min ell (1e-6 / logp p), lt_min ell_pos (div_pos e (logp_pos p))⟩, ?_⟩
  refine ⟨Real.exp_log hb, ?_, min_le_left .., (le_div_iff₀ (logp_pos p)).mp (min_le_right ..)⟩
  change Real.log b + ell - Real.log b = ell
  ring

def high (B : Box) (q : Nat.Primes) : Box where
  band := B.band.shift (logp q)
  h := 0.9999 * B.h
  pos := mul_pos (by cash) B.pos

lemma high_lt (B : Box) (q : Nat.Primes) : (high B q).h < B.h := by
  change 0.9999 * B.h < _
  cash only [B.pos]

lemma high_mass (B : Box) (q : Nat.Primes) : (high B q).m = 0.9999 * B.m := by
  simp [high, Box.m, mul_assoc]

lemma Fit.of_high (h : Fit B b p) (q : Nat.Primes) :
    Fit (high B q) (q.val * b) p where
  lower := by simp [high, Band.shift_lower, h.lower, exp_logp, mul_comm]
  band := by simp [high, h.band]
  age := (high_lt B q).le.trans h.age
  thin := le_trans (mul_le_mul_of_nonneg_right (high_lt B q).le (logp_pos p).le) h.thin

lemma exists_cross_rate (B : Box) :
    ∃ ρ : ℚ, 0 < ρ ∧ ρ < 0.0001 ∧ ∀ q : Nat.Primes,
      (ρ : ℝ) * logp q ≤ logp q * min B.band.lower (high B q).band.lower * (B.h - (high B q).h) := by
  have c : (0 : ℝ) < 0.0001 := by cash
  obtain ⟨ρ, hρ, hρ'⟩ := exists_rat_btwn
    (lt_min c (mul_pos B.band.lower_pos (mul_pos c B.pos)))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hρ'
  refine ⟨ρ, by exact_mod_cast hρ, ?_, ?_⟩
  · norm_num at h₁ ⊢
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact h₁
  intro q
  simp only [high, Band.shift_lower]
  rw [min_eq_left (le_mul_of_one_le_right B.band.lower_pos.le
    (Real.one_le_exp (logp_pos q).le))]
  cash only [h₂, logp_pos q]

/-! ### Geometry for any paired cone -/

def Threshold (b e : ℝ) : Prop := e ∈ Set.Icc (0.001 * b) (0.001000001 * b)

lemma Threshold.pos {e : ℝ} (h : Threshold b e) (hb : 0 < b) : 0 < e :=
  lt_of_lt_of_le (by cash) h.1

lemma Fit.harm (h : Fit B b p) : harm (B.band.lower * 1) b = b / 2 := by
  rw [h.lower, mul_one, harm_self]

variable {G L : Type*} [RankLat L]
variable {slot : Box → L} {v h : G → ℝ → L} {Δ : L} {e : ℝ}

private lemma corner_aux (full : slot B = ⊤)
    (rule : DiagRules B slot v h 1 b (2 * b) e Δ)
    (g : G) {d k : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k)
    (small : 2 * b * B.h + (B.band.upper * d + k) ≤ e) :
    v g d ⊓ h g k ≤ Δ := by
  rw [← top_inf_eq (v g d ⊓ h g k), ← full]
  exact le_trans (le_diagCut (slot := slot) (rect := fun g d k => v g d ⊓ h g k)
    (g := g) le_rfl hd hk small) rule.contains

lemma Fit.corner (hf : Fit B b p) (he : Threshold b e)
    (full : slot B = ⊤) (rule : DiagRules B slot v h 1 b (2 * b) e Δ)
    (g : G) :
    v g 0.0009999 ⊓ h g (1e-8 * b) ≤ Δ := by
  refine corner_aux full rule _ (by cash) (by cash only [hf.pos]) ?_
  cash only [hf.pos, hf.age, hf.upper, he.1] unfold [ell]

lemma Fit.gate (hf : Fit B b p) (he : Threshold b e)
    (rule : DiagRules B slot v h 1 b (2 * b) e Δ)
    (mono : ∀ g, Monotone (v g)) (g : G) :
    Δ ⊓ h g (1e-8 * b) ≤ v g target := by
  refine le_trans (rule.gate _ _ (by cash only [hf.pos]) (by cash only [hf.pos, he.1]))
    (mono _ ?_)
  rw [hf.lower, div_le_iff₀ hf.pos]
  cash only [hf.pos, he.2] unfold [target]

lemma Fit.grid (hf : Fit B b p) (he : Threshold b e)
    (full : slot B = ⊤) (rule : DiagRules B slot v h 1 b (2 * b) e Δ)
    (mono : ∀ g, Monotone (h g)) (S : Finset G) (size : 2 ≤ S.card * Transfer.d) :
    Δ ≤ ⨆ g : S, v g Transfer.d ⊓ h g (0.00100001 * b) := by
  rw [← inf_top_eq Δ, ← full]
  refine (rule.grid B S Transfer.d le_rfl Transfer.d_pos ?_ ?_).trans ?_
  · rw [hf.harm]
    cash only [hf.pos, hf.upper'] unfold [Transfer.d]
  · rw [hf.lower, div_self hf.pos.ne', one_add_one_eq_two]
    exact size
  refine iSup_le fun j => le_iSup_of_le ⟨j.g, j.mem⟩ (inf_le_right.trans
    (inf_le_inf le_rfl (mono _ ?_)))
  cash only [hf.pos, hf.upper', he.2, j.bound, j.b.pos] unfold [Transfer.d]

/-! ### Feeding the auxiliary cone to the transfer lemma -/

open Transfer

lemma Fit.bridge (hf : Fit B b p) (full : slot B = ⊤)
    {V H : Panel L G} (vw : V.width = 1) (hw : H.width = b)
    (rule : DiagRules B slot V.pkt H.pkt 1 b (2 * b) (t * b) Δ) :
    Bridge V H Δ where
  length := by
    refine rule.len_bound.trans (mul_le_mul_of_nonneg_left ?_ (total_nonneg L))
    rw [hf.harm]
    cash only [hf.pos] unfold [t]
  toH g := by
    rw [vw, hw, mul_one]
    refine corner_aux full rule g d_pos.le (mul_pos r_pos hf.pos).le ?_
    cash only [hf.pos, hf.age, hf.upper] unfold [d, r, t, ell]
  toV g := by
    rw [hw, vw, mul_one, inf_comm]
    refine corner_aux full rule g r_pos.le (mul_pos d_pos hf.pos).le ?_
    cash only [hf.pos, hf.age, hf.upper] unfold [d, r, t, ell]
  touch g := by
    have cut : 2 * b * B.h ≤ t * b := by cash only [hf.pos, hf.age] unfold [t, ell]
    have lower : t * b ≤ s * b := by cash only [hf.pos] unfold [s, r, t]
    have estimate := rule.touch g (s * b) cut lower (by
      rw [hf.harm]
      cash only [hf.pos] unfold [s, r, t])
    rw [vw, hw, mul_one]
    rw [hf.lower, mul_div_cancel_right₀ _ hf.pos.ne', mul_one] at estimate
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (total_nonneg L)) estimate
    rw [le_div_iff₀ (mul_pos B.band.upper_pos hf.pos)]
    cash only [hf.pos, hf.age, hf.upper] unfold [s, r, t, ell]

lemma Fit.threshold_lt (hf : Fit B b p) (he : Threshold b e) :
    e < C07.harm (B.band.lower * 1) b / 4 := by
  rw [hf.harm]
  cash only [he.2, hf.pos]

lemma Fit.aux_threshold (hf : Fit B b p) :
    t * b ∈ Set.Ioo 0 (C07.harm (B.band.lower * 1) b / 4) := by
  rw [hf.harm]
  constructor <;> cash only [hf.pos] unfold [t]

/-! ### Depth and excess bounds -/

/-- Fee floor factor, as fraction of duration. -/
def floorRate : ℝ := 0.9999 - 1e-92

lemma floorRate_pos : 0 < floorRate := by cash unfold [floorRate]

/-- Large enough to absorb fee bounds with constant K at box-mass width. -/
structure Large (K R : ℝ) : Prop where
  nonneg : 0 ≤ K
  absorb : K + 1 ≤ 1e-95 * dOne R

variable {K : ℝ}

lemma Large.one (hl : Large K R) : 1 ≤ dOne R := by cash only [hl.nonneg, hl.absorb]
lemma Large.pos (hl : Large K R) : 0 < R := by cash only [hl.one] unfold [dOne]

lemma eventually_large (hK : 0 ≤ K) : ∃ R₀, ∀ R ≥ R₀, Large K R := by
  refine ⟨1e108 * (K + 1), fun _ h => ⟨hK, ?_⟩⟩
  cash unfold [dOne]

lemma Fit.price_lower (hf : Fit B b p) (hl : Large K R) :
    floorRate * (dOne R * b) ≤
      (w R - B.m - B.h * logp p) * B.band.lower := by
  rw [hf.lower, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hf.pos.le
  cash only [hf.mass_small, hf.thin, hl.absorb, hl.nonneg] unfold [w, floorRate]

lemma Fit.price_upper (hf : Fit B b p) (hl : Large K R) {N n : ℝ}
    (hn : 0 ≤ n) (hle : n ≤ N) :
    N * (K * b) + n * ((w R - B.m + B.h * logp p) * B.band.upper) ≤
      floorRate * (dOne R * b) * n + (dOne R * b) * 1e-90 * N := by
  have hi : (w R - B.m + B.h * logp p) * B.band.upper ≤
      floorRate * (dOne R * b) + (dOne R * b) * 1e-91 := by
    calc
      _ ≤ (w R + 1) * ((1 + 2 * ell) * b) := by
        apply mul_le_mul _ hf.upper B.band.upper_pos.le
        · cash only [w_pos hl.pos]
        · cash only [hf.thin, B.m_pos]
      _ ≤ _ := by cash only [hl.absorb, hl.nonneg, hf.pos] unfold [floorRate, w, ell]
  cash only [hi, hn, hle, hl.absorb, hl.one, hf.pos, N * b, (N - n) * (dOne R * b)]

end OAI.NumberTheory.BSD.C14.Second
