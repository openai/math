module

public import OAI.NumberTheory.BSD.C07.Trial.Dial
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Separator
open Trial

def K : ℝ := 100000000

lemma K_pos : 0 < K := by norm_num [K]

/-- Rational dial in the desired range. -/
structure Tuned (m : ℝ) (B : Box) (d : Dial) : Prop where
  ten : 10 ≤ m
  rat : d.Rational
  a : d.a ∈ Set.Icc (K*m^4*B.h) (2*K*m^4*B.h)
  c : d.c ∈ Set.Icc (K*m^2*B.band.lower*B.h) (2*K*m^2*B.band.lower*B.h)
  ell : d.ell ∈ Set.Icc (4*B.band.lower) (5*B.band.lower)

/-- Lower threshold (upper = twice this). -/
def low (m : ℝ) (B : Box) : ℝ := m^2 * B.band.lower * B.h

lemma tuned_exists (m : ℝ) (B : Box) (hm : 10 ≤ m) : ∃ d, Tuned m B d := by
  have sq : ∀ x y : ℝ, 0 < x → x < y → ∃ r : ℚ, 0 < r ∧ (r : ℝ)^2 ∈ Set.Icc x y := by
    intro x y hx hy
    obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (Real.sqrt_lt_sqrt hx.le hy)
    refine ⟨r, Rat.cast_pos.mp ((Real.sqrt_nonneg _).trans_lt h₁), ?_, ?_⟩ <;> cash
  have hp := B.band.lower_pos
  have ha : 0 < K*m^4*B.h := by cash [K_pos, B.pos]
  have hc : 0 < K*m^2*B.band.lower*B.h := by cash [K_pos, B.pos]
  obtain ⟨r, hr, hr'⟩ := sq _ (2*K*m^4*B.h) ha (by cash)
  obtain ⟨s, hs, hs'⟩ := sq _ (2*K*m^2*B.band.lower*B.h) hc (by cash)
  obtain ⟨l, hl, hl'⟩ := exists_rat_btwn (show 4*B.band.lower < 5*B.band.lower by cash)
  exact ⟨⟨r, s, l, hr, hs⟩, hm, ⟨l, rfl⟩, by rw [Dial.a_eq]; exact hr',
    by rw [Dial.c_eq]; exact hs', hl.le, hl'.le⟩

lemma upper_le_four (I : Band) : I.upper ≤ 4 * I.lower := by
  have h := Real.add_one_le_exp (-I.ell)
  rw [Real.exp_neg, I.exp_ell, inv_div, le_div_iff₀ I.upper_pos] at h
  cash [I.ell_le, I.upper_pos]

namespace Tuned

variable {m : ℝ} {B : Box} {d : Dial}

lemma low_pos (H : Tuned m B d) : 0 < low m B := by
  cash [H.ten, B.band.lower_pos, B.pos] unfold [low]

lemma ell_pos (H : Tuned m B d) : 0 < d.ell := by
  cash [B.band.lower_pos, H.ell.1]

lemma good (H : Tuned m B d) {e : ℝ} (he : e ∈ Set.Icc (low m B) (2*low m B)) :
    d.Good B e := by
  have hu := upper_le_four B.band
  have hp := B.band.lower_pos
  have hh := B.pos
  have hb : 10^6 * (e + B.band.upper * B.h) < K*m^2*B.band.lower*B.h := by
    have : 1 ≤ m^2 := by cash [H.ten]
    have h₁ : B.band.upper ≤ 4 * m^2 * B.band.lower := by cash [H.ten]
    cash [he.2, H.low_pos] unfold [low, K]
  refine ⟨H.low_pos.trans_le he.1, hu.trans H.ell.1, hb.trans_le ?_, hb.trans_le H.c.1⟩
  cash [H.ten, H.a.1, K_pos]

end Tuned
end OAI.NumberTheory.BSD.C07.Separator
