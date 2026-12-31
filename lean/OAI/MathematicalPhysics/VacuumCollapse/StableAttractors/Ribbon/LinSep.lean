module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.TubeSpan

/-!
# Ribbon hierarchy and time prefix

Helpers on tube scales at a given cap (`Tube.Span`):
`Sep` fact pack for automation; time segments stay in prefix;
depth weights (including varying exponents).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public noncomputable section

open scoped Dominance Price

variable {K : Scale} {s : ℋ Span}

namespace GoodSpan

abbrev Sep (K : Scale) (s : ℋ Span) (R : ℋ ℝ) : Prop :=
  Ev (0 < s.r) ∧ Ev (0 < s.B) ∧ Ev (0 < s.R0) ∧ Ev (0 < R) ∧ Ev (0 < s.ℓ) ∧
    (¬ K.Lo 0 s.r) ∧
    Ev (s.r⁻¹ ^ (10^50 : ℝ) ≤ s.B) ∧
    Ev (s.B ^ (10^50 : ℝ) ≤ s.R0) ∧
    Ev (s.R0 ^ (10^50 : ℝ) ≤ R) ∧
    Ev (R ^ (10^50 : ℝ) ≤ s.ℓ⁻¹) ∧
    K.Modt s.ℓ⁻¹

/-- Pass to `dominance only [g.sep, ...]`. -/
theorem sep {R : ℋ ℝ} (g : GoodSpan K s R) : Sep K s R :=
  ⟨g.pos.mono (·.1), g.pos.mono (zero_lt_one.trans ·.2.1),
    g.pos.mono (zero_lt_one.trans ·.2.2.1), g.pos.mono (zero_lt_one.trans ·.2.2.2.1),
    g.pos.mono (·.2.2.2.2), g.r_small, g.sep1, g.sep2, g.sep3, g.sep4, g.ℓ_inv⟩

end GoodSpan

namespace InTime

variable {hi r t : ℋ ℝ}

theorem lo_le (h : InTime s hi t) : Ev (s.lo ≤ t) := by
  obtain ⟨_, h⟩ := h
  exact h.mono fun k ↦ k.1

theorem mono (h : InTime s hi t) (hl : Ev (s.lo ≤ r)) (hr : Ev (r ≤ t)) :
    InTime s hi r := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, ?_⟩
  evt [hl, hr, h]
  exact ⟨hl, hr.trans h.2⟩

theorem seg (h : InTime s hi r) (k : InTime s hi t)
    {y : ℋ ℝ} (hy : Ev (y ∈ Set.uIcc r t)) : InTime s hi y := by
  have hl : Ev (s.lo ≤ y) := by
    evt [h.lo_le, k.lo_le, hy] with a b hy
    exact (le_min a b).trans hy.1
  have hd : Ev (y ≤ r ∨ y ≤ t) := hy.mono fun h ↦ le_max_iff.mp h.2
  exact (Ev.or_iff.mp hd).elim (h.mono hl) (k.mono hl)

end InTime

namespace Span

lemma d_pos (s : Span) (t : ℝ) : 0 < s.d t := Real.exp_pos _

lemma ti_pos (s : Span) (t : ℝ) (i) : 0 < s.ti t i := Real.rpow_pos_of_pos (s.d_pos t) _

end Span

variable {R t : ℋ ℝ}

private lemma varying {d e : ℋ ℝ} {a b : ℝ}
    (p : Ev (0 < d)) (h : K.Bd 0 d) (r : a ≤ b) (w : Ev (a ≤ e ∧ e ≤ b)) :
    K.g.Dom (d ^ e) (d ^ a) ∧ K.g.Dom (d ^ b) (d ^ e) := by
  have u : Ev (d ^ e ≤ max (d ^ a) (d ^ b)) := by evt [w, p]; price +logs
  have l : Ev (min (d ^ a) (d ^ b) ≤ d ^ e) := by evt [w, p]; price +logs
  have pe : Ev (0 < d ^ e) := p.mono fun p => Real.rpow_pos_of_pos p _
  constructor <;> dominance

lemma Span.ev_d_pos (s : ℋ Span) (t : ℋ ℝ) : Ev (0 < s.d t) := Ev.all (s.d_pos t)

namespace GoodSpan
variable (h : GoodSpan K s R)
include h

lemma κ_pos : Ev (0 < s.κ) := by
  obtain ⟨_, p, e⟩ := h.κ_lower
  exact e.mono fun b ↦ p.trans_le b

lemma ti (hd : K.Bd 0 (s.d t)) (i) :
    Ev (0 < s.ti t i) ∧ K.g.Dom (s.ti t i) ((s.d t) ^ (0.4 : ℝ)) ∧
      K.g.Dom ((s.d t) ^ (0.5 : ℝ)) (s.ti t i) :=
  ⟨Ev.all (s.ti_pos t i), varying (Span.ev_d_pos s t) hd (by price)
    (h.α_mem.mono fun h ↦ by price only [h i])⟩

lemma d_m (hd : K.Bd 0 (s.d t)) :
    Ev (0 < s.d t ^ s.m) ∧ K.g.Dom ((s.d t) ^ s.m) ((s.d t) ^ (10 ^ 10 : ℝ)) := by
  obtain ⟨c, hc⟩ := h.m_bound
  exact ⟨Ev.all (Real.rpow_pos_of_pos (s.d_pos t) _),
    (varying (b := max c (10 ^ 10)) (Span.ev_d_pos s t) hd (le_max_right _ _)
      (by evt [h.m_large, hc] with ml mc; price only [ml, mc])).1⟩

lemma d_mono {u : ℋ ℝ} (htu : Ev (t ≤ u)) : Ev (s.d t ≤ s.d u) := by
  evt [htu, h.κ_pos] with htu p
  exact Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left htu p.le)

end GoodSpan

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
