module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.BinGeometry
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic

/-!
# Geometry of the horizontal fraction test

For separated bins the ratio used in Definition t:retention is stable:
if some triple in the bins is good, every other triple satisfies the
same estimate with twice the tolerance. As a consequence, when two
input momenta in those sectors (also allowing very small inputs) sum to a
momentum in the retained output sector, each factor receives nearly the
desired horizontal momentum. We give an absolute error estimate when the
total horizontal momentum is bounded.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin

variable {q : ℕ} {p : Params q} {x y w : p.Bin} {n : ℕ} {a b c : ℝ}

theorem gap (hx : x.AcceptX) (hy : y.AcceptY) (ha : a ∈ x.I) (hb : b ∈ y.I) :
    p.g ≤ b - a := by
  linarith only [ha.2, hx.2, hy.2, hb.1, p.g_pos]

theorem Retain.regX (h : x.Retain y w n) : x.reg := h.1.1
theorem Retain.regY (h : x.Retain y w n) : y.reg := h.2.1.1
theorem Retain.regW (h : x.Retain y w n) : w.reg := h.2.2.1

/-- Stability over a triple of slope bins. -/
theorem Retain.stable (h : x.Retain y w n)
    (ha : a ∈ x.I) (hb : b ∈ y.I) (hc : c ∈ w.I) :
    |(b - c) / (b - a) - 1 / n| ≤ 2 * p.chi := by
  obtain ⟨a', ha', b', hb', c', hc', hfrac⟩ := h.2.2.2
  have hab := gap h.1 h.2.1 ha hb
  have hab_pos := lt_of_lt_of_le p.g_pos hab
  -- The witnessed ratio is bounded.
  let r := (b' - c') / (b' - a')
  change |r - 1 / n| ≤ _ at hfrac
  have hr : |r| ≤ 2 := by
    have hn : |(1 : ℝ) / n| ≤ 1 := by
      rcases n with _ | n
      · simp
      rw [abs_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have := abs_sub_le r (1 / n) 0
    rw [sub_zero, sub_zero] at this
    linarith only [this, hfrac, hn, show p.chi ≤ 1 by pulse_bound p]
  have hr_eq : r * (b' - a') = b' - c' :=
    div_mul_cancel₀ _ (lt_of_lt_of_le p.g_pos (gap h.1 h.2.1 ha' hb')).ne'
  -- Perturbation moves three slopes by at most the mesh width.
  have hm : |(b - c) / (b - a) - r| ≤ p.chi := by
    rw [div_sub' hab_pos.ne',
      show b - c - (b - a) * r = (b - b') - (c - c') - r * ((b - b') - (a - a')) by
        linarith only [hr_eq]]
    rw [abs_div, abs_of_pos hab_pos]
    have hnum : |(b - b') - (c - c') - r * ((b - b') - (a - a'))| ≤
        (p.wf + p.wf) + 2 * (p.wf + p.wf) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact (abs_sub _ _).trans (add_le_add (h.regY.dist_le hb hb') (h.regW.dist_le hc hc'))
      rw [abs_mul]
      exact mul_le_mul hr ((abs_sub _ _).trans
        (add_le_add (h.regY.dist_le hb hb') (h.regX.dist_le ha ha')))
        (abs_nonneg _) (by norm_num)
    exact (div_le_div₀ ((abs_nonneg _).trans hnum) hnum p.g_pos hab).trans (by pulse_bound p)
  rw [two_mul]
  exact (abs_sub_le _ r _).trans (add_le_add hm hfrac)

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {P X Y : Plane}

/-- Approximate a momentum either in the sector of a regular bin, or very
small, by a multiple of a vector in the closed sector, controlling vertical error. -/
private theorem near_sector (hx : x.reg)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4) :
    ∃ a ∈ x.I, |X 1 - a * X 0| ≤ (p.B ^ 300)⁻¹ := by
  rcases hX with h | h
  · obtain ⟨hX, hs⟩ := hx.sector h
    refine ⟨_, hs, ?_⟩
    rw [slope, div_mul_cancel₀ _ hX.ne', sub_self, abs_zero]
    pulse_bound p
  · have hlo : x.lo ∈ x.I := ⟨le_rfl, hx.lo_lt_hi.le⟩
    refine ⟨_, hlo, ?_⟩
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖X 1‖ + ‖x.lo * X 0‖ := norm_sub_le _ _
      _ ≤ ‖X‖ + p.U * ‖X‖ := by
        rw [norm_mul]
        gcongr
        · exact PiLp.norm_apply_le X 1
        · exact p.U_pos.le
        · exact hx.abs_le hlo
        · exact PiLp.norm_apply_le X 0
      _ ≤ _ := by pulse_bound p [norm_nonneg X, h]

/-- The first factor's horizontal momentum is pinned near one nth of
the total. See (t:pin). -/
private theorem Retain.near_horizontal (h : x.Retain y w n)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4)
    (hY : Y ∈ y.sector ∨ p.W * ‖Y‖ ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / n| ≤ (p.B ^ 8)⁻¹ := by
  obtain ⟨a, ha, haX⟩ := near_sector h.regX hX
  obtain ⟨b, hb, hbY⟩ := near_sector h.regY hY
  have hg := gap h.1 h.2.1 ha hb
  have hab := lt_of_lt_of_le p.g_pos hg
  -- Solve for X's contribution. First term: exact weighted average
  -- formula using the bin slopes. Second: vertical errors divided by gap.
  have eqn :
      X 0 - P 0 / n =
      ((b - slope P) / (b - a) - 1 / n) * P 0 +
      ((X 1 - a * X 0) + (Y 1 - b * Y 0)) / (b - a) := by
    rw [sub_mul, one_div_mul_eq_div, div_mul_eq_mul_div, sub_mul,
      slope, div_mul_cancel₀ _ hP.ne', sub_add_eq_add_sub, ← add_div]
    congr 1
    rw [eq_div_iff hab.ne', ← e]
    simp only [PiLp.add_apply]
    ring
  rw [eqn]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div, abs_of_pos hab, abs_of_pos hP]
  calc
    _ ≤ (2 * p.chi) * p.B ^ 2 + ((p.B ^ 300)⁻¹ + (p.B ^ 300)⁻¹) / p.g := by
      exact add_le_add
        (mul_le_mul (h.stable ha hb hs) hB hP.le (mul_nonneg (by norm_num) p.chi_pos.le))
        (div_le_div₀ (by pulse_bound p)
          ((abs_add_le _ _).trans (add_le_add haX hbY)) p.g_pos hg)
    _ ≤ _ := by pulse_bound p

theorem Retain.pin_of_near {d : ℕ} (h : x.Retain y w (d + 1)) (hd : 0 < d)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4)
    (hY : Y ∈ y.sector ∨ p.W * ‖Y‖ ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ ∧
      |Y 0 / d - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ := by
  have hx := h.near_horizontal hX hY e hP hB hs
  refine ⟨hx, ?_⟩
  have hsum : X 0 + Y 0 = P 0 := congrArg (fun Q : Plane => Q 0) e
  have eqn : Y 0 / d - P 0 / (d + 1 : ℕ) = -(X 0 - P 0 / (d + 1 : ℕ)) / d := by
    rw [← hsum]
    push_cast
    field_simp
    ring
  rw [eqn, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (d : ℝ))]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  exact (div_le_self (abs_nonneg _) hd1).trans hx

/-- Conversely, for a momentum sum in the prescribed bins, a horizontal
fraction within the tolerance suffices for retention. The momentum slopes
themselves are witnesses. -/
theorem retain (hx : x.AcceptX) (hy : y.AcceptY) (hw : w.reg)
    (hX : 0 < X 0) (hY : 0 < Y 0) (e : X + Y = P)
    (hX' : slope X ∈ x.I) (hY' : slope Y ∈ y.I) (hs : slope P ∈ w.I)
    (hfrac : |X 0 / P 0 - 1 / n| ≤ p.chi) :
    x.Retain y w n := by
  have hP : 0 < P 0 := e ▸ (show 0 < (X + Y) 0 from add_pos hX hY)
  have hg := lt_of_lt_of_le p.g_pos (gap hx hy hX' hY')
  have efrac : (slope Y - slope P) / (slope Y - slope X) = X 0 / P 0 := by
    rw [div_eq_div_iff hg.ne' hP.ne', ← e]
    simp only [slope, PiLp.add_apply]
    field_simp
    ring
  exact ⟨hx, hy, hw, _, hX', _, hY', _, hs, by rwa [efrac]⟩

theorem exists_retain (hx : x.AcceptX) (hy : y.AcceptY)
    (hX : 0 < X 0) (hY : 0 < Y 0) (e : X + Y = P)
    (hX' : slope X ∈ x.I) (hY' : slope Y ∈ y.I)
    (hfrac : |X 0 / P 0 - 1 / n| ≤ p.chi) :
    ∃ w : p.Bin, x.Retain y w n ∧ slope P ∈ w.I := by
  have hs : |slope P| ≤ p.U := by
    have hx := hx.1.abs_le hX'
    have hy := hy.1.abs_le hY'
    rw [slope, abs_div, abs_of_pos hX, div_le_iff₀ hX] at hx
    rw [slope, abs_div, abs_of_pos hY, div_le_iff₀ hY] at hy
    rw [← e, slope, abs_div, PiLp.add_apply, PiLp.add_apply, abs_of_pos (add_pos hX hY),
      div_le_iff₀ (add_pos hX hY), mul_add]
    exact (abs_add_le _ _).trans (add_le_add hx hy)
  obtain ⟨w, hw, hs⟩ := p.exists_reg_bin hs
  exact ⟨w, retain hx hy hw hX hY e hX' hY' hs hfrac, hs⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin
