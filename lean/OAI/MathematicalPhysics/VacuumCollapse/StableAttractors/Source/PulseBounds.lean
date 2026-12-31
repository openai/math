module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Signal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.PulseCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Symbol estimates for pulses [V] F2

`s`: size of input profile. `R`: spatial differentiation cost there.
`d`: pulse depth; `cap`: parameter costs. Output size costs also
`R ^ w.need c` for the word profile; main factor `d ^ (m + gain)`.

* `sym_pulse`: at plots with appropriate derivative bounds (`Drift`).
  Time drift size `R⁻¹`; for aligned spatial coordinate with weight
  `a`, size `d^a / R`; for rates, size `R⁻¹` divided by log factor.
* `sym_single`: estimates including aligned coordinates as variables;
  `sym_single_loss`: variant easier for varying rates.
* `sym_pulse_simple`: cruder estimate for plots.

PulseCore has the estimates of individual
pieces of a pulse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Dominance

open Radio -- internal

open Set Filter Topology Cyl Wedge

-- Retain common finite-axis setting in the API.

set_option linter.unusedSectionVars false

variable {G : Gauge} {c : Config} {w : Word} {k : ℕ∞}
  {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Axes P ι] [Fintype ι] {cap : ℋ (ι → ℝ)} {p : ℋ P} {M : Mask ι}
  {R s : ℋ ℝ} {φ : ℋ (P → Profile)}

theorem Word.sym_profile {y : ℋ (X 3)}
    (hR : G.Dom (1 : ℋ ℝ) R) (hy : G.Dom y 1)
    (hf : G.Sym (k + w.need c) (fun z : P × X 3 => φ z.1 z.2)
      (p, y) (Sum.elim cap (fun _ => R)) s M.left) :
    G.Sym k (fun z : P × X 3 => w.profile c (φ z.1) z.2)
      (p, y) (Sum.elim cap (fun _ => R)) (s * R ^ w.need c) M.left := /-impl-/
  (grade_word 0 c w).sym hR hy hf

section

variable {v : ℋ (P → Rates)} {t : ℋ (P → ℝ)} {x : ℋ (P → X 3)} {d : ℋ ℝ}
  (hg : Calibrated G c (v p)) (hd : Ev (d = Real.exp ((v p).κ * t p)))
  (hR : G.Dom (1 : ℋ ℝ) R)
  (hv : G.Drift k v p cap ((R * (1 + |t p|))⁻¹) M)
  (ht : G.Drift k t p cap R⁻¹ M)

include hg hd hR hv ht

/-- If given bounds on the word profile walked along the plot; just put in amplitude actions. -/
theorem sym_pulse_of_walk
    (hf : G.Sym k (fun q => w.profile c (φ q) (locate (v q) (t q) (x q)))
      p cap s M) :
    G.Sym k (fun q => pulse c (v q) (φ q) w (t q) (x q))
      p cap (s * d ^ (m (v p) + w.gain (v p))) M := /-impl-/ by
  have h := (sym_lift hg hR hv ht hd (Weight.m.add (Weight.gain w))).eval hf
  simp only [pulse, evolve_eq]
  exact h.mono (by dominance! only)

variable (hy : G.Dom (locate (v p) (t p) (x p)) 1)
  (hx : ∀ i, G.Drift k (fun q => x q i) p cap (d ^ wt (v p) i / R) M)

include hy hx

/-- Drift of comoving position. -/
theorem drift_locate :
    G.Drift k (fun q => locate (v q) (t q) (x q))
      p cap R⁻¹ M := /-impl-/
  move hg hR hv ht hd hy hx

theorem sym_pulse
    (hf : G.Sym (k + w.need c) (fun z : P × X 3 => φ z.1 z.2)
      (p, locate (v p) (t p) (x p)) (Sum.elim cap (fun _ => R)) s M.left) :
    G.Sym k (fun q => pulse c (v q) (φ q) w (t q) (x q))
      p cap (s * R ^ w.need c * d ^ (m (v p) + w.gain (v p))) M := /-impl-/ by
  have hg' := Word.sym_profile hR hy hf
  apply sym_pulse_of_walk hg hd hR hv ht
  exact hg'.graph ((drift_locate hg hd hR hv ht hy hx).fits (fun _ => by dominance only))

end

-- begin internal
-- Inflate all costs uniformly to buy smaller drift.

private lemma inflate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (P → E)}
    (hf : G.Drift k f p cap s M) (q : ℋ ℝ) (h : G.Dom (1 : ℋ ℝ) q)
    (hs : G.Dom s (R * q)) :
    G.Drift k f p (fun i => q * cap i) R M :=
  hf.reprice (fun _ => by dominance only [h]) (fun _ => by dominance! only [hs])

-- end internal

section
/-! ## Single signals -/

variable {v : ℋ (P → Rates)} {x : ℋ (X 4)} {b d : ℋ ℝ}
  (hg : Calibrated G c (v p)) (hd : Ev (d = depth (v p) b (x 0)))
  (hy : G.Dom (locate (v p) (x 0 - b) (X.tail x)) 1)
  (hR : G.Dom (1 : ℋ ℝ) R)
include hg hd hy hR

/-- Single pulse estimate with spacetime derivatives. -/
theorem sym_single
    (hv : G.Drift k v p cap ((R * (1 + |x 0 - b|))⁻¹) M)
    (hf : G.Sym (k + w.need c) (fun z : P × X 3 => φ z.1 z.2)
      (p, locate (v p) (x 0 - b) (X.tail x)) (Sum.elim cap (fun _ => R)) s M.left) :
    G.Sym k (fun z : P × X 4 => single c (v z.1) (φ z.1) b w z.2)
      (p, x) (Sum.elim cap (pulseCost (v p) d R))
      (s * R ^ w.need c * d ^ (m (v p) + w.gain (v p))) M.left := /-impl-/ by
  refine sym_pulse (p := (p, x)) (v := fun z => v z.1) (t := fun z => z.2 0 - b)
    (x := fun z => X.tail z.2) hg hd hR (hv.extra _ _) ?_ hy ?_ (hf.insert _ _)
  · refine (Gauge.Drift.coord_self (Sum.inr 0) ?_).sub (.const _)
    simp only [Sum.elim_inr, pulseCost_zero]
    dominance only [hR]
  · have hp : Ev (0 < d) := hd.mono fun h => h ▸ (Real.exp_pos _)
    intro i
    apply Gauge.Drift.coord_self (Sum.inr i.succ)
    simp only [Sum.elim_inr, pulseCost_succ]
    have he := hp.mono fun h => Real.rpow_neg h.le (wt (v p) i)
    dominance only [he, hR, pos_power hp (wt (v p) i)]

/-- Remove the logarithmic smallness assumption on rate drift by giving up an arbitrarily
small amount of depth power in the estimate. Inflate parameter costs to get the extra
smallness, then revert these costs, paying logarithmic factors. -/
theorem sym_single_loss (hd1 : G.Dom d 1)
    (hv : G.Drift k v p cap R⁻¹ M)
    (hf : G.Sym (k + w.need c) (fun z : P × X 3 => φ z.1 z.2)
      (p, locate (v p) (x 0 - b) (X.tail x)) (Sum.elim cap (fun _ => R)) s M.left)
    {ε : ℝ} (hε : 0 < ε) :
    G.Sym k (fun z : P × X 4 => single c (v z.1) (φ z.1) b w z.2)
      (p, x) (Sum.elim cap (pulseCost (v p) d R))
      (s * R ^ w.need c * d ^ (m (v p) + w.gain (v p) - ε)) M.left := /-impl-/ by
  let q : ℋ ℝ := 1 + |x 0 - b|
  have hq : G.Dom (1 : ℋ ℝ) q := by unfold q; dominance only
  have h := sym_single hg hd hy hR (inflate hv q hq (by dominance! only [hq]))
    (w := w) (hf.cost (by
      rintro (i | i)
      · simp only [Sum.elim_inl]
        dominance only [hq]
      · exact .refl))
  refine h.trade q ?_ ?_
  · rintro (i | i)
    · exact .refl
    · simp only [Sum.elim_inr]; dominance only [hq]
  · have hp : Ev (0 < d) := hd.mono fun h => h ▸ Real.exp_pos _
    have he := hp.mono fun h => Real.rpow_add h (m (v p) + w.gain (v p)) (-ε)
    intro n _
    have ht : G.Dom (q ^ n) (d ^ (-ε)) := time_loss hg hd hd1 n hε
    simp only [sub_eq_add_neg]
    dominance! only [he, ht]

end

/-! ## Plots -/

/-- With looser drift assumptions (`R=1` case). Can always take on
an inverse-depth cost per derivative to meet the stricter ones. -/
theorem sym_pulse_simple
    {v : ℋ (P → Rates)} {t : ℋ (P → ℝ)} {x : ℋ (P → X 3)} {k : ℕ} {d : ℋ ℝ}
    (hg : Calibrated G c (v p)) (hd : Ev (d = Real.exp ((v p).κ * t p)))
    (hy : G.Dom (locate (v p) (t p) (x p)) 1)
    (hd₁ : G.Dom d 1)
    (hv : G.Drift k v p cap 1 M)
    (ht : G.Drift k t p cap d⁻¹ M)
    (hx : G.Drift k x p cap 1 M)
    (hf : G.Sym (k + (w.need c : ℕ∞)) (fun z : P × X 3 => φ z.1 z.2)
      (p, locate (v p) (t p) (x p)) (Sum.elim cap (fun _ => 1)) s M.left) :
    G.Sym k (fun q => pulse c (v q) (φ q) w (t q) (x q))
      p cap (s * d ^ (m (v p) + w.gain (v p) - k)) M := /-impl-/ by
  have hp : Ev (0 < d) := hd.mono fun h => h ▸ Real.exp_pos _
  have hq : G.Dom (1 : ℋ ℝ) d⁻¹ := by dominance only [hp, hd₁]
  have ht₁ := time_loss hg hd hd₁ 1 zero_lt_one
  have h := sym_pulse hg hd (R := 1) .refl
    (inflate hv d⁻¹ hq (by dominance only [ht₁, hp]))
    (inflate ht d⁻¹ hq (by dominance only)) hy
    (fun i => inflate (hx.apply i) d⁻¹ hq (by dominance! only [hp, wt_floor hg hp hd₁ i]))
    (w := w) (hf.cost (by
      rintro (i | i)
      · simp only [Sum.elim_inl]; dominance only [hq]
      · exact .refl))
  refine h.trade d⁻¹ (fun _ => .refl) ?_
  intro n hn
  have he := hp.mono fun h => Real.rpow_sub h (m (v p) + w.gain (v p)) k
  have hnk : n ≤ k := by exact_mod_cast hn
  dominance! only [hp, he, hd₁, hnk]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
