module

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneFilm
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdTuneEasyFlight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Stable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Riding the film

The comoving velocity and its derivatives are controlled by a
decaying weight. Here we use that weight as an integrable
Gronwall multiplier in ordinary gauge. This gives Lipschitz
continuation, and also lets us compare trajectories and Jacobi
fields between the actual and reference films.

See `Film` for frames and winds; compare `Advance` for short
flights. `Strip.continue_strip`: Lipschitz preservation.
`Strip.transfer`: comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance

set_option autoImplicit false

noncomputable section
open scoped Dominance VDom
open Gauge Ray Set
open Lens (runs)
open scoped Accelerate

variable {s t : ℋ ℝ} {Z : ℋ (Phase 3)}

variable [Epoch] [Ladder]

open Wedge Cyl
variable {u : ℋ ℝ} {P : Gauge}

section
omit [Ladder]

lemma Windowed.near {Y : ℋ (Phase 3)} (w : Windowed P u t Z)
    (e : ¬ P.Dom (1 : ℋ ℝ) ‖Y-Z‖) : Windowed P u t Y :=
  ⟨w.toPatch.near e, w.depth⟩

lemma Windowed.relax (w : Windowed ordinary u t Z) : Windowed K.g u t Z :=
  ⟨⟨.of_ordinary w.top, w.neg, .of_ordinary w.lo⟩, .of_ordinary w.depth⟩

open MeasureTheory

lemma charge (d : Desk) (h : ordinary.Dom (D u s) 1) (g : ordinary.Dom (D u t) 1) :
    Ode.Mass ordinary (gain u) s t := by
  let a := shellGain rates * rates.κ
  have ne : a ≠ 0 := (mul_pos (power d) d.good.pos).ne'
  have i : Ev (IntervalIntegrable (gain u) volume s t) := by
    evt []
    apply Continuous.intervalIntegrable
    unfold gain D; simp only [depth_rpow]
    fun_prop
  refine ⟨i, Dom.mono_left (show ordinary.Dom (gain u t / a - gain u s / a) 1 by
    vdom [gain_bd d h, gain_bd d g]) ?_⟩
  evt [i]
  have nn (r : ℝ) : 0 ≤ gain u r := Real.rpow_nonneg (depth_pos ..).le _
  rw [uIcc, integral_Icc_eq_integral_Ioc, ← uIoc,
    ← intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  simp only [abs_of_nonneg (nn _)]
  have deriv (r : ℝ) : HasDerivAt (fun r => gain u r / a) (gain u r) r := by
    unfold gain D; simp only [depth_rpow]
    have q := ((hasDerivAt_id' r).sub_const u).const_mul a
    simpa [ne] using q.exp.div_const a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => deriv r) i]

end

abbrev refFilm : ℋ (ℝ → GField) := roll sheet
abbrev refPath : ℋ (ℝ → ℝ → Phase 3 → ℝ → Phase 3) :=
  fun u s Z r => flow (refFilm u) 0 s r Z

/-- A flight in the reference, uniformly in an ordinary bounded
phase patch as the depth decreases. -/
structure Strip (u s t : ℋ ℝ) (Z : ℋ (Phase 3)) : Prop where
  flows : Ev (Flows (refFilm u) 0 s t Z)
  phase (r : ℋ ℝ) : Ev (r ∈ uIcc s t) → Windowed ordinary u r (refPath u s Z r)

local notation "V" => (rhs (refFilm u) 0)

namespace Strip
variable (b : Booth) (c : Strip u s t Z)
include b c

omit [Ladder] in
lemma mass : Ode.Mass ordinary (gain u) s t :=
  charge b.toDesk (c.phase _ (.all left_mem_uIcc)).depth (c.phase _ (.all right_mem_uIcc)).depth

lemma continue_strip {Y : ℋ (Phase 3)} {ε δ : ℋ ℝ}
    (gap : ¬ ordinary.Dom δ ε) (small : Cv δ 0)
    (start : ordinary.Dom (Y-Z) ε) :
    Strip u s t Y ∧ ordinary.Dom (refPath u s Y t - refPath u s Z t) ε := by
  rw [cv_zero_iff] at small
  have w (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) (y : ℋ (Phase 3))
      (hy : ordinary.Dom (y-refPath u s Z r) δ) : Windowed ordinary u r y :=
    (c.phase r hr).near (by dominance only [hy, small])
  have m := c.mass b
  obtain ⟨flow, d⟩ := Ode.stable_gronwall (v := V) (x := Y)
    (z := refPath u s Z) (g := fun r => V r (refPath u s Z r))
    (c.flows.mono fun f => f.sol.deriv)
    (c.flows.mono fun f => f.ode.sol.continuousOn_velocity.intervalIntegrable)
    m.1 (m.gronwall (fun _ _ => Dom.refl.abs_left)) m gap
    (by simpa [refPath, flow_self] using start)
    (fun _ _ => .self_pair _)
    (fun r hr y hy =>
      have e : ordinary.Dom (y-refPath u s Z r) δ := by vdom [hy]
      ⟨((w r hr y e).good (b.film.fields _)).mono fun h => h.regular,
        dom_diff (by dominance only) fun z h =>
          have k := (b.sheet_wind (w r hr z (by dominance only [h, e]))).curryR
          ⟨k.uc.diff (by decide), (k.D_one 0).val⟩⟩)
  have wc (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) : Windowed ordinary u r (refPath u s Y r) :=
    w r hr _ ((d _ hr).trans (by dominance only [gap]))
  exact ⟨⟨runs flow (fun r hr => (wc r hr).good (b.film.fields _)), wc⟩,
    d _ (.all right_mem_uIcc)⟩

lemma variation : Lens.Variation (refFilm u) s t Z :=
  Lens.vary (c.mass b) c.flows fun r hr => ((b.sheet_wind (c.phase r hr)).curryR.D_one 0).val

lemma deriv_bd : ordinary.Dom (fderiv ℝ (flow (refFilm u) 0 s t) Z) 1 :=
  (c.variation b).bound

end Strip

/-! ## Stability to the perturbed film in the fine gauge

To transfer a strip need a full clear tube around it
(`Tint` at comoving phases within power-small distances).
We only need this on flights of subpower duration. Apply
`Ode.transfer_tiny`: pay with the known reference propagator
bound, bounded reference field symbol (here even with integrable
gain), and symbol comparison of fields from shell comparison.
-/

abbrev realFilm : ℋ (ℝ → GField) := roll aligned0

abbrev Same {E : Type} [SeminormedAddCommGroup E] (x y : ℋ E) : Prop :=
  ¬ K.Lo 0 (x-y)

omit [Epoch] [Ladder] in
lemma tiny_iff {E : Type} [SeminormedAddCommGroup E] {x y : ℋ E} :
    Ode.OdeTiny K.g (x-y) ↔ Same x y := by
  unfold Ode.OdeTiny
  constructor <;> intro h <;> dominance only [h]

structure Tint (u t : ℋ ℝ) (Z : ℋ (Phase 3)) : Prop where
  glass : Glass aligned0 (imageOf u t Z)
  gap : K.g.Sym 3 (aligned0-ground) (imageOf u t Z) 1 (sep * D u t ^ 2)

structure Transfer (u s t : ℋ ℝ) (Z Y : ℋ (Phase 3)) : Prop where
  strip : Strip u s t Z
  path : Ev (Flows (realFilm u) 0 s t Y)
  point : Same (flow (realFilm u) 0 s t Y) (refPath u s Z t)
  jac : Same (fderiv ℝ (flow (realFilm u) 0 s t) Y)
    (fderiv ℝ (flow (refFilm u) 0 s t) Z)

lemma Strip.transfer (b : Booth) {Y : ℋ (Phase 3)} (c : Strip u s t Z)
    (span : K.g.Dom (t-s) 1) (close : Same Y Z)
    (tube : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      ∀ y : ℋ (Phase 3), Same y (refPath u s Z r) → Tint u r y) :
    Transfer u s t Z Y := by
  have win (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) (y : ℋ (Phase 3))
      (e : Same y (refPath u s Z r)) : Windowed K.g u r y :=
    (c.phase r hr).relax.near (by dominance only [e])
  obtain ⟨f, _, jac, step⟩ := Ode.transfer_tiny (v := V) (w := rhs (realFilm u) 0) (ε := sep)
    (by dominance only [sep_small]) span (c.flows.mono fun f => f.ode)
    ((c.variation b).prop K.g) (tiny_iff.mpr close) fun r hr y hy =>
      have e := tiny_iff.mp hy
      have w := win r hr y e
      have tint := tube r hr y e
      have g := gain_bd b.toDesk w.depth
      have a := w.compare b.toDesk b.toDesk.base_film tint.glass b.film
        (.of_ordinary sep_one) tint.gap (fun x => (b.reference_gap x).of_ordinary)
      ⟨(b.sheet_wind w).mono g, (a.lower (by decide)).mono (by dominance only [g])⟩
  refine ⟨c, runs f ?_, tiny_iff.mp (step _ (.all right_mem_uIcc)), tiny_iff.mp jac⟩
  intro r hr
  have e := tiny_iff.mp (step r hr)
  exact (win r hr _ e).good (tube r hr _ e).glass

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance
