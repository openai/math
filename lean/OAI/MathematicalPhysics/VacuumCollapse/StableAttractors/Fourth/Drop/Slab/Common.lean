module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Scales
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Simple
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Stable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation

/-!
# Common slab estimates

Used by both `Extension` and `Solver`: ODE and principal symbol bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Dominance

open Filter Topology Function Set Ode

/-!
## The slow flows through the slab

For both momenta-following and wave transport: existence, low Jacobian,
and all-order bounds.
-/

section
open scoped Price
open Gauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Scales} {v : ℋ (ℝ → E → E)} {x : ℋ E}
  {z t : ℋ ℝ} {A : ℋ (ℝ → E →L[ℝ] E)}

private lemma prop_close [CompleteSpace E] (hA : Ev (Coeff A z t))
    (ht : ordinary.Dom (t-z) 1) {d : ℋ ℝ}
    (hb : ∀ r : ℋ ℝ, Ev (r ∈ uIcc z t) → ordinary.Dom (A r) d)
    (hp : PropSmall ordinary A z t) :
    ordinary.Dom (prop A z t - .id ℝ E) d := by
  have h : ordinary.Dom (prop A z t - prop A z z) ((t-z)*d) := by
    refine Dom.mvt_gap fun r hr => ⟨A r * prop A z r, ?_, ?_⟩
    · evt [hA, hr]; exact (hA.mono left_mem_uIcc hr).hasDerivAt
    · simpa only [mul_one] using (hb r hr).mul (hp r hr z (.all left_mem_uIcc))
  simpa only [prop_self] using h.trans (by dominance only [ht])

/-- Existence and displacement for a slow velocity field. -/
lemma fly [FiniteDimensional ℝ E] (ht : ordinary.Dom (t-z) 1)
    {C : ℝ} (hc : 0 < C)
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc z t) →
      ∀ y : ℋ E, Ev (‖y - x‖ ≤ C * s.w) →
      Ev (CAt ⊤ (uncurry v) (r, y)) ∧ ordinary.Dom (v r y) s.β) :
    Ev (Flows v z t x) ∧
    ∀ r : ℋ ℝ, Ev (r ∈ uIcc z t) → ordinary.Dom (flow v z r x - x) s.β := by
  apply stable_speed (V := s.β) (by dominance only [ht]) (s.room C hc)
  intro r hr y hy
  have hy' : Ev (‖y-x‖ ≤ C * s.w) := by evt [hy, s.tiny.1] with h ht'; price
  obtain ⟨hs, hb⟩ := hv r hr y hy'
  exact ⟨hs.mono fun h => regular_of_contDiffAt h (by simp), hb⟩

variable {ι : Type} [Axes E ι] {d e c f : ℋ ℝ}

/-- Widen a spatial cost `c` to `f`, using a low bound at order one
and borrowing `e*c² ≲ f` at higher orders. -/
lemma widen {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Gauge} {u : ℋ (E → F)}
    (hh : G.Sym ⊤ u x (fun _ => c) e)
    (hj : ∀ i : ι, G.Dom (pd i u x) 1)
    (hf : Ev (f ≠ 0)) (hc : G.Dom c f) (he : G.Dom (e*c^2) f) :
    G.Drift ⊤ u x (fun _ => f) f⁻¹ := by
  refine .of_pd_top hh.uc fun i => ?_
  have hs : G.Sym ⊤ (pd i u) x (fun _ => f) 1 :=
    ((hh.pd i le_top).drift.reprice (fun _ => hc)
      (fun _ => by simpa only [pow_two, ← mul_assoc, one_mul] using he)).sym (hj i)
  apply hs.mono
  dominance only [hf]

/-- Pointwise velocity hypotheses. -/
structure Slow (s : Scales) (d e c : ℋ ℝ) (v : ℋ (ℝ → E → E)) (r : ℋ ℝ)
    (y : ℋ E) : Prop where
  sm : Ev (CAt ⊤ (uncurry v) (r, y))
  speed : ordinary.Dom (v r y) s.β
  deriv : ordinary.Dom (fderiv ℝ (v r) y) d
  high : s.K.g.Sym ⊤ (uncurry v) (r, y) (Sum.elim (fun _ => s.S) (fun _ => c)) e

/-- Flow conclusions. -/
structure Trip (s : Scales) (d f : ℋ ℝ) (v : ℋ (ℝ → E → E)) (z t : ℋ ℝ)
    (x : ℋ E) : Prop where
  flows : Ev (Flows v z t x)
  sm : Ev (CAt ⊤ (fun p : ℝ × ℝ × E => flow v p.1 p.2.1 p.2.2) (z, t, x))
  move : ordinary.Dom (flow v z t x - x) s.β
  deriv : ordinary.Dom (fderiv ℝ (flow v z t) x - .id ℝ E) d
  high : s.K.g.Drift ⊤ (fun p : ℝ × ℝ × E => flow v p.1 p.2.1 p.2.2) (z, t, x)
    (Sum.elim (fun _ => s.S) (Sum.elim (fun _ => s.S) (fun _ => f))) f⁻¹

/-- Low displacement drift as final time and initial position vary. -/
lemma Trip.low [CompleteSpace E] (h : Trip s d f v z t x)
    (hv : ordinary.Dom (v t (flow v z t x)) d) :
    ordinary.Drift 1 (fun p : ℝ × E => flow v z p.1 p.2 - p.2) (t, x)
      (Sum.elim (fun _ => 1) (fun _ => 1)) d := by
  have hs : Ev (CAt 1 (fun p : ℝ × E => flow v z p.1 p.2) (t, x)) :=
    h.sm.mono fun h => (h.lower le_top).comp (t, x) (contDiffAt_const.prodMk contDiffAt_id)
  refine .build1 (.of_ev (hs.mono fun h => h.sub contDiffAt_snd)) ?_
  rintro (_|i)
  · simp only [Sum.elim_inl, mul_one]
    apply hv.congr
    evt [hs, h.flows] with hs hf
    rw [pd_inl _ (hs.diff1.fun_sub differentiableAt_snd)]
    exact (hf.hasDerivAt.sub_const x).deriv.symm
  · apply (h.deriv.eval (.const (axis E i))).congr
    evt [hs]
    have hf : DifferentiableAt ℝ (flow v z t) x :=
      hs.diff1.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
    rw [pd_inr _ (hs.diff1.fun_sub differentiableAt_snd)]
    exact (pd_of i (hf.hasFDerivAt.sub (hasFDerivAt_id x))).symm

/-- Slow hypotheses ⇒ flow and estimates, with spatial cost widened
from `c` to `f`; Z cost always S. Parameter d ≤ O(1) for the low
first derivative gain; parameter e for size of the high symbol bounds. -/
lemma flight [Fintype ι] (ht : ordinary.Dom (t-z) 1)
    {C : ℝ} (hc : 0 < C)
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc z t) →
      ∀ y : ℋ E, Ev (‖y - x‖ ≤ C * s.w) → Slow s d e c v r y)
    (hd : ordinary.Dom d 1) (hf : Ev (f ≠ 0)) (hcf : s.K.g.Dom c f)
    (he : s.K.g.Dom (e*c^2) f) (hS : s.K.g.Dom e (s.S/f)) :
    Trip s d f v z t x := by
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  have := FiniteDimensional.complete ℝ E
  obtain ⟨hflo, hm⟩ := fly ht hc (fun r hr y hy =>
    ⟨(hv r hr y hy).sm, (hv r hr y hy).speed⟩)
  have slow (r : ℋ ℝ) (hr : Ev (r ∈ uIcc z t)) : Slow s d e c v r (flow v z r x) := by
    exact hv r hr _ ((s.fits_room hc (hm r hr)).mono fun h => h.le)
  have sm : Ev (∀ r ∈ uIcc z t, CAt ⊤ (uncurry v) (r, flow v z r x)) :=
    Ev.forall_imp.mpr fun r hr => (slow r hr).sm

  -- Jacobian estimates on the trip and its subsegments.
  let A : ℋ (ℝ → E →L[ℝ] E) := fun r => fderiv ℝ (v r) (flow v z r x)
  have hj : Ev (∀ r ∈ uIcc z t, Joint 1 v r (flow v z r x)) := by
    evt [sm]; exact fun r hr => joint_of_contDiffAt ((sm r hr).lower le_top)
  have ha : Ev (Coeff A z t) := by evt [hflo, hj]; exact hflo.coeff_fderiv hj
  have hb (r : ℋ ℝ) (hr : Ev (r ∈ uIcc z t)) : ordinary.Dom (A r) d := (slow r hr).deriv
  have hp {G} : PropSmall G A z t :=
    (Mass.one ht).propSmall ha (fun r hr => (hb r hr).trans hd)

  refine ⟨hflo, ?_, hm t (.all right_mem_uIcc), ?_, ?_⟩
  · evt [hflo, sm]
    exact hflo.contDiffAt sm
  · apply (prop_close ha ht hb hp).congr
    evt [hflo, hj]
    rw [hflo.fderiv_eq_prop hj]
  -- High estimates: widening leaves a margin f⁻¹ for the positive spatial orders.
  refine drift_of_prop le_top hflo hf ((Mass.one ht).gauge _) ?_ hp t (.all right_mem_uIcc)
  intro r hr
  have high := (slow r hr).high
  constructor
  · apply (high.mono hS).cost
    rintro (_|_)
    · exact .refl
    · exact hcf
  · simp only [one_div]
    refine widen ?_ ?_ hf hcf he
    · exact high.comp (f := fun y => (r, y)) ((Fits.const r).prodMk Fits.id)
    · intro i
      apply Dom.of_ordinary
      simpa only [mul_one, pd] using ((slow r hr).deriv.trans hd).eval (.const (axis E i))
end

/-!
## Polarization of the principal symbol

Also cap and splitting lemmas.
-/

section
open scoped Est
open Gauge
open scoped EstAuto

namespace Scales
variable (s : Scales)

variable [Cur]

@[simp] lemma cap_zero (n) : s.cap n 0 = s.S := rfl
@[simp] lemma cap_succ (n) (i : Fin 3) : s.cap n i.succ = s.R^n := by simp [cap]

end Scales

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Axes E ι]
  {x : ℋ E} {c : ℋ (ι → ℝ)}

variable {s : Scales} {n : ℕ} {y : ℋ (X 4)}

lemma time_fits : s.K.g.Fits ⊤ (fun y => y 0) y (s.cap n) (fun _ => s.S) :=
  Fits.id.coord 0

lemma tail_fits : s.K.g.Fits ⊤ X.tail y (s.cap n) (fun _ => s.R^n) := by
  have hi : s.K.g.Fits ⊤ (fun y => y) y (s.cap n) (s.cap n) := .id
  simpa only [Scales.cap, X.tail_cons] using hi.xtail

lemma cons_fits {t : ℋ (E → ℝ)} {g : ℋ (E → X 3)}
    (ht : s.K.g.Fits ⊤ t x c (fun _ => s.S))
    (hg : s.K.g.Fits ⊤ g x c (fun _ => s.R^n)) :
    s.K.g.Fits ⊤ (fun y => X.cons (t y) (g y)) x c (s.cap n) := by
  refine Fits.xcons ht ?_
  simpa only [Scales.cap, X.tail_cons] using hg

end

private lemma Spatial.bound {f : ℋ (X 4 → ℝ)} {y : ℋ (X 4)} {s : ℋ ℝ} (h : Spatial f y s) :
    ordinary.Dom (f y) s := by
  simpa only [X.cons_tail] using h.val

/-! Slot weights for spatial polarization. -/

namespace Scales
/-- Slot weights for spatial momenta. -/
def ω (s : Scales) [Cur] : X 3 := X.cons 1 (fun _ => s.β)

lemma ω_bounds (s : Scales) (i) :
    ordinary.Dom s.β (s.ω i) ∧ ordinary.Dom (s.ω i) 1 ∧ s.K.Mag 0 (s.ω i) := by
  cases i using Fin.cases <;>
    simp only [ω, X.cons_zero, X.cons_succ] <;>
    exact ⟨by dominance only [s.β_small], by dominance only [s.β_small],
      by dominance only [s.β_mag]⟩

lemma ω_ne (s : Scales) : Ev (∀ i, s.ω i ≠ 0) := by
  evt [s.tiny.2.2.2.1] with h
  intro i
  cases i using Fin.cases <;> simp [ω, h.ne']

end Scales

variable {s : Scales} {a : ℋ (X 4 → Tensor2)} {y : ℋ (X 4)} {φ : ℋ (X 4 → ℝ)}

namespace Principal
open scoped PD
variable (ha : Principal s a y)
include ha

lemma bound (μ ν) : ordinary.Dom (a y μ ν) 1 := (ha.spa μ ν).bound

private lemma sym (μ ν) : Ev (a y μ ν = a y ν μ) := ha.symm.mono fun h => h μ ν

lemma tx (i : Fin 3) : ordinary.Dom (a y i.succ 1) s.β := by
  cases i using Fin.cases with
  | zero => exact ha.tt.bound.trans (by dominance only [s.β_small])
  | succ i => exact (ha.ty i).bound.congr (ha.sym _ _)

lemma pd_spa (i : Fin 3) (μ ν) : ordinary.Dom (pd i.succ a y μ ν) 1 := by
  have hd := ((ha.spa μ ν).pd (l := 1) i le_rfl).val
  simp only [mul_one] at hd
  apply hd.congr
  evt [ha.sm] with hs
  rw [pd_slice (f := fun y => a y μ ν)]
  · rw [X.cons_tail]; pdiff; rfl
  · rw [X.cons_tail]; apply CAt.diff1; est

end Principal

namespace Low
variable (h : Low s φ y)
include h

lemma p (i : Fin 3) : ordinary.Dom (pd i.succ φ y) (s.ω i) := by
  cases i using Fin.cases with
  | zero =>
    change ordinary.Dom (pd 1 φ y) 1
    dominance! only [h.tau_near]
  | succ i => simpa only [Scales.ω, X.cons_succ] using h.eta i

lemma comm (μ ν) : Ev (pds [μ, ν] φ y = pds [ν, μ] φ y) :=
  h.sm.mono fun hs => pd_comm _ _ (hs.lower le_top)

lemma Hess (j i : Fin 3) : ordinary.Dom (pds [j.succ, i.succ] φ y) (s.ω i/s.w) := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simpa only [Scales.ω, X.cons_zero, one_div] using! h.tt
    | succ j =>
      exact (h.spat j 0).trans (by simp only [Scales.ω, X.cons_zero]; dominance only [s.β_small])
  | succ i =>
    simp only [Scales.ω, X.cons_succ]
    exact (h.spat i j).congr (h.comm _ _)

end Low

/-- Characteristic vector of the phase. -/
def charVec (a : X 4 → Tensor2) (φ : X 4 → ℝ) (y : X 4) : X 4 :=
  fun μ => 2 * ∑ ν, a y μ ν * pd ν φ y

/-- Low hypotheses on coefficients and phase. We get
`charVec` unit in the Z component (near twice `a 0 1`) and O(β)
in spatial components. -/
structure Polar (s : Scales) (a : ℋ (X 4 → Tensor2)) (φ : ℋ (X 4 → ℝ)) (y : ℋ (X 4)) :
    Prop extends Low s φ y where
  pr : Principal s a y
  z : ordinary.Dom (pd 0 φ y) (s.β^2)

lemma Phase.polar (h : Phase s a φ y) (ha : Principal s a y) :
    Polar s a φ y := ⟨h.toLow, ha, h.z⟩

namespace Polar
variable (h : Polar s a φ y)
include h

lemma grad_bound (μ) : ordinary.Dom (pd μ φ y) 1 := by
  cases μ using Fin.cases with
  | zero => exact h.z.trans (by dominance only [s.β_small])
  | succ i => exact (h.p i).trans (s.ω_bounds i).2.1

lemma char_sm : Ev (CAt ⊤ (charVec a φ) y) := by
  evt [h.sm, h.pr.sm] with hs ha
  unfold charVec
  est

private lemma char_rest (μ) : ordinary.Dom (charVec a φ y μ - 2*a y μ 1 * pd 1 φ y) s.β := by
  have hr : ordinary.Dom (∑ i : Fin 2, a y μ i.succ.succ * pd i.succ.succ φ y) s.β :=
    .sum _ fun i _ => by dominance! only [h.pr.bound μ i.succ.succ, h.eta i]
  simp only [charVec, Fin.sum_univ_succ (n := 3), Fin.sum_univ_succ (n := 2)]

  have hm : ordinary.Dom (2 * (a y μ 0 * pd 0 φ y +
      ∑ i : Fin 2, a y μ i.succ.succ * pd i.succ.succ φ y)) s.β := by
    dominance only [h.pr.bound μ 0, h.z, s.β_small, hr]
  apply hm.congr
  evt []
  simp only [Fin.succ_zero_eq_one]
  ring

lemma char_x (i : Fin 3) : ordinary.Dom (charVec a φ y i.succ) s.β := by
  dominance only [h.char_rest i.succ, h.pr.tx i, h.grad_bound 1]

lemma char_near : ¬ ordinary.Dom (1 : ℋ ℝ) (charVec a φ y 0 - 2*a y 0 1) := by
  have he : Ev (charVec a φ y 0 - 2*a y 0 1 =
      charVec a φ y 0 - 2*a y 0 1 * pd 1 φ y + 2*a y 0 1*(pd 1 φ y - 1)) := by evt []; ring
  dominance! only [he, h.char_rest 0, h.tau_near, h.pr.bound 0 1, s.β_small]

lemma char_unit : ordinary.Dom (1 : ℋ ℝ) (charVec a φ y 0) := by
  dominance only [h.char_near, h.pr.mixed]

lemma char_ne : Ev (charVec a φ y 0 ≠ 0) := by dominance only [h.char_unit]

end Polar
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab
