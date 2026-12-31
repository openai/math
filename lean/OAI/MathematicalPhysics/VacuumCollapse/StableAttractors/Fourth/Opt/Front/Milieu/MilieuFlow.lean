module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu.Road
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Clamp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Sym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Stable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# Rays in comoving tail coordinates; tail sections

An ingredient in the optical-front construction (EOpt.2). Along
a tail segment we get gains on the state and better gains on
its angular position. The field estimates have three levels:
low with ordinary constants, high with two tier-dependent fees.
Accordingly we prove three bounds on mixed derivatives of
the flow minus the identity, with these gains. (The time variable
is the final time; we will fix an initial slice.)

Here we apply box ODE estimates to the **change** from initial
data, with the initial data as parameters. In that equation a
sufficient state box has widths shrinking as powers of the depth;
the high-tier boxes also divide those widths by a fee. For the
parameter box the only scales, besides fees, are angular ones, and
even those arise only on short fronts.

We also prove zeroth-order stability/continuation criteria,
including negligible-error matching to approximate axis rays.

Then we construct the front, verify we indeed have solutions,
and match the axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section
open scoped Dominance Price VDom

open Set Gauge
open Ep (K rates)
open scoped Accelerate

/-! ## Calculus for boxes -/

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℋ E} {f : ℋ (E → F)} {G : Gauge} {k : ℕ∞} {w : ℋ ℝ}

/-- To get the tiny box drift size w/fee: low estimates handle
a single derivative; otherwise transfer two cost factors. -/
private theorem shrink {c : ℋ (ι → ℝ)} {b d : ℋ ℝ}
    (h : G.Sym k f x (fun i => b * c i) (b * w))
    (lo : G.Sym 1 f x 1 w)
    (hc : ∀ i, G.Dom (1 : ℋ ℝ) (c i))
    (hb : G.Dom (1 : ℋ ℝ) b) (hd : G.Dom (b ^ 100) d) :
    G.Drift k f x (fun i => d * c i) (w/d) := by
  refine ⟨h.uc, ?_⟩
  rintro (_ | ⟨i, _ | ⟨j, l⟩⟩) hn hl _
  · contradiction
  · apply (lo.bound [i] le_rfl).trans
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Pi.one_apply]
    dominance only [hb, hd, hc i]
  · apply (h.bound _ hl).trans
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    apply Dom.mul_real _ (Dom.list_prod _ fun _ _ => by dominance only [hb, hd])
    dominance only [hb, hd]

private theorem secant_cost [Fintype ι] {y : ℋ E} {c : ℋ ℝ}
    (hd : ∀ z : ℋ E, Ev (z ∈ segment ℝ y x) → ordinary.Drift 1 f z 1 c) :
    ordinary.Dom (f x - f y) (c * ‖x-y‖) :=
  drift_segment hd fun i => by
    simp only [Pi.one_apply, one_mul]
    exact Dom.self_norm.clm (Axes.coord i)

end

/-! ## The tail flow -/

variable [Epoch] [Climate] {j : Task} {a s t : ℋ ℝ}

open MeasureTheory Ode

/-- Decaying mass profile for tail integrals. -/
def fuel (j : Task) [Cur] (a t : ℝ) := j.d a t ^ (weak / 4)

private theorem Dusk.mass (h : Dusk j a t) (hle : Ev (s ≤ t)) :
    Mass ordinary (fuel j a) s t := by
  unfold fuel
  simp only [Task.d, ite_eq_left h.tail, Wedge.depth, ← Real.exp_mul]
  constructor
  · exact .all (Continuous.intervalIntegrable (by fun_prop) _ _)
  · have C : 0 < rates.κ * (weak / 4) := by price only [Climate.κ, weak_range]
    have ht : ordinary.Dom (fuel j a t / (rates.κ * (weak/4))) 1 := by
      unfold fuel
      dominance only [h.small, weak_range, C]
    apply ht.mono_left
    simp only [fuel, Task.d, ite_eq_left h.tail, Wedge.depth, ← Real.exp_mul]
    evt [hle]
    rw [uIcc_of_le hle, Real.norm_of_nonneg (integral_nonneg (fun x => abs_nonneg _)),
      Real.norm_of_nonneg (by positivity), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle]
    simp only [Real.abs_exp, show ∀ x : ℝ, rates.κ * (x-a) * (weak/4) =
        rates.κ * (weak/4) * x - rates.κ * (weak/4) * a from fun x => by ring]
    rw [intervalIntegral.integral_comp_mul_sub _ C.ne', integral_exp, smul_eq_mul,
      mul_sub, div_eq_inv_mul _ (rates.κ * (weak/4))]
    exact sub_le_self _ (by positivity)

/-! ### Flow changes and boxes

`speed` is the componentwise scale of the field; low and high input
symbol bounds at this scale come via `Flowing`. `width` (our target
scale) is bigger to absorb the time integral. `pre` gives derivative
costs for the high-tier bounds, excluding tier fees.
-/

abbrev J := Fin 3 ⊕ Fin 3
abbrev State := Ray.Phase 3

def run (j : Task) [Cur] (a s t : ℝ) (z : State) : State :=
  Ray.flow (j.metric a .interior) 0 s t z

def gap (j : Task) [Cur] (a s : ℝ) (z : State × ℝ) :=
  run j a s z.2 z.1 - z.1

def gain := weak/2

/-- Phase multiplier picking a separate rate for the
angular position coordinates. -/
def slots (other angular : ℝ) : J → ℝ :=
  Sum.elim (Fin.cases other (fun _ => angular)) (fun _ => other)

def speed (d : ℝ) : J → ℝ :=
  slots (d ^ weak) (d ^ (0.8 : ℝ))

def width (d : ℝ) : J → ℝ :=
  slots (d ^ gain) (d ^ (0.67 : ℝ))

section
omit [Epoch] [Climate]

private theorem JC {P : J → Prop} (long : P (.inl 0))
    (side : ∀ i : Fin 2, P (.inl i.succ)) (mom : ∀ i, P (.inr i)) (i : J) : P i := by
  rcases i with i|i
  · exact Fin.cases long side i
  · exact mom i

@[simp] theorem slots_long (b c : ℝ) : slots b c (.inl 0) = b := rfl
@[simp] theorem slots_ang (b c : ℝ) (i : Fin 2) : slots b c (.inl i.succ) = c := by
  simp [slots]
@[simp] theorem slots_mom (b c : ℝ) (i) : slots b c (.inr i) = b := rfl

end

omit [Climate] in
theorem width_pos (j : Task) (a t : ℋ ℝ) (i) : Ev (0 < width (j.d a t) i) := by
  evt [d_pos j a t] with hp
  cases i using JC <;> simp only [width, slots_long, slots_ang, slots_mom] <;>
    exact Real.rpow_pos_of_pos hp _

theorem width_bd (h : Dusk j a t) (i) :
    ordinary.Dom (width (j.d a t) i) 1 := by
  cases i using JC <;> simp only [width, slots_long, slots_ang, slots_mom, gain]
  all_goals dominance only [h.small, weak_range]

theorem width_mono (j : Task) (a : ℋ ℝ) (h : Ev (s ≤ t)) (i) :
    ordinary.Dom (width (j.d a s) i) (width (j.d a t) i) := by
  cases i using JC <;> simp only [width, slots_long, slots_ang, slots_mom, gain]
  all_goals dominance only [d_pos j a s, d_pos j a t, d_mono j a h, weak_range]

theorem speed_le (h : Dusk j a t) (i) :
    ordinary.Dom (speed (j.d a t) i) (fuel j a t * width (j.d a t) i) := by
  cases i using JC <;> simp only [width, speed, slots_long, slots_ang, slots_mom, fuel, gain]
  all_goals dominance only [h.small, weak_range]

def phase (j : Task) [Cur] (a t : ℝ) (i : J) := j.phaseCap a t (.inr i)

def pre (j : Task) [Cur] (a t : ℝ) : J ⊕ Unit → ℝ :=
  Sum.elim (phase j a t) (fun _ => 1)

section
omit [Climate]

@[simp] theorem phase_long (j : Task) [Cur] (a t : ℝ) :
    phase j a t (.inl 0) = 1 := by
  unfold phase Task.phaseCap Task.cap
  split <;> rfl

@[simp] theorem phase_ang (j : Task) [Cur] (a t : ℝ) (i : Fin 2) :
    phase j a t (.inl i.succ) = if j.quick then (j.ti a t i)⁻¹ else 1 := by
  unfold phase Task.phaseCap Task.cap
  split <;> rfl

@[simp] theorem phase_mom (j : Task) [Cur] (a t : ℝ) (i) :
    phase j a t (.inr i) = 1 := rfl

end

theorem phase_anti (j : Task) (a : ℋ ℝ) (h : Ev (s ≤ t)) (i) :
    ordinary.Dom (phase j a t i) (phase j a s i) := by
  cases i using JC with
  | long | mom => simp only [phase_long, phase_mom]; exact .refl
  | side i =>
    simp only [phase_ang]
    split
    · dominance only [ti_order i (d_mono j a h), ti_pos j a s i]
    · exact .refl

theorem phase_lower (h : Dusk j a t) (i) :
    ordinary.Dom (1 : ℋ ℝ) (phase j a t i) := by
  cases i using JC with
  | long | mom => simp only [phase_long, phase_mom]; exact .refl
  | side i =>
    simp only [phase_ang]
    split
    · dominance only [(h.ti i).1, h.small, ti_pos j a t i]
    · exact .refl

theorem phase_width (h : Dusk j a t) (i) :
    ordinary.Dom (phase j a t i * width (j.d a t) i) 1 := by
  have hw := width_bd h i
  cases i using JC with
  | long | mom => simpa only [phase_long, phase_mom, one_mul]
  | side i =>
    simp only [phase_ang]
    split
    · simp only [width, slots_ang]
      dominance only [(h.ti i).2, h.small]
    · simpa

variable {o : Office .interior j} {z : ℋ State}

/-! ### The flow estimates

Through `Course.long` and `Course.transverse`: mixed-derivative
bounds on the `gap` at componentwise scale `width`, in the high
case up to ledger fees (`Ink`).
-/

/-- Momentum regime for tail rays. -/
structure Diving (p : ℋ (X 3)) : Prop where
  bound : ordinary.Dom p 1
  sign : Ev (p 0 < 0)
  lower : ordinary.Dom (1 : ℋ ℝ) (p 0)

/-- A seed at time s reaches t, and the field estimates apply
along the trajectory. -/
structure Course (o : Office .interior j) (a s t : ℋ ℝ) (z : ℋ State) : Prop where
  valid : Valid o
  le : Ev (s ≤ t)
  flows : Ev (Ray.Flows (j.metric a .interior) 0 s t z)
  along (r : ℋ ℝ) : Ev (r ∈ uIcc s t) →
    Dusk j a r ∧ Diving (run j a s r z).2 ∧ Flowing .interior j a o.B (r, run j a s r z)

namespace Course

variable (h : Course o a s t z)
include h

omit [Climate] in
theorem dusk : Dusk j a t := (h.along t (.all right_mem_uIcc)).1

omit [Climate] in
theorem diving : Diving (run j a s t z).2 := (h.along t (.all right_mem_uIcc)).2.1

omit [Climate] in
theorem reg : Ev (CAt ⊤ (gap j a s) (z, t)) := by
  evt [h.flows, h.valid.ambient.smooth] with hf hm
  have hreg := hf.reg_of (k := ⊤)
    (fun r _ => by simpa using (hm a).1 _ trivial)
    (fun r _ => contDiffAt_const)
  exact (hreg.comp (f := fun x : State × ℝ => (s, x.2, x.1)) (z, t) (by fun_prop)).sub
    (by fun_prop)

end Course

omit [Climate] in
private theorem row_low {r : ℋ ℝ} (hf : Flowing .interior j a o.B (r, z)) (i : J) :
    ordinary.Sym 64 (fun p => Axes.coord i (j.field a .interior p))
      (r, z) 1 (speed (j.d a r) i) := by
  cases i using JC with
  | long | mom => simp only [speed, slots_long, slots_mom]; exact hf.low.coord _
  | side i => simp only [speed, slots_ang]; exact hf.angular.coord i

omit [Climate] in
private theorem row_high {r : ℋ ℝ} (hf : Flowing .interior j a o.B (r, z)) (i : J) :
    o.B.Ink 60 100 (fun p => Axes.coord i (j.field a .interior p))
      (r, z) (j.phaseCap a r) (speed (j.d a r) i) := by
  intro k
  cases i using JC with
  | long | mom => simp only [speed, slots_long, slots_mom]; exact (hf.field k).coord _
  | side i => simp only [speed, slots_ang]; exact (hf.wide k).coord i

private theorem fuel_small (h : Dusk j a t) : ordinary.Dom (fuel j a t) 1 := by
  unfold fuel
  dominance only [weak_range, h.small]

/-- At fixed time: the decaying Lipschitz cost will give cheap Gronwall. -/
private theorem cheap {r : ℋ ℝ} (hd : Dusk j a r)
    (hf : Flowing .interior j a o.B (r, z)) :
    ordinary.Drift 1 (fun y => j.field a .interior (r, y)) z 1 (fuel j a r) := by
  have fit : ordinary.Fits 64 (fun y => (r, y)) z 1 (Sum.elim (fun _ => 1) (fun _ => 1)) :=
    (Gauge.Fits.const r).prodMk .id
  refine (((hf.low.cost fun i => by cases i <;> exact .refl).comp fit).drift.lower
    (by decide)).mono ?_
  unfold fuel
  dominance +defeq only [hd.small, weak_range]

namespace Course

variable (h : Course o a s t z)
include h

private theorem val (i) :
    ordinary.Dom (Axes.coord i (gap j a s (z, t))) (width (j.d a t) i) := by
  refine ((h.dusk.mass h.le).dom_integral
    (f := fun r => Axes.coord i (j.field a .interior (r, run j a s r z))) ?_).congr ?_
  · intro r hr
    obtain ⟨hd, -, hf⟩ := h.along r hr
    refine ((row_low hf i).val.trans (speed_le hd i)).trans
      ((width_mono _ _ ?_ _).mul_left _)
    evt [hr, h.le] with hr hle
    rw [uIcc_of_le hle] at hr
    exact hr.2
  · evt [h.flows] with hf
    have sol : Ode.Sol (fun r y => j.field a .interior (r, y)) (fun r => run j a s r z)
        (uIcc s t) := hf.ode.sol
    refine ((Axes.coord i).intervalIntegral_comp_comm
      sol.continuousOn_velocity.intervalIntegrable).trans (congrArg _ ?_)
    rw [sol.integral_velocity]
    simp [gap, run]

omit [Climate] in
theorem sub {r : ℋ ℝ} (hr : Ev (r ∈ uIcc s t)) : Course o a s r z where
  valid := h.valid
  le := by
    evt [hr, h.le] with hr hle
    rw [uIcc_of_le hle] at hr
    exact hr.1
  flows := by
    evt [hr, h.flows] with hr hf
    exact hf.mono hr
  along u hu := h.along u (Ode.mem_of_prefix hr hu)

/-- RHS in the gap ODE. -/
private def shifted (j : Task) [Cur] (a : ℝ) (x : State) (r : ℝ) (e : State) :=
  j.field a .interior (r, e + x)

private theorem exp (G : Gauge) :
    G.Dom (Real.exp (∫ r in uIcc s t,
      ‖fderiv ℝ (shifted j a z r) (gap j a s (z, r))‖)) 1 := by
  refine ((h.dusk.mass h.le).gronwall ?_).of_ordinary
  intro r hr
  obtain ⟨hd, -, hf⟩ := h.along r hr
  have he : ordinary.Drift 1 (shifted j a z r) (gap j a s (z, r)) 1 (fuel j a r) := by
    refine Drift.comp (g := fun y => j.field a .interior (r, y)) ?_
      (Gauge.Fits.id.add (.const z))
    simpa only [gap, sub_add_cancel] using! cheap hd hf
  exact (he.d1_one le_rfl).norm

/-- Common box argument. Parameter is the phase-space launch z;
f is the fee (just 1 in low orders); c pays for the field costs
including any fee. Give estimates along the course for the field
components: positive derivatives, size speed/f with time cost f,
phase costs c.

Idea: at time r, phase derivatives of the field cost c(r). Thus in
the gap ODE we can take a parameter box with costs c(s) (since they
dominate); we can take state widths width/f as these also respect the
costs c(r). Those state widths are simultaneously large enough:
integrating speed/f allows width/f. We apply `BoxField` technology,
which also handles time derivatives of the gap. There's no fee
inflation on integration: already the unscaled Jacobian in the
state variable pays an ordinary Gronwall factor (via low estimates),
and the widths expand. Zeroth order via direct integration (size width).
-/
private theorem rows {G : Gauge} {k : ℕ∞} {c : ℋ (ℝ → J → ℝ)} {f : ℋ ℝ}
    (hk : 1 ≤ k) (hf : G.Dom (1 : ℋ ℝ) f)
    (input : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ i,
      G.Dom (c r i) (c s i) ∧ G.Dom (c r i * width (j.d a r) i) f ∧
      G.Drift k (fun p => Axes.coord i (j.field a .interior p))
        (r, run j a s r z) (Sum.elim (fun _ => f) (c r)) (speed (j.d a r) i / f))
    (i : J) :
    G.Sym k (fun p => Axes.coord i (gap j a s p))
      (z, t) (Sum.elim (c s) (fun _ => f)) (width (j.d a t) i) := by
  let d : ℋ (ℝ → J → ℝ) := fun r i => f / width (j.d a r) i
  have box : BoxField G k (shifted j a) z (fun r => gap j a s (z, r)) s t
      (c s) d (fun _ => f) := by
    refine BoxField.of_gronwall hk ((h.dusk.mass h.le).gauge G) ?_ ?_ ?_ (h.exp G)
    · intro r hr
      obtain ⟨hd, -, hv⟩ := h.along r hr
      refine ⟨(fuel_small hd).of_ordinary.trans hf, fun i => ⟨?_, ?_⟩⟩
      · simp only [shifted, gap, sub_add_cancel]
        refine ((row_low hv i).val.trans (speed_le hd i)).of_ordinary.trans ?_
        unfold d
        dominance only [hf, fuel_small hd]
      · have fit : G.Fits k (fun p : State × ℝ × State => (p.2.1, p.2.2 + p.1))
            (z, r, gap j a s (z, r))
            (Sum.elim (c r) (Sum.elim (fun _ => f) (c r)))
            (Sum.elim (fun _ => f) (c r)) :=
          (Gauge.Fits.fst_proj.comp .snd_proj).prodMk
            ((Gauge.Fits.snd_proj.comp .snd_proj).add .fst_proj)
        refine (((Drift.comp (g := fun p => Axes.coord i (j.field a .interior p))
          (s := speed (j.d a r) i / f) ?_ fit).mask le_top).cost ?_).mono ?_
        · simp only [gap, sub_add_cancel]
          exact (input r hr i).2.2
        · rintro (l|(_|l))
          · exact (input r hr l).1
          · exact .refl
          · change G.Dom (c r l) (d r l)
            unfold d
            dominance only [(input r hr l).2.1, width_pos j a r l]
        · unfold d
          dominance only [speed_le hd i]
    · intro r hr u hu l
      have hu' : Ev (u ≤ r) := by
        evt [hu, (h.sub hr).le] with hu hl
        rw [uIcc_of_le hl] at hu
        exact hu.2
      unfold d
      dominance only [width_mono j a hu' l]
    · refine Ev.forall_imp.mpr fun r hr => ?_
      evt [(h.sub hr).reg] with hg
      exact (hg.lower le_top).comp r (contDiffAt_const.prodMk contDiffAt_id)
  refine (((box.drift_sol (a := fun _ => s) (y := gap j a s)
    ?_ (.const _) ?_ i).mask (by simp)).mono ?_).sym (h.val i).of_ordinary
  · intro r hr
    refine ⟨(UCAt.of_ev (h.sub hr).reg).lower le_top, ?_⟩
    evt [(h.sub hr).flows] with hv
    have hc : ContinuousAt (fun q : State × ℝ => (s, q.2, q.1)) (z, r) := by fun_prop
    filter_upwards [hc.eventually hv.eventually] with q hq
    simp only [gap, shifted, sub_add_cancel]
    exact hq.hasDerivAt.sub_const _
  · intro l
    simp only [gap, run, Ray.flow_self, sub_self]
    exact .const _
  · unfold d
    dominance only [hf]

private theorem low (i) :
    ordinary.Sym 64 (fun p => Axes.coord i (gap j a s p))
      (z, t) 1 (width (j.d a t) i) := by
  refine (h.rows (c := fun _ => 1) (by decide) .refl ?_ i).cost fun i => by
    cases i <;> exact .refl
  intro r hr l
  obtain ⟨hd, -, hf⟩ := h.along r hr
  simp only [Pi.one_apply, one_mul, div_one]
  exact ⟨.refl, width_bd hd l, (row_low hf l).drift.cost fun i => by cases i <;> exact .refl⟩

private theorem high (i) :
    o.B.Ink 60 101 (fun p => Axes.coord i (gap j a s p))
      (z, t) (pre j a s) (width (j.d a t) i) := by
  intro k
  have hfee := o.B.paid k 101
  have hk : 1 ≤ o.B.order k 60 := by unfold Ledger.order; split <;> simp
  refine ((h.rows (c := fun r i => o.B.loss k 101 * phase j a r i)
    hk hfee ?_ i).cost ?_).mono ?_
  · intro r hr l
    obtain ⟨hd, -, hf⟩ := h.along r hr
    refine ⟨.mul_left (phase_anti j a (h.sub hr).le l).of_ordinary _, ?_, ?_⟩
    · dominance only [phase_width hd l]
    refine (shrink (row_high hf l k) (((row_low hf l).lower (by decide)).of_ordinary)
      ?_ (o.B.paid k 100) (o.B.wide k 100)).cost ?_
    · rintro (_|i)
      · exact .refl
      exact (phase_lower hd i).of_ordinary
    · rintro (_|i)
      · simp only [Task.phaseCap, Sum.elim_inl, mul_one]
        exact .refl
      · exact .refl
  · rintro (i|_)
    · exact .refl
    · simp only [pre, Sum.elim_inr, mul_one]; exact .refl
  · dominance only [hfee]

theorem long :
    ordinary.Sym 64 (fun p => (gap j a s p).1 0) (z, t) 1 (j.d a t ^ gain) ∧
    o.B.Ink 60 101 (fun p => (gap j a s p).1 0) (z, t) (pre j a s) (j.d a t ^ gain) :=
  ⟨h.low (.inl 0), h.high (.inl 0)⟩

theorem transverse :
    ordinary.Sym 64 (fun p => X.tail (gap j a s p).1) (z, t) 1 (j.d a t ^ (0.67 : ℝ)) ∧
    o.B.Ink 60 101 (fun p => X.tail (gap j a s p).1) (z, t)
      (pre j a s) (j.d a t ^ (0.67 : ℝ)) := by
  refine ⟨.pi fun i => ?_, .pi fun i => ?_⟩
  · simpa only [width, slots_ang] using! h.low (.inl i.succ)
  · simpa only [width, slots_ang] using! h.high (.inl i.succ)

theorem gain_bound : ordinary.Dom (j.d a t ^ gain) 1 :=
  width_bd h.dusk (.inl 0)

theorem gain_order :
    ordinary.Dom (j.d a s ^ (0.67 : ℝ)) (j.d a t ^ (0.67 : ℝ)) :=
  width_mono _ _ h.le (.inl 1)

end Course

/-! ### Existence and matching

`Room.reach`: approximate solution (or reference path) with error
parameter ε. Gronwall cost cheap even allowing long tails. Stay
inside a state tube with room, so get a course and the preceding
mixed derivative results. When errors are negligible in the power
gauge we can take ε any suitably small non-negligible scale (`near`),
thus in particular get matching to negligible errors (`tracks`).
-/

omit [Epoch] [Climate] in
theorem Diving.near {p q : ℋ (X 3)} (h : Diving p) (hq : Tiny (q-p)) : Diving q where
  bound := by vdom [h.bound, hq]
  sign := by vdom [h.sign, h.lower, hq]
  lower := by vdom [h.lower, hq]

omit [Climate] in
theorem Diving.flows (h : Diving z.2) (hv : Valid o) (hj : j.tail)
    (hp : Permit .interior j a (Ray.event t z)) :
    Ev (Ray.Good (j.metric a .interior) 0 t z) ∧
    Dusk j a t ∧ Diving z.2 ∧ Flowing .interior j a o.B (t, z) := by
  refine ⟨?_, ⟨hj, (hp.deep hj).2.1, hp.depth⟩, h,
    hv.ambient.flows a (t, z) hp h.bound (by vdom [h.lower]) (fun _ => ⟨h.sign, h.lower⟩)⟩
  evt [hv.ambient.smooth, h.sign] with hs hp
  refine Ray.good_null.mpr ⟨?_, fun he => hp.ne (by rw [he]; rfl)⟩
  exact ⟨((hs a).1 _ trivial).lower le_top, .of_forall (hs a).2.1⟩

/-- Tube with room around an approximate solution; fuel is the
Gronwall weight. We use this around axes and around constant states. -/
structure Room (o : Office .interior j) (a s t δ : ℋ ℝ) (p : ℋ (ℝ → State)) : Prop where
  valid : Valid o
  tail : j.tail
  le : Ev (s ≤ t)
  tiny : Tiny δ
  reg : Ev (COn 1 p (uIcc s t))
  dives (r : ℋ ℝ) : Ev (r ∈ uIcc s t) → Diving (p r).2
  room (r : ℋ ℝ) : Ev (r ∈ uIcc s t) →
    ∀ x : ℋ (X 3), Ev (dist x (p r).1 ≤ |δ|) → Permit .interior j a (X.cons r x)

namespace Room

variable {p : ℋ (ℝ → State)} {δ : ℋ ℝ} (h : Room o a s t δ p)

include h

omit [Climate] in
private theorem flows (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t))
    (z : ℋ State) (hz : Ev (‖z - p r‖ ≤ |δ|)) :
    Ev (Ray.Good (j.metric a .interior) 0 r z) ∧
    Dusk j a r ∧ Diving z.2 ∧ Flowing .interior j a o.B (r, z) :=
  ((h.dives r hr).near (by vdom [hz, h.tiny])).flows h.valid h.tail
    (h.room r hr z.1 (by vdom [hz]))

omit [Climate] in
theorem here (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) :
    Dusk j a r ∧ Diving (p r).2 ∧ Flowing .interior j a o.B (r, p r) :=
  (h.flows r hr _ (.all (by simp))).2

private theorem lip (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t))
    (z : ℋ State) (hz : Ev (‖z - p r‖ ≤ |δ|)) :
    ordinary.Dom (j.field a .interior (r, z) - j.field a .interior (r, p r))
      (fuel j a r * ‖z - p r‖) := by
  refine secant_cost (f := fun y => j.field a .interior (r, y)) fun w hw => ?_
  obtain ⟨-, hd, -, hv⟩ := h.flows r hr w (by
    evt [hw, hz]
    exact (norm_sub_le_of_mem_segment hw).trans hz)
  exact cheap hd hv

theorem reach {ε : ℋ ℝ} (hδ : ¬ordinary.Dom δ ε) (hz : ordinary.Dom (z - p s) ε)
    (hp : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      ordinary.Dom (j.field a .interior (r, p r) - deriv p r) (fuel j a r * ε)) :
    Course o a s t z ∧ ordinary.Dom (run j a s t z - p t) ε := by
  have mass := (h.here t (.all right_mem_uIcc)).1.mass h.le
  have hdv : Ev (∀ r ∈ uIcc s t, HasDerivWithinAt p (deriv p r) (uIcc s t) r) :=
    h.reg.mono fun e r hr => ((e r hr).diff le_rfl).hasDerivAt.hasDerivWithinAt
  have hgi : Ev (IntervalIntegrable (deriv p) volume s t) := by
    evt [h.reg] with e
    refine ContinuousOn.intervalIntegrable fun r hr => ContinuousAt.continuousWithinAt ?_
    exact ((e r hr).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  obtain ⟨hf, he⟩ := Ode.stable_gronwall (v := Ray.rhs (j.metric a .interior) 0)
    (g := deriv p) hdv hgi mass.1 (mass.gronwall fun _ _ => by dominance only) mass hδ hz hp
    (fun r hr z hz => ⟨(h.flows r hr z hz).1.mono Ray.Good.regular, h.lip r hr z hz⟩)
  have hδ' (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) :
      Ev (‖run j a s r z - p r‖ ≤ |δ|) :=
    (within_radius hδ (he r hr)).mono fun h => h.le
  refine ⟨⟨h.valid, h.le, ?_, fun r hr => (h.flows r hr _ (hδ' r hr)).2⟩,
    he t (.all right_mem_uIcc)⟩
  have hg : Ev (∀ r ∈ uIcc s t, Ray.Good (j.metric a .interior) 0 r (run j a s r z)) :=
    Ev.forall_imp.mpr fun r hr => (h.flows r hr _ (hδ' r hr)).1
  evt [hf, hg]
  exact ⟨_, ⟨hg, fun r hr => (hf.mono hr).hasDerivAt.hasDerivWithinAt⟩,
    by simp [run]⟩

theorem fuel_live (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) :
    ¬K.Negl (fuel j a r) := by
  have hd := (h.here r hr).1
  have hm : K.Modt j.heavy := by
    unfold Task.heavy
    split <;> dominance only
  unfold fuel
  dominance only [hm, hd.depth, weak_range, d_pos j a r]

theorem near {ε : ℋ ℝ} (hδ : ¬ordinary.Dom δ ε) (hz : ordinary.Dom (z - p s) ε)
    (hε : ¬K.Negl ε)
    (hp : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      K.Negl (deriv p r - j.field a .interior (r, p r))) :
    Course o a s t z ∧ ordinary.Dom (run j a s t z - p t) ε := by
  refine h.reach hδ hz fun r hr => ?_
  vdom [hp r hr, hε, h.fuel_live r hr]

theorem tracks (hδ : K.Lo 0 δ) (hz : K.Negl (z - p s))
    (hp : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      K.Negl (deriv p r - j.field a .interior (r, p r))) :
    K.Negl (run j a s t z - p t) := by
  intro b
  have hb : min b (-1) < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have he := (h.near (z := z) (ε := K.val ^ min b (-1))
    (by dominance only [hb, hδ]) (by dominance only [hz]) (by dominance only) hp).2
  dominance only [he]

end Room

/-! ## The tail sections -/

open Clamp

section
variable [Cur] (j : Task) (v : Site) (S : Shape) (m : ℝ)

/-- Axis data with cutoff in u. -/
def root (u : ℝ) : State := v.ray (clamp u) m

def slope (u : ℝ) : X 2 :=
  ((root v m u).2 0)⁻¹ • X.tail (root v m u).2

/-- Deviations of longitudinal and angular axis positions at seed time,
with smooth label cutoff. -/
def intercept (u : ℝ) := (root v m u).1 0 - j.N / v.ν * clamp u
def driftY (u : ℝ) := X.tail (root v m u).1 - v.y

def offset (x : X 4) :=
  intercept j v m (v.ν * x 0) - (slope v m (v.ν * x 0) ⬝ᵥ side j v S x)

/-- Seed in optical coordinates (time coordinate ignored). Initial
section tilts as prescribed by the root conormal. Linear longitudinal
part preserved through the cutoff extension. -/
def seed (x : X 4) : State :=
  (X.cons (j.N * x 0 + offset j v S m x)
    (v.y + side j v S x + driftY v m (v.ν * x 0)),
  (root v m (v.ν * x 0)).2)

/-- Input to the flow: seed and final time. -/
def initial (x : X 4) := (seed j v S m x, S.lag + x 1)

/-- Rays through this section. -/
def line (x : X 4) : State :=
  run j v.a m (S.lag + x 1) (seed j v S m x)

/-- Optical front. -/
def q (x : X 4) : X 4 :=
  Ray.event (S.lag + x 1) (line j v S m x)

/-- Longitudinal and angular positions relative to nominal. -/
def errZ (x : X 4) := q j v S m x 1 - j.N * x 0
def errY (x : X 4) := X.tail (X.tail (q j v S m x)) - (v.y + side j v S x)

end

def writer : Writer where
  formula := q

/-- The rectangle we will cover.
For wider sectors it is larger than what we ask to use,
going across to the through-ribbon axis. -/
def patch [Cur] (j : Task) (v : Site) (S : Shape) (m e w : ℝ) : Set (X 4) :=
  {x | S.lag + x 1 ∈ Icc m e ∧
    |x 0| ≤ (if j.mild then 0.54 else w^2) ∧
    ‖side j v S x‖ ≤ (if j.mild then 5*w else w^2)}

variable {v : ℋ Site} {V : ℋ (Set (X 4))}
  {S : ℋ Shape} {I : ℋ (Set ℝ)} {m e w : ℋ ℝ}
  {x : ℋ (X 4)} {u : ℋ ℝ} {c : ℋ (X 2)}

/-! ### Working in a lane -/

namespace Lane
open scoped VPrice
variable (h : Lane o v V S I m e w)
include h
section
omit [Climate]

theorem tail : j.tail := by
  rcases h.route with h|⟨_, h⟩
  · simp [h.kind, Task.tail]
  · have hm := h.kind
    cases j <;> first | rfl | contradiction

theorem wmag : K.Mag 0 w := h.margin.1
theorem wpos : Ev (0 < w) := h.margin.2

theorem launch : Ev (m ∈ Icc m e) := h.span.mono fun hs => ⟨le_rfl, hs.1⟩
theorem toI (ht : Ev (t ∈ Icc m e)) : Ev (t ∈ I) := by
  evt [h.span, ht] with hs ht
  exact hs.2 ht

theorem dives (hu : Ev (range u)) (ht : Ev (t ∈ Icc m e)) : Diving (v.ray u t).2 := by
  obtain ⟨ha, hn, hl⟩ := h.dive u t hu (h.toI ht)
  exact ⟨ha.snd.val, hn, hl⟩

theorem axis_low (hu : Ev (range u)) (ht : Ev (t ∈ Icc m e)) :
    ordinary.Sym 1 (fun r => v.ray r t) u 1 1 :=
  (h.dive u t hu (h.toI ht)).1

theorem range_small (hu : Ev (range u)) :
    ordinary.Dom u (w^2) := by
  unfold range at hu
  have hd : 0 < Ep.dr := Epoch.tiny_pos _
  dominance only [hu, h.wmag, hd]

theorem axis_diff (hu : Ev (range u)) (ht : Ev (t ∈ Icc m e)) :
    ordinary.Dom (v.ray u t - v.ray 0 t) (w^2) := by
  refine (secant_cost (f := fun r => v.ray r t) (c := 1) ?_).trans ?_
  · intro r hr
    refine (h.axis_low ?_ ht).drift
    evt [hr, hu]
    exact le_trans (show |r| ≤ |u| from
      by simpa using norm_sub_le_of_mem_segment hr) hu
  · simpa using (h.range_small hu).norm

/-- All uses sit inside the patch. -/
theorem enter (hx : Ev (x ∈ hem .interior j v S)) :
    Ev (x ∈ patch j v S m e w) := by
  rcases h.route with ht|⟨c, hw⟩
  · evt [h.times, ht.reach, hx] with ht' hr hx
    have hj : ¬j.mild := by rw [ht.kind]; decide
    simpa only [patch, mem_ofPred, ite_eq_right hj] using And.intro (ht' x hx) (hr x hx)
  · evt [h.times, hw.reach, hw.center, hx] with ht hr hc hx
    obtain ⟨h0, hy⟩ := hr x hx
    simp only [patch, mem_ofPred, ite_eq_left hw.kind]
    exact ⟨ht x hx, h0, by vprice only [hy, hc]⟩

theorem axis_mem (hu : Ev (range u)) (ht : Ev (S.lag + t ∈ Icc m e)) :
    Ev (X.cons (u / v.ν) (X.cons t S.mid) ∈ patch j v S m e w) := by
  have hd : 0 < Ep.dr := Epoch.tiny_pos _
  unfold range at hu
  have h1 : Ev (|u / v.ν| ≤ w^2) := by dominance only [hu, hd, h.wmag, h.label.1]
  have h2 : Ev (w^2 ≤ 0.54) := by dominance only [h.small, show (0:ℝ) < 0.54 by norm_num]
  evt [ht, h1, h2, h.wpos] with ht h1 h2 hp
  refine ⟨ht, ?_, ?_⟩
  · split
    · exact h1.trans h2
    · exact h1
  · simp only [side, X.tail_cons, sub_self, mul_zero, norm_zero]
    split <;> positivity

theorem small_side (hx : Ev (x ∈ patch j v S m e w)) : Tiny (side j v S x) := by
  have hy := hx.mono fun hx => hx.2.2
  split at hy <;> dominance only [hy, h.small]

/-! ### Matching the axis

Even in the wide lane, the axis is well inside the permitted region
(let the sector extend beyond the venue). `axis_room` will thus give
us matching. `thin_ball` and `ball` will also serve in proving existence
throughout the patch.
-/

private theorem thin_ball (hn : Thin j v V S m e w) (hu : Ev (range u))
    (ht : Ev (t ∈ Icc m e)) {y : ℋ (X 3)} (hy : Ev (dist y (v.ray u t).1 ≤ |w/10|)) :
    Ev (X.cons t y ∈ V) := by
  have he : ¬ordinary.Dom w ‖v.ray u t - v.ray 0 t‖ := by
    dominance only [h.small, h.wpos, h.axis_diff hu ht]
  have hy' : Ev (dist y (v.ray 0 t).1 ≤ w) := by vdom [he, hy, h.wpos]
  evt [hn.room, ht, hy'] with hroom ht hy'
  apply hroom _ ht
  rwa [X.tail_cons, X.cons_zero]

end

omit h in
theorem large (hw : Wide j v V S m e w c) :
    ¬ordinary.Dom j.N 1 := by
  unfold Task.N
  simp only [ite_eq_left hw.kind]
  rintro ⟨C, hc⟩
  have he : Ev False := by
    evt [hc, Climate.rim_large (C+1)] with hx hl
    vprice only [hx, hl]
  exact Ev.const_iff.mp he

omit [Climate] in
/-- Depth gain more than pays for the angular width on a wide lane. -/
theorem small_y (hw : Wide j v V S m e w c)
    (ht : Ev (t ∈ Icc m e)) {y : ℋ (X 2)}
    (hy : ordinary.Dom y (j.d v.a t ^ (0.67 : ℝ))) : ¬ordinary.Dom w ‖y‖ := by
  have hd := deep_pow (hw.deep t ht) (d_pos j v.a t) (u := 0.67) (by norm_num)
  dominance only [hd, h.wpos, hy]

omit h in
/-- Margin for the longitudinal coordinate at a wide site:
a bounded offset is harmless. -/
theorem slab (hw : Wide j v V S m e w c) (z₀ z : ℋ ℝ)
    (hz₀ : Ev (|z₀| ≤ 0.54 * j.N)) (hz : ordinary.Dom (z-z₀) 1) :
    Ev (|z| ≤ 0.55 * j.N) := by
  vdom [hz₀, hz, width_ge j, large hw]

private theorem ball (hw : Wide j v V S m e w c) (ht : Ev (t ∈ Icc m e))
    (z₀ : ℋ ℝ) (hz₀ : Ev (|z₀| ≤ 0.54 * j.N))
    (x : ℋ (X 3)) (hz : ordinary.Dom (x 0 - z₀) 1) (hy : Ev (dist (X.tail x) c ≤ 9*w))
    (y : ℋ (X 3)) (he : Ev (dist y x ≤ |w/10|)) :
    Permit .interior j v.a (X.cons t y) := by
  have hy0 := slab hw z₀ (y 0) hz₀ (by vdom [hz, he, h.small])
  apply hw.extra
  evt [ht, hy0, he, hy]
  rw [X.tail_cons]
  refine ⟨ht, hy0, ?_⟩
  vprice only [he, hy, show ‖X.tail y - X.tail x‖ ≤ ‖y - x‖ by
    rw [← X.tail_sub]; exact X.norm_tail_le _]

omit [Epoch] [Climate] h in
private theorem during (ht : Ev (t ∈ Icc m e)) (r : ℋ ℝ) (hr : Ev (r ∈ uIcc m t)) :
    Ev (r ∈ Icc m e) := by
  evt [hr, ht]; rw [uIcc_of_le ht.1] at hr; exact ⟨hr.1, hr.2.trans ht.2⟩

private theorem axis_room (hu : Ev (range u)) (ht : Ev (t ∈ Icc m e)) :
    Room o v.a m t (w/10) (v.ray u) where
  valid := h.valid
  tail := h.tail
  le := ht.mono fun ht => ht.1
  tiny := by dominance only [h.small]
  reg := Ev.forall_imp.mpr fun r hr => by
    evt [h.smooth, hu, h.toI (during ht r hr)] with hs hu hr
    exact ((hs _ _ hu hr).lower le_top).comp (f := fun t => (u, t)) r (by fun_prop)
  dives r hr := h.dives hu (during ht r hr)
  room r hr := by
    have hd := during ht r hr
    rcases h.route with hn|⟨c, hw⟩
    · exact fun _ hy => h.permit _ (h.thin_ball hn hu hd hy)
    · refine h.ball hw hd 0 ?_ _ ?_ ?_
      · vdom [width_ge j]
      · simpa using ((h.axis_low hu hd).fst.coord (0 : Fin 3)).val
      · vdom [h.small_y hw hd (h.angular u r hu (h.toI hd)).1.val, hw.center]

theorem dusk (ht : Ev (t ∈ Icc m e)) : Dusk j v.a t :=
  ((h.axis_room zero_range ht).here t (.all right_mem_uIcc)).1

omit h [Climate] in
private theorem seed_diff [Cur] (x : X 4) :
    seed j v S m x - root v m (v.ν * x 0) =
      (X.cons (j.N * x 0 - j.N / v.ν * clamp (v.ν * x 0)
        - (slope v m (v.ν * x 0) ⬝ᵥ side j v S x)) (side j v S x), 0) := by
  apply Prod.ext
  · simp only [seed, offset, intercept, driftY, Prod.fst_sub]
    apply X.ext_tail <;>
      simp only [Pi.sub_apply, X.cons_zero, X.tail_sub, X.tail_cons] <;> abel
  · simp [seed]

/-- On the axis we initialized with its exact data. -/
theorem match_axis (ha : Ev (v.active = true)) (ht : Ev (S.lag + x 1 ∈ Icc m e))
    (hu : Ev (innerRange u))
    (hx : Ev (v.ν * x 0 = u ∧ side j v S x = 0)) :
    K.Negl (line j v S m x - v.ray u (S.lag + x 1)) := by
  have hu' : Ev (range u) := hu.mono fun hu => Clamp.outer hu
  refine (h.axis_room hu' ht).tracks (by dominance only [h.wmag]) ?_
    (fun r hr => h.flow _ r ha hu' (h.toI (during ht r hr)))
  have he : Ev (seed j v S m x - v.ray u m = 0) := by
    evt [hx, hu, h.label.2] with hx hu hp
    have eq := seed_diff (j := j) (v := v) (S := S) (m := m) x
    rw [← hx.1] at hu ⊢
    simpa [root, clamp_id hu, hx.2, ← mul_assoc, hp.ne'] using! eq
  dominance only [he]

/-! ### Seed positions -/

section
omit [Climate]

theorem root_dive (u : ℋ ℝ) : Diving (root v m u).2 :=
  h.dives (.all (clamp_range u)) h.launch

theorem root_bound (u : ℋ ℝ) : ordinary.Dom (root v m u) 1 :=
  (h.axis_low (.all (clamp_range u)) h.launch).val

theorem slope_bound (u : ℋ ℝ) : ordinary.Dom (slope v m u) 1 := by
  unfold slope
  dominance +defeq only [(h.root_dive u).bound.tail, (h.root_dive u).lower]

theorem ratio_bd : ordinary.Dom (j.N / v.ν) 1 := by
  dominance only [h.ratio.2]

private theorem dot (x : ℋ (X 4)) :
    ordinary.Dom (slope v m (v.ν * x 0) ⬝ᵥ side j v S x) ‖side j v S x‖ := by
  simpa only [one_mul] using
    (h.slope_bound (v.ν * x 0)).dot (Dom.self_norm (x := side j v S x))

private theorem thin_small (hn : Thin j v V S m e w) (hx : Ev (x ∈ patch j v S m e w)) :
    ordinary.Dom (seed j v S m x - root v m (v.ν * x 0)) (w^2) := by
  have hN : Ev (j.N = 1) := by rw [hn.kind]; exact .all rfl
  have hm : ¬j.mild := by rw [hn.kind]; decide
  have hu := hx.mono fun h => h.2.1
  have hy := hx.mono fun h => h.2.2
  simp only [ite_eq_right hm] at hu hy
  have hp := h.range_small (.all (clamp_range (v.ν * x 0)))
  simp only [seed_diff]
  refine .prodMk (.cons ?_ ?_) .zero
  · dominance +defeq only [hN, hu, hp, h.dot x, hy, h.ratio_bd]
  · dominance only [hy]

omit h in
theorem nominal_bound (hw : Wide j v V S m e w c) (hx : Ev (x ∈ patch j v S m e w))
    (hp : Ev (1 ≤ j.N)) :
    Ev (|j.N * x 0| ≤ 0.54 * j.N) := by
  have hu := hx.mono fun h => h.2.1
  simp only [ite_eq_left hw.kind] at hu
  evt [hp, hu]
  rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hp), mul_comm (0.54 : ℝ)]
  exact mul_le_mul_of_nonneg_left hu (zero_le_one.trans hp)

theorem offset_val (hx : Ev (x ∈ patch j v S m e w)) :
    ordinary.Dom (offset j v S m x) 1 := by
  have hu := (h.root_bound (v.ν * x 0)).clm (Axes.coord (Sum.inl 0))
  change ordinary.Dom ((root v m (v.ν * x 0)).1 0) 1 at hu
  unfold offset intercept
  dominance +defeq only [hu, h.range_small (.all (clamp_range (v.ν * x 0))), h.small,
    h.small_side hx, h.dot x, h.ratio_bd]

theorem driftY_val (u : ℋ ℝ) :
    ordinary.Dom (driftY v m u) (j.d v.a m ^ (0.67 : ℝ)) :=
  (h.angular _ _ (.all (clamp_range _)) (h.toI h.launch)).1.val

end

/-! ### Coverage by the seeds

* Thin: use `axis_room` at the clamped label. Small perturbation in
  initial conditions. We track the axis; still inside the venue.
* Wide: take the seed as constant reference path. It is inside the
  extended sector with room; enough accuracy since depth decays
  faster than all powers of the sector half-width.

This gives `course`, existence with estimates everywhere on the patch.
-/

theorem thin (hn : Thin j v V S m e w) (hx : Ev (x ∈ patch j v S m e w)) :
    Course o v.a m (S.lag + x 1) (seed j v S m x) ∧ Ev (q j v S m x ∈ V) := by
  have hu := Ev.all (clamp_range (v.ν * x 0))
  have ht := hx.mono fun hx => hx.1
  have hδ : ¬ordinary.Dom (w/10) (w^2) := by dominance only [h.small, h.wpos]
  have hnear := (h.axis_room hu ht).near hδ (h.thin_small hn hx)
    (by dominance only [h.wmag])
    (fun r hr => h.flow _ r hn.active hu (h.toI (during ht r hr)))
  refine ⟨hnear.1, h.thin_ball hn hu ht ?_⟩
  refine (within_radius hδ hnear.2).mono fun h => ?_
  rw [dist_eq_norm]
  exact le_trans (le_max_left ..) h.le

private theorem wide_room (hw : Wide j v V S m e w c) (hx : Ev (x ∈ patch j v S m e w)) :
    Room o v.a m (S.lag + x 1) (w/10) (fun _ => seed j v S m x) where
  valid := h.valid
  tail := h.tail
  le := hx.mono fun hx => hx.1.1
  tiny := by dominance only [h.small]
  reg := .all (fun _ _ => contDiffAt_const)
  dives _ _ := h.root_dive _
  room r hr := by
    refine h.ball hw (during (hx.mono fun hx => hx.1) r hr)
      _ (nominal_bound hw hx (width_ge j)) _ ?_ ?_
    · simp only [seed, X.cons_zero, add_sub_cancel_left]
      exact h.offset_val hx
    have hy : ¬ordinary.Dom w ‖X.tail (seed j v S m x).1 - (v.y + side j v S x)‖ := by
      simp only [seed, X.tail_cons, add_sub_cancel_left]
      exact h.small_y hw h.launch (h.driftY_val _)
    have ha := hx.mono fun hx => hx.2.2
    simp only [ite_eq_left hw.kind] at ha
    vdom [hy, ha, hw.center]

/-- All sections through the patch launch successfully. -/
theorem course (hx : Ev (x ∈ patch j v S m e w)) :
    Course o v.a m (S.lag + x 1) (seed j v S m x) := by
  rcases h.route with hn|⟨c, hw⟩
  · exact (h.thin hn hx).1
  have hr := h.wide_room hw hx
  refine (hr.reach (ε := w^2) (by dominance only [h.small, h.wpos]) ?_ ?_).1
  · simp only [sub_self]; exact .zero
  · intro r hu
    simp only [deriv_const, sub_zero]
    obtain ⟨hd, -, hf⟩ := hr.here r hu
    refine hf.low.val.trans ?_
    have he := deep_pow (hw.deep r (during (hx.mono fun hx => hx.1) r hu))
      (d_pos j v.a r) (u := weak/4) (by price only [weak_range])
    unfold fuel
    dominance +defeq only [hd.small, he, weak_range, h.wpos]

end Lane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu
