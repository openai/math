module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep.Current
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Coeff
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Sign and dissipation

The sign checks for the multiplier current, and the promised Lyapunov form.
The box argument in `Energy` will use:

* `divergence_le` — dissipation beats all bulk errors, except what's absorbed by the sink;
* `current_time` — time component controls mass;
* `current_nonneg` and `good_of_small` — nonnegative flux across a suitably
  adapted surface;
* `Lyapunov.form`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep

set_option autoImplicit false

open scoped Dominance Est TensRing

open Gauge
open scoped Accelerate EstAuto

variable {ι : Type} {D : Deep ι}

variable [Fintype ι]

/-! ## Two-dimensional square completion -/

theorem diag_pos {A : Mat 2} (h : A.PosDef) (i : Fin 2) : 0 < A i i :=
  h.toMatrix.diag_pos (i := i)

theorem tensor_test {A : Mat 2} {P : Sq ι}
    (ha : A.PosDef) (hp : ∀ u, 0 ≤ pair P u u)
    (v : Fin 2 → ι → ℝ) (i : Fin 2) :
    pair P (v i) (v i) ≤ A.inv i i * tensor A P v := by
  obtain ⟨j, hij⟩ := exists_ne i
  have s (f : Fin 2 → ℝ) : (∑ k, f k) = f i + f j := by
    rw [show Finset.univ = {i, j} by
      fin_cases i <;> fin_cases j <;> first | contradiction | decide]
    simp [Ne.symm hij]
  have hdet : A.inv i i * (A i i * A j j - A i j * A i j) = A j j := by
    have e := Mat.mm_inv_sum ha.det i i
    have e' := Mat.mm_inv_sum ha.det j i
    simp only [s, ↓reduceIte, ha.symm j i, hij] at e e'
    linear_combination A j j * e - A i j * e'
  let u := A i j • v i + A j j • v j
  have e : A j j * tensor A P v =
      (A i i * A j j - A i j * A i j) * pair P (v i) (v i) + pair P u u := by
    simp only [tensor, s, ha.symm j i]
    simp only [pair, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    tens_ring
  apply le_of_mul_le_mul_left _ (diag_pos ha j)
  rw [mul_left_comm, e, mul_add, ← mul_assoc, hdet]
  exact le_add_of_nonneg_right (mul_nonneg (diag_pos ha.inv i).le (hp u))

namespace Scene
open scoped EvRW

variable (S : Scene D) (L : S.Form)
variable {t : ℋ ℝ} {x : ℋ (X 4)}

theorem tensor_low (ht : D.Time t) :
    Ev (∀ v, S.ε^4 * ‖v‖^2 ≤ tensor (D.A t) (L.P t) v) := by
  obtain ⟨ha, hb⟩ := S.wave.positive ht
  have h : Ev (∀ i, S.ε^2 * (D.A t).inv i i ≤ 1) :=
    Ev.forall_finite.mpr fun i => by dominance! only [S.gap, (hb.coord i).coord i]
  evt [ha, L.low ht, h] with ha hp h
  intro v
  obtain ⟨i, hi⟩ := (IsGreatest.pi_norm v).1
  rw [← hi]
  have at_i := (hp (v i)).trans (tensor_test ha
    (fun u => (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hp u)) v i)
  apply le_of_mul_le_mul_left _ (diag_pos ha.inv i)
  linear_combination at_i + S.ε^2 * ‖v i‖^2 * h i

/-! ## Bulk -/

/-- Main pieces of production (signed as dissipation). -/
def damp [Cur] (x : X 4) (u : ι → ℝ) (v : Fin 4 → ι → ℝ) : ℝ :=
  S.ε^2 * (stress S.mult (flat (D.A (x 0))) (L.P (x 0)) v 1 +
      S.ε^30 * dotProduct u u)
  + 2 * D.N * D.b.κ * pair (L.P (x 0)) (v 1) (v 1)
  - pair (L.P' (x 0)) (v 1) (v 1)
  - 2 * pair (L.P (x 0)) (v 1) (matOp (D.M (x 0)) (v 1))

variable (hx : D.Region x)
include hx

theorem damp_good (I : Word) :
    Ev (S.charge I x ≤ S.damp L x (S.U I x) (S.V I x)) := by
  evt [L.sym hx.time, L.low hx.time, S.tensor_low L hx.time, L.lyapunov hx.time]
    with sym low lowY ly
  unfold charge damp
  generalize S.U I x = u
  generalize S.V I x = v
  rw [stress_z _ _ _ sym]
  linear_combination
    S.ε^12 * low (v 0) + S.ε^2 * lowY (across v) +
    S.ε^32 * sq_norm_le_dot u + ly (v 1)

/-- The errors we need to estimate. Groupings: equation (after removing indicial
main term); derivatives of weights (after removing Nκ main term and model z-damping);
derivatives of P and principal coefficients (after removing P' main term);
mass correction. -/
theorem bulk_identity (I : Word) :
    Ev (
      let +zeta p := L.P (x 0)
      let +zeta p' := L.P' (x 0)
      let +zeta a := D.A (x 0)
      let +zeta m := D.M (x 0)
      let +zeta u := S.U I x
      let +zeta v := S.V I x
      S.production p p' I x + S.damp L x u v =
        -- Against the equation
        2 * pair p (along S.mult v) (S.traceH I x - matOp m (v 1))
        + 2 * S.ε^10 * pair p (v 0) (matOp m (v 1))
        -- Weight changes
        + 2 * pair p (D.τ I (x 0) • v 1) (v 1)
        + (2 * D.τ I (x 0) - 2 * D.N * D.b.κ) *
            (stress S.mult (D.h x - flat a) p v 0 + S.ε^10 * tensor a p (across v)
             + S.ε^40 * dotProduct u u)
        - S.ε^2 * stress S.mult (D.h x - flat a) p v 1
        -- Coefficient derivatives
        + (stress S.mult (D.h x - flat a) p' v 0 + S.ε^10 * tensor a p' (across v))
        + (∑ k, stress S.mult (D.conn x k) p v k)
        -- Transport of mass
        + 2 * S.ε^30 * dotProduct u (along S.mult v)) := by
  evt [L.sym hx.time, L.sym' hx.time] with hs hs'
  simp only [production, damp, flux, mult_t, mult_z, ← stress_diff, Pi.sub_apply]
  rw [stress_t _ _ _ hs, stress_t _ _ _ hs', along_eq]
  simp only [pair, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring

variable {I : Word} (hi : I.length ≤ S.J)
include hi

/-- Only significant derivative of principal coefficients comes with ε^10
and costs transverse jets. -/
theorem bulk_conn :
    D.G.Dom (∑ k, stress S.mult (D.conn x k) (L.P (x 0)) (S.V I x) k) (S.ε^2 * S.bulk x ^ 2) := by
  refine Dom.sum _ fun k _ => ?_
  have hp := L.bd hx.time
  have hv := Dom.pi (S.bulk_V x hi)
  have hm := S.mult_dom
  simp only [stress]
  apply Dom.sub
  · simp only [Finset.mul_sum]
    refine Dom.sum _ fun j _ => ?_
    have hn : ¬ Active k j k := by
      rintro ⟨⟨i, rfl⟩, _, h⟩; exact tr_ne_t i h
    est_core [S.wave.conn_small hx S.ok hn]
    all_goals dominance only [S.rise hx.time, S.gap, S.ep]
  · simp only [tensor, Finset.mul_sum]
    refine Dom.sum _ fun i _ => Dom.sum _ fun j _ => ?_
    by_cases h : Active i j k
    · obtain ⟨⟨ii, rfl⟩, ⟨jj, rfl⟩, rfl⟩ := h
      simp only [mult_t]
      have hy (i) : D.G.Dom (S.V I x (tr i)) (S.bulk x / S.ε^3) :=
        (S.bulk_jets x hi).2.2.1.coord i
      est_core [S.wave.conn_dom hx S.ok]
      all_goals dominance only [S.gap, S.ep]
    · est_core [S.wave.conn_small hx S.ok h]
      all_goals dominance only [S.rise hx.time, S.gap, S.ep]

theorem bulk_errors :
    D.G.Dom (S.production (L.P (x 0)) (L.P' (x 0)) I x +
      S.damp L x (S.U I x) (S.V I x)) (S.ε^2 * S.bulk x ^ 2) := by
  evrw [S.bulk_identity L hx I]
  obtain ⟨hu, hz, hy, ht⟩ := S.bulk_jets x hi
  have hr := S.residual hx hi
  est_core [L.bd hx.time, L.bd' hx.time, S.mult_dom, (S.wave.A hx.time).val,
    (S.wave.M hx.time).val.bilinear hz matOp, (S.wave.h_diff hx).val, Dom.pi (S.bulk_V x hi),
    S.τ_exchange hx hi, D.τ_dom (x 0) I, S.bulk_conn L hx hi]
  all_goals dominance only [S.rise hx.time, S.gap, S.ep]

theorem production_le :
    Ev (S.production (L.P (x 0)) (L.P' (x 0)) I x ≤ S.ε * S.bulk x ^ 2 - S.charge I x) := by
  have h : Ev (S.production (L.P (x 0)) (L.P' (x 0)) I x +
      S.damp L x (S.U I x) (S.V I x) ≤ S.ε * S.bulk x ^ 2) := by
    dominance only [S.bulk_errors L hx hi, S.gap, S.ep]
  evt [h, S.damp_good L hx I] with h good
  exact le_sub_iff_add_le.mpr ((add_le_add_right good _).trans h)

omit hi in
public theorem divergence_le {t₀ : ℋ ℝ} (ht : D.Time t₀) (le : Ev (x 0 ≤ t₀)) :
    Ev (diverge (S.current L.P) x ≤ D.b.κ * S.sink t₀ (x 0)) :=
  S.sum_prod L ht hx le (fun _ h => S.production_le L hx h)

end Scene

/-! ## Flux -/

/-- Orthogonal covector used for square completion. -/
def project (m ν : X 4) (v : Fin 4 → ι → ℝ) (a : Fin 4) : ι → ℝ :=
  dotProduct ν m • v a - ν a • along m v

omit [Fintype ι] in
theorem project_ann (m ν : X 4) (v : Fin 4 → ι → ℝ) :
    along m (project m ν v) = 0 := by
  funext i
  simp only [along, project, dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  tens_ring

/-- Square completion expressing causal flux as sum of good terms. -/
theorem stress_square {P : Sq ι} {h : Mat 4} (hp : Symmetric P) (hh : Symmetric h)
    (m ν : X 4) (v : Fin 4 → ι → ℝ) :
    dotProduct ν m * dotProduct ν (stress m h P v) =
      pair h ν ν * pair P (along m v) (along m v) - tensor h P (project m ν v) := by
  simp only [dotProduct, stress, tensor, pair, project, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring [hp, hh]

namespace Scene

variable (S : Scene D) (L : S.Form)
variable {x : ℋ (X 4)} (hx : D.Region x)
include hx

/-- Nonpositive on annihilator of multiplier. -/
theorem tensor_ann {v : ℋ (Fin 4 → ι → ℝ)} (hann : Ev (along S.mult v = 0)) :
    Ev (tensor (D.h x) (L.P (x 0)) v ≤ 0) := by
  simp only [along_eq, add_eq_zero_iff_eq_neg] at hann
  have hv : D.G.Dom v (‖v 0‖ + ‖across v‖) := by
    refine Dom.pi ?_
    intro i
    cases i using slots with
    | t => dominance only
    | z => dominance only [hann, S.gap]
    | y i =>
      exact (show D.G.Dom (across v) (‖v 0‖ + ‖across v‖) from by dominance only).coord i
  have diff : Ev (tensor (D.h x) (L.P (x 0)) v -
      tensor (flat (D.A (x 0))) (L.P (x 0)) v ≤
      S.ε^12 * ‖v 0‖^2 + S.ε^4 * ‖across v‖^2) := by
    simp only [tensor_diff]
    dominance! only [tensor_dom (S.wave.h_diff hx).val (L.bd hx.time) hv, S.rise hx.time, S.gap]
  evt [diff, hann, L.sym hx.time, L.low hx.time, S.tensor_low L hx.time]
    with diff hz hs low lowY
  have e : pair (L.P (x 0)) (v 0) (v 1) =
      - (S.ε^10 * pair (L.P (x 0)) (v 0) (v 0)) := by
    rw [hz]
    simp only [pair, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    tens_ring
  rw [tensor_flat _ _ hs, e] at diff
  linear_combination diff + S.ε^10 * low (v 0) + lowY (across v)

/-- Sufficient orientation and causal condition on a covector in scaled components. -/
@[expose] public def Good (x : ℋ (X 4)) (ν : ℋ (X 4)) : Prop :=
  Ev (0 < dotProduct ν S.mult ∧ 0 ≤ pair (D.h x) ν ν)

theorem stress_good {ν : ℋ (X 4)} (hg : S.Good x ν)
    (v : ℋ (Fin 4 → ι → ℝ)) :
    Ev (0 ≤ dotProduct ν (stress S.mult (D.h x) (L.P (x 0)) v)) := by
  have ha := S.tensor_ann L hx (v := project S.mult ν v) (.all (project_ann ..))
  evt [hg, ha, L.sym hx.time, L.low hx.time, h_symm S.wave hx]
    with hg ha sym low symh
  apply nonneg_of_mul_nonneg_right _ hg.1
  rw [stress_square sym symh]
  exact sub_nonneg.mpr (ha.trans (mul_nonneg hg.2
    ((mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (low _))))

theorem current_good (n : ℋ (X 4)) (hg : S.Good x (D.s (x 0) * n)) :
    Ev (S.density x * S.ε^30 * dotProduct (D.s (x 0) * n) S.mult * S.mass S.J x ≤
      dotProduct n (S.current L.P x)) := by
  have h : Ev (∀ I ∈ words S.J, 0 ≤ dotProduct (D.s (x 0) * n)
      (stress S.mult (D.h x) (L.P (x 0)) (S.V I x))) :=
    ev_finset fun I _ => S.stress_good L hx hg (S.V I x)
  evt [h] with h
  unfold dotProduct current mass
  conv_rhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I hi => ?_
  have hh := mul_nonneg (S.density_pos x).le (h I hi)
  simp only [piece, flux, dotProduct, Pi.mul_apply] at hh ⊢
  exact sub_nonneg.mp (hh.trans (le_of_eq (by tens_ring)))

omit hx [Fintype ι] in
theorem clock_mul [Cur] (t : ℝ) : D.s t * clock = clock := by
  funext i; by_cases h : i = 0 <;> simp [clock, h]

/-- Time is causal in the actual coefficients, so get at least mass flux. -/
public theorem current_time :
    Ev (S.amp (x 0) * S.mass S.J x ≤ S.current L.P x 0) := by
  have cd (y) : dotProduct clock y = y 0 := by simp [dotProduct, clock]
  have hg : S.Good x (D.s (x 0) * clock) := by
    unfold Good
    evt [S.ep, S.wave.principal hx] with ep hh
    rw [clock_mul, cd, mult_t]
    refine ⟨by positivity, ?_⟩
    simpa [pair, clock, h] using hh.2
  evt [S.current_good L hx _ hg, S.amp_le hx] with hc ha
  rw [clock_mul, cd, cd, mult_t] at hc
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (S.mass_nonneg ..)) hc
  linear_combination ha

public theorem current_nonneg (n : ℋ (X 4)) (hg : S.Good x (D.s (x 0) * n)) :
    Ev (0 ≤ dotProduct n (S.current L.P x)) := by
  evt [hg, S.current_good L hx _ hg] with hg hc
  exact le_trans (mul_nonneg (mul_nonneg (mul_nonneg (S.density_pos x).le
    (by positivity)) hg.1.le) (S.mass_nonneg ..)) hc

/-- Sufficient margin in model symbol for a surface conormal. -/
public theorem good_of_small {ν : ℋ (X 4)}
    (pos : Ev (0 < ν 0)) (hz : Ev (ν 1 = 1))
    (bd : D.G.Dom (ν 0) 1) (lo : D.G.Dom (D.rise (x 0)) (ν 0))
    (hy : D.G.Dom (across ν) (S.ε * √(ν 0))) :
    S.Good x ν := by
  have ybd : D.G.Dom (across ν) 1 := by dominance only [hy, bd, S.gap, pos]
  have hν : D.G.Dom ν 1 := by
    refine Dom.pi ?_
    intro i
    cases i using slots with
    | t => exact bd
    | z => dominance only [hz]
    | y i => exact ybd.coord i
  have pay : Ev (pair (D.A (x 0)) (across ν) (across ν) -
      pair (D.h x - flat (D.A (x 0))) ν ν ≤ ν 0) := by
    dominance! only [pair_dom (S.wave.A hx.time).val hy hy,
      pair_dom (S.wave.h_diff hx).val hν hν, lo, S.rise hx.time, S.gap, pos]
  evt [pay, hz, pos] with pay hz pos
  constructor
  · simp only [dotProduct, sum_slots, mult_t, hz, mult_z, mul_one, mult_y, mul_zero,
      Finset.sum_const_zero, add_zero]
    positivity
  · -- Flat part is ν₀ minus the transverse pairing.
    refine (sub_nonneg.mpr pay).trans (le_of_eq ?_)
    simp only [pair, Pi.sub_apply, sum_slots, hz, across, flat_tt, flat_tz, flat_ty,
      flat_zt, flat_zz, flat_zy, flat_yt, flat_yz, flat_yy]
    tens_ring

end Scene

/-! ## Lyapunov

First form Q ending at zero:
Q' = 2 N κ Q − MᵀQ − QM − Id.
Solve as a linear ODE in matrix space. The representation
(`Ready.representation`, weighted mean value test on trajectories)
gives both nonnegativity and an upper bound.

Boost by ε² Id to get the required form; the boost errors are easily
absorbed by the Id source.
-/

namespace Lyapunov
open Set
open scoped Classical

def eye : Sq ι := fun i j => if i = j then 1 else 0

theorem eye_pair (u v : ι → ℝ) : pair eye u v = dotProduct u v := by simp [eye, pair, dotProduct]

omit [Fintype ι] in
theorem eye_sym : Symmetric (eye (ι := ι)) := fun i j => by simp [eye, eq_comm]

/-- Linear part of Lyapunov equation. Written to preserve symmetry. -/
def drift (D : Deep ι) (m P : Sq ι) : Sq ι := fun i j =>
  D.N * D.b.κ * (P i j + P j i) - ((∑ k, P i k * m k j) + ∑ k, P j k * m k i)

open Ode in
theorem flow_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : ℝ → E → E} {s t : ℝ} {x : E} (h : Flows v s t x) :
    CAt 1 (fun r => flow v s r x) t := by
  apply contDiffAt_one_iff.mpr
  refine ⟨fun r => .smulRight (.id ..) (v r (flow v s r x)), {r | Flows v s r x},
    isOpen_flows.mem_nhds h, ?_, fun r (hr : Flows v s r x) => hr.hasDerivAt⟩
  intro r (hr : Flows v s r x)
  apply ContinuousAt.continuousWithinAt
  have hc : ContinuousAt (fun r => v r (flow v s r x)) r :=
    hr.regular.continuousAt.comp (f := fun r => (r, flow v s r x))
      (continuousAt_id.prodMk hr.hasDerivAt.continuousAt)
  exact (ContinuousLinearMap.smulRightL ℝ ℝ E (.id ..)).continuous.continuousAt.comp hc

section
variable [Cur] (D)

def rhs (t : ℝ) (P : Sq ι) : Sq ι := drift D (D.M t) P + -eye

/-- Solve the terminal value problem (zero terminal data). -/
def Q (t : ℝ) : Sq ι := Ode.flow (rhs D) D.e t 0

def Q' (t : ℝ) : Sq ι := rhs D t (Q D t)

theorem Q'_sym (t : ℝ) : Symmetric (Q' D t) := by
  intro i j
  simp only [Q', rhs, drift, Pi.add_apply, Pi.neg_apply]
  rw [eye_sym i j]
  ring

theorem Q_end : Q D D.e = 0 := Ode.flow_self

/-- Trajectory of indicial system starting at t. -/
def traj (t : ℝ) (u : ι → ℝ) (r : ℝ) : ι → ℝ :=
  Ode.prop (fun s => matOp (D.M s)) t r u

/-- Pointwise assumptions needed for the representation. -/
structure Ready : Prop where
  κ : 0 < D.b.κ
  reg : ∀ r ≤ D.e, ContDiffAt ℝ 0 D.M r

variable {D}
namespace Ready
variable (h : Ready D) {t : ℝ}
include h

theorem coeff_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (op : Sq ι → E →L[ℝ] E)
    {s : ℝ} (hs : s ≤ D.e) (ht : t ≤ D.e)
    (ho : ContDiff ℝ 0 op) :
    Ode.Coeff (fun r => op (D.M r)) s t :=
  fun r hr => ho.comp_contDiffAt _
    (h.reg r (hr.2.trans (max_le hs ht)))

theorem flows (ht : t ≤ D.e) : Ode.Flows (rhs D) D.e t 0 := by
  let op (m) : Sq ι →L[ℝ] Sq ι := LinearMap.toContinuousLinearMap {
    toFun := drift D m
    map_add' := by
      intro x y
      funext i j
      simp only [drift, Pi.add_apply]
      tens_ring
    map_smul' := by
      intro r x
      funext i j
      simp only [drift, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      tens_ring
  }
  refine (h.coeff_comp op le_rfl ht ?_).flows_affine
    (g := fun _ => -eye) (fun _ _ => contDiffAt_const) 0
  apply contDiff_clm_apply_iff.mpr
  intro x
  change ContDiff ℝ 0 (fun m => drift D m x)
  unfold drift
  fun_prop

theorem regQ (ht : t ≤ D.e) : CAt 1 (Q D) t :=
  flow_reg (h.flows ht)

theorem deriv_entry (ht : t ≤ D.e) (i j) :
    HasDerivAt (fun s => Q D s i j) (Q' D t i j) t :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp (h.flows ht).hasDerivAt i) j

theorem symm (ht : t ≤ D.e) : Symmetric (Q D t) := by
  intro i j
  apply sub_eq_zero.mp
  obtain ⟨r, _, e⟩ := mvt_Icc_within ht (fun r hr =>
    ((h.deriv_entry hr.2 i j).sub (h.deriv_entry hr.2 j i)).hasDerivWithinAt)
  simpa only [Pi.sub_apply, Q_end, Pi.zero_apply, sub_self, zero_sub, Q'_sym D r i j,
    zero_mul, neg_eq_zero] using e

theorem deriv_traj (ht : t ≤ D.e) {r} (hr : r ≤ D.e) (u) :
    HasDerivAt (traj D t u) (matOp (D.M r) (traj D t u r)) r :=
  (h.coeff_comp matOp ht hr (matOp (ι := ι)).contDiff).hasDerivAt_apply u

theorem transfer (ht : t ≤ D.e) (u v) :
    pair (Q' D t) u v + pair (Q D t) u (matOp (D.M t) v) +
      pair (Q D t) (matOp (D.M t) u) v =
    2 * D.N * D.b.κ * pair (Q D t) u v - dotProduct u v := by
  rw [← eye_pair]
  simp only [pair, Q', rhs, drift, matOp_apply, Pi.add_apply, Pi.neg_apply]
  tens_ring [h.symm ht]

theorem along (ht : t ≤ D.e) (u v) {r} (hr : r ≤ D.e) :
    HasDerivAt (fun s => pair (Q D s) (traj D t u s) (traj D t v s))
      (2 * D.N * D.b.κ * pair (Q D r) (traj D t u r) (traj D t v r) -
        dotProduct (traj D t u r) (traj D t v r)) r := by
  rw [← h.transfer hr]
  have du u i := hasDerivAt_pi.mp (h.deriv_traj ht hr u) i
  apply HasDerivAt.congr_deriv (HasDerivAt.fun_sum (fun i _ =>
    HasDerivAt.fun_sum (fun j _ => ((h.deriv_entry hr i j).mul (du u i)).mul (du v j))))
  simp only [Pi.mul_apply, pair]
  tens_ring

/-- Weighted mean value representation via trajectory test. -/
theorem representation (ht : t ≤ D.e) (u v) :
    ∃ r ∈ Icc t D.e, pair (Q D t) u v * (Real.exp (-2*D.b.κ*(r-t)) * (2*D.b.κ)) =
      (1 - Real.exp (-2*D.b.κ*(D.e-t))) *
      Real.exp (-2*D.N*D.b.κ*(r-t)) * dotProduct (traj D t u r) (traj D t v r) := by
  let f := fun s => Real.exp (-2*D.N*D.b.κ*(s-t)) *
      pair (Q D s) (traj D t u s) (traj D t v s)
  let f' := fun s => -Real.exp (-2*D.N*D.b.κ*(s-t)) *
      dotProduct (traj D t u s) (traj D t v s)
  have df (r) (hr : r ∈ uIcc t D.e) : HasDerivAt f (f' r) r := by
    rw [uIcc_of_le ht] at hr
    apply HasDerivAt.congr_deriv ((exp_line ..).2.mul (h.along ht u v hr.2))
    dsimp only [f']
    ring
  -- Compare against a decaying exponential that pays for trajectory growth.
  obtain ⟨r, hr, e⟩ := cauchy_mvt_uIcc df (fun _ _ => (exp_line (-2*D.b.κ) t _).2)
  rw [uIcc_of_le ht] at hr
  refine ⟨r, hr, ?_⟩
  have ft : f t = pair (Q D t) u v := by simp [f, traj]
  have fe : f D.e = 0 := by simp [f, Q_end, pair]
  simp only [ft, fe, f', sub_self, mul_zero, Real.exp_zero] at e
  linear_combination e

theorem exp_le (ht : t ≤ D.e) : Real.exp (-2*D.b.κ*(D.e-t)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h.κ.le) (sub_nonneg.mpr ht))

theorem psd (ht : t ≤ D.e) (u) : 0 ≤ pair (Q D t) u u := by
  obtain ⟨r, -, e⟩ := h.representation ht u u
  have k := h.κ
  refine nonneg_of_mul_nonneg_left (le_trans ?_ e.ge) (by positivity)
  have := sub_nonneg.mpr (h.exp_le ht)
  exact mul_nonneg (by positivity) (dot_nonneg _)

end Ready
end

variable (S : Scene D)
include S

theorem ready : Ev (Ready D) := by
  have h : Ev (∀ r ≤ D.e, ContDiffAt ℝ 0 D.M r) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ht => (S.wave.M ht).uc 0 le_top
  exact h.mono fun h => ⟨S.ok.κ, h⟩

variable {t : ℋ ℝ}

theorem traj_dom {r : ℋ ℝ} (hr : D.Time r) (le : Ev (t ≤ r)) (u : ι → ℝ) :
    D.G.Dom (traj D t u r) (Real.exp ((D.N - 1) * D.b.κ * (r - t))) :=
  (S.wave.flow hr le).clm (ContinuousLinearMap.apply ℝ _ u)

/-- Representation bounds the pairing on fixed vectors. -/
theorem pair_bd (ht : D.Time t) (u v : ι → ℝ) : D.G.Dom (pair (Q D t) u v) 1 := by
  obtain ⟨r, e⟩ := Ev.exists_iff.mp ((ready S).and ht |>.mono fun h => h.1.representation h.2 u v)
  have le : Ev (t ≤ r) := e.mono (·.1.1)
  have hr : D.Time r := e.mono (·.1.2)
  have b : Ev (Real.exp (-2*D.b.κ*(D.e-t)) ≤ 1) :=
    ((ready S).and ht).mono fun h => h.1.exp_le h.2
  have split : Ev (Real.exp (-2*D.N*D.b.κ*(r-t)) *
      Real.exp ((D.N - 1) * D.b.κ * (r - t)) ^2 = Real.exp (-2*D.b.κ*(r-t))) := by
    evt []
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  dominance! only [(Ev.and_iff.mp e).2, b, split, S.ok.κ,
    Dom.dot (traj_dom S hr le u) (traj_dom S hr le v)]

theorem bd (ht : D.Time t) : D.G.Dom (Q D t) 1 := by
  refine Dom.pi fun i => Dom.pi fun j => ?_
  simpa [eye, pair] using pair_bd S ht (eye i) (eye j)

theorem bd' (ht : D.Time t) : D.G.Dom (Q' D t) 1 := by
  have h := bd S ht
  have hm := (S.wave.M ht).val
  unfold Q'
  refine Dom.pi fun i => Dom.pi fun j => ?_
  simp only [rhs, drift, Pi.add_apply, Pi.neg_apply]
  est

def boosted [Cur] (t : ℝ) : Sq ι := Q D t + S.ε^2 • eye

theorem boosted_pair [Cur] (t : ℝ) (u v) :
    pair (boosted S t) u v = pair (Q D t) u v + S.ε^2 * dotProduct u v := by
  rw [← eye_pair]
  simp only [boosted, pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring

theorem boost_lyap (ht : D.Time t) (u : ℋ (ι → ℝ)) :
    Ev (‖u‖^2/2 ≤ 2*D.N*D.b.κ * pair (boosted S t) u u -
      pair (Q' D t) u u - 2 * pair (boosted S t) u (matOp (D.M t) u)) := by
  have hu : D.G.Dom u ‖u‖ := .self_norm
  have h : Ev (2*S.ε^2 * (dotProduct u (matOp (D.M t) u) - D.N*D.b.κ * dotProduct u u) ≤
      ‖u‖^2/2) := by
    dominance! only [Dom.dot hu ((S.wave.M ht).val.bilinear hu matOp), Dom.dot hu hu, S.gap]
  evt [ht, h, ready S] with ht h hr
  rw [boosted_pair, boosted_pair]
  linear_combination h + sq_norm_le_dot u + hr.transfer ht u u +
    pair_symm (hr.symm ht) u (matOp (D.M t) u)

public theorem form : Nonempty S.Form := ⟨{
  P := boosted S
  P' := Q' D
  deriv := by
    intro t ht
    evt [ht, ready S] with ht h
    intro i j
    exact ⟨(contDiffAt_pi.mp (contDiffAt_pi.mp (h.regQ ht) i) j).add contDiffAt_const,
      (h.deriv_entry ht i j).add_const _⟩
  bd := by intro t ht; unfold boosted; dominance only [bd S ht, S.gap]
  bd' := fun ht => bd' S ht
  sym := by
    intro t ht
    evt [ht, ready S] with ht h
    intro i j
    simp only [boosted, Pi.add_apply, Pi.smul_apply]
    rw [h.symm ht i j, eye_sym i j]
  sym' := fun _ => .all (Q'_sym _ _)
  low := by
    intro t ht
    evt [ht, ready S] with ht h
    intro u
    rw [boosted_pair]
    exact le_add_of_nonneg_of_le (h.psd ht u)
      (mul_le_mul_of_nonneg_left (sq_norm_le_dot _) (sq_nonneg _))
  lyapunov := fun ht => Ev.forall_iff.mpr (boost_lyap S ht)
}⟩

end Lyapunov

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep
