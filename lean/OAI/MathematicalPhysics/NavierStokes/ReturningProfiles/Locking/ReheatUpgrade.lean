module
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.ReheatTheory
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.Analysis.IncompressibleFlow.Vorticity.TransportEstimates
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantNonlinear
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.ThroughSolutionEstimates

/-!
# Heat upgrade for slot secants: proof

Insert the static source estimate into the tame parabolic theory of
`Controlled`. We run an induction on secant grades (base,
first differences, defect). We can discharge the high source
bill charging high jet inputs for strictly lower grades
and a linear fee at the current grade (which the parabolicity
then pays for).
-/

open OAI.Analysis.AsymptoticField
open SeparatedParameters OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Set

/-!
## Triangular product estimates

Use the secant product rule (`Grade.remainder`) with uniform costs.
-/

namespace Grade

variable (g : Grade) (P : Sec)
variable {E F U G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup G] [NormedSpace ℝ G]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] U → G) (x : Fork → E) (y : Fork → F)
  {k : ℕ} {C : ℝ}

theorem remainder_uniform (hc : 0 ≤ C)
    (h : ∀ r, r ≤ g → ∀ s, s < g →
      JetBoundOn k 1 1 (B (r.read P x) (s.read P y)) univ C) :
    JetBoundOn k 1 1 (g.read P (fun b => B (x b) (y b)) - B (x g.anchor) (g.read P y))
      univ (3 * C) := by
  rw [show 3 * C = C + 2 * C by ring]
  apply g.remainder P B x y hc hc
  intro r _ hr s hs
  rw [s.pick_self]
  exact h r hr s hs

theorem product (hs : P.Small 1) (hc : 0 ≤ C)
    (h : ∀ r, r ≤ g → ∀ s, s ≤ g →
      JetBoundOn k 1 1 (B (r.read P x) (s.read P y)) univ C) :
    JetBoundOn k 1 1 (g.read P (fun b => B (x b) (y b))) univ (5 * C) := by
  have tail := g.remainder_uniform P B x y hc (fun r hr s hs => h r hr s hs.le)
  have head : JetBoundOn k 1 1 (B (x g.anchor) (g.read P y)) univ (C + C) := by
    have j := h _ (base_le g) _ le_rfl
    rw [show base.read P x = x .base from rfl] at j
    cases g with
    | diff l =>
      have e : x (.tip l) = x .base + P.cost l • (diff l).read P x :=
        sub_eq_iff_eq_add'.mp (read_diff P l x).symm
      rw [anchor, e, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      refine j.add (((h _ le_rfl _ le_rfl).const_smul _).weaken ?_)
      rw [Real.norm_of_nonneg (P.cost_pos l).le]
      exact mul_le_of_le_one_left hc (hs.cost l)
    | _ => exact j.weaken (le_add_of_nonneg_right hc)
  rw [← sub_add_cancel (g.read P _) (B (x g.anchor) (g.read P y))]
  exact (tail.add head).weaken (le_of_eq (by ring))

end Grade

namespace Reheat

open Filter Analysis.IncompressibleFlow.Vorticity.Chamber StableCascade.CavityDisplay
  Analysis.AsymptoticField.Tropical StableCascade.PhysicalCascade
open scoped Analysis.VectorCalculus.FastVector ContDiff

/-!
## The differentiated nonlinearity (secants)

A static source bound to feed to tame parabolic theory, grade
by grade. The Laplacian spends an extra derivative on lower
grades. The active velocity term is tame: charge the high
jet **linearly**. This also lets us handle the two factors at
a first-difference grade without a separate estimate of absolute
jets at the tips.
-/

structure Costs (L R : ℝ) (j : ℕ) : Prop extends Tame.Large ℝ 3 R3 j R where
  ample : 32 ≤ R
  period : 0 < L
  kernel : chamberBSC * L ≤ R
  lap : lapCost 3 j 1 1 ≤ R
  lie : ‖lieTwoCoeff 3 ℝ‖ ≤ R

/-- Snapshot inputs. `j+1` is the order we want to control
at grade `g`; `j` is then the source order. -/
structure Snapshot (P : Sec) (g : Grade) (L R : ℝ) (j : ℕ)
    (ν σ : Fork → ℝ) (H v w : Fork → VF) : Prop extends Costs L R j where
  small : P.Small 1
  whirls (b) : ContDiff ℝ 2 (w b)
  velocities (b) : ContDiff ℝ 2 (v b)
  wind (b) : v b = H b + σ b • biotSavart L (w b)
  up : ∀ r ≤ g, ∀ x, ‖r.read P w x‖ ≤ R
  visc : ∀ r ≤ g, ‖r.read P ν‖ ≤ R
  speed : ∀ r ≤ g, ‖r.read P σ‖ ≤ R
  ambient : ∀ r ≤ g, JetBoundOn (j+1) 1 1 (r.read P H) univ R

/-! ### Bundling bilinear operations on snapshots -/

-- Explicit noncomputable to avoid a codegen panic in Lean 4.32.0.
noncomputable def regular : Submodule ℝ VF where
  carrier := {f | ContDiff ℝ 2 f}
  zero_mem' := (contDiff_const : ContDiff ℝ 2 (fun _ : R3 => (0 : R3)))
  add_mem' := fun {f g} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) => hf.add hg
  smul_mem' := fun c f (hf : ContDiff ℝ 2 f) => hf.const_smul c

def lift {f : Fork → VF} (h : ∀ b, ContDiff ℝ 2 (f b)) (b : Fork) : regular :=
  ⟨f b, h b⟩

theorem slice_lift (P : Sec) (r : Grade) {f : Fork → VF} (h : ∀ b, ContDiff ℝ 2 (f b)) :
    (r.read P (lift h)).val = r.read P f :=
  (r.read_map P regular.subtype (lift h)).symm

theorem c2 (f : regular) : ContDiff ℝ 2 f.val := f.prop
theorem diff (f : regular) : Differentiable ℝ f.val := (c2 f).differentiable (by decide)

def kernelMap [KernelTheory] {L : ℝ} (h : 0 < L) : regular →ₗ[ℝ] VF where
  toFun f := biotSavart L f
  map_add' f g := biotSavart_add (c2 f).continuous (c2 g).continuous (.inl h)
  map_smul' _ _ := biotSavart_smul ..

def diffusionMap : regular →ₗ[ℝ] VF where
  toFun f := coordLaplacian f
  map_add' f g := funext fun _ => coordLaplacian_add (c2 f).contDiffAt (c2 g).contDiffAt
  map_smul' c f := funext fun x => coordLaplacian_const_smul c f.val x

def transport : regular →ₗ[ℝ] regular →ₗ[ℝ] VF :=
  have J := lieTwo_op (d := 3) (𝕜 := ℝ)
  LinearMap.mk₂ ℝ (fun (f g : regular) => lieTwo f.val g.val)
    (fun f g h => funext fun x => J.add_left_pi (diff f x) (diff g x) h.val)
    (fun c f g => J.const_smul_left_pi c f.val g.val)
    (fun f g h => funext fun x => J.add_right_pi f.val (diff g x) (diff h x))
    (fun c f g => J.const_smul_right_pi c f.val g.val)

/-! ### Feedback estimate -/

namespace Snapshot

variable {P : Sec} {g : Grade} {L R : ℝ} {j : ℕ}
  {ν σ : Fork → ℝ} {H v w : Fork → VF}
  (h : Snapshot P g L R j ν σ H v w)
  {M : ℝ}

include h

theorem up0 (r) (hr : r ≤ g) : JetBoundOn 0 1 1 (r.read P w) univ R := by
  intro x _
  refine ⟨?_, by simpa using h.up _ hr x⟩
  rw [← slice_lift P r h.whirls]
  exact ((c2 _).of_le (by decide)).contDiffAt

theorem viscous (hM : R ≤ M)
    (low : ∀ r < g, JetBoundOn (j+2) 1 1 (r.read P w) univ M) :
    JetBoundOn j 1 1
      (g.read P (fun b => ν b • coordLaplacian (w b)) - ν g.anchor • coordLaplacian (g.read P w))
      univ (3 * (R^2 * M)) := by
  let B := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight diffusionMap
  rw [← slice_lift P g h.whirls]
  change JetBoundOn _ _ _
    (g.read P (fun b => B (ν b) (lift h.whirls b)) -
      B (ν g.anchor) (g.read P (lift h.whirls))) _ _
  have hr := h.ample
  apply Grade.remainder_uniform _ _ _ _ _ (by pay [hr, hM])
  intro r rr s ss
  change JetBoundOn _ _ _ (r.read P ν • coordLaplacian (s.read P (lift h.whirls)).val) _ _
  rw [slice_lift]
  have m := ((low s ss).coordLaplacian one_pos).weaken
    (mul_le_mul_of_nonneg_right h.toCosts.lap (by pay [hr, hM]))
  refine (m.const_smul (r.read P ν)).weaken ?_
  pay [hr, hM, h.visc r rr]

variable [KernelTheory]

/-- Wind `v` from whirl `w`. Use both at the target order and at
order zero (for which the whirl estimate is already given). -/
theorem wind_bill {k : ℕ} (hk : k ≤ j+1) (hM : R ≤ M)
    (hw : ∀ r ≤ g, JetBoundOn k 1 1 (r.read P w) univ M) (r) (rr : r ≤ g) :
    JetBoundOn k 1 1 (r.read P v) univ (R^3 * M) := by
  rw [funext h.wind, Grade.read_add]
  have hr := h.ample
  let B := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (kernelMap h.period)
  have cost :
      JetBoundOn k 1 1 (r.read P (fun b => B (σ b) (lift h.whirls b))) univ (5 * (R^2 * M)) := by
    apply Grade.product _ _ _ _ _ h.small (by pay [hr, hM])
    intro p pp s ss
    change JetBoundOn _ _ _ (p.read P σ • biotSavart L (s.read P (lift h.whirls)).val) _ _
    rw [slice_lift]
    have m := (JetBoundOn.biotSavart (hw s (ss.trans rr)) h.period).weaken
      (mul_le_mul_of_nonneg_right h.kernel (by pay [hr, hM]))
    refine (m.const_smul (p.read P σ)).weaken ?_
    pay [hr, hM, h.speed p (pp.trans rr)]
  refine (((h.ambient r rr).order hk).add cost).weaken ?_
  pay [hr, hM]

/-- Source at the indicated grade, less principal diffusion at that grade. -/
theorem source (hM : R ≤ M)
    (top : JetBoundOn (j+1) 1 1 (g.read P w) univ M)
    (low : ∀ r < g, JetBoundOn (j+2) 1 1 (r.read P w) univ M) :
    JetBoundOn j 1 1
      (g.read P (fun b => ν b • coordLaplacian (w b) - lieTwo (v b) (w b)) -
        ν g.anchor • coordLaplacian (g.read P w))
      univ (R^40 * M) := by
  have hw r (hr : r ≤ g) : JetBoundOn (j+1) 1 1 (r.read P w) univ M := by
    rcases hr.eq_or_lt with rfl|lt
    · exact top
    exact (low r lt).order (Nat.le_succ _)
  have hr := h.ample
  have cost : JetBoundOn j 1 1
      (g.read P (fun b => transport (lift h.velocities b) (lift h.whirls b))) univ
      (5 * (R^10 * (R^3 * M))) := by
    apply Grade.product _ _ _ _ _ h.small (by pay [hr, hM])
    intro r rr s ss
    change JetBoundOn _ _ _
      (lieTwo (r.read P (lift h.velocities)).val (s.read P (lift h.whirls)).val) _ _
    rw [slice_lift, slice_lift]
    apply h.toLarge.nonlinearity lieTwo_op h.lie (by norm_num; linarith only [hr])
      (by pay [hr, hM]) (h.wind_bill le_rfl hM hw r rr)
      ((hw s ss).weaken (by pay [hr, hM]))
    · intro x
      exact (((h.wind_bill (Nat.zero_le _) le_rfl h.up0 r rr).everywhere x).norm_le.trans
        (by rw [pow_succ R 3]))
    · intro x; exact (h.up s ss x).trans (by pay [hr])
  rw [Grade.read_sub, sub_right_comm]
  refine ((h.viscous hM low).sub cost).weaken ?_
  pay [hr, hM]

end Snapshot

/-! ## Grade-by-grade equation

Regularity is inherited across the fork qualitatively; extend
the class of states with this regularity to linear combinations.
Only the estimates need the PDE.
-/

structure State (L : ℝ) (I : Set ℝ) (w d : ℝ → VF) : Prop where
  u : CxPer ∞ L w I
  dot : CxRPer ∞ L d I
  dt : HasDtR w d I

namespace State
variable {L : ℝ} {I : Set ℝ} {w d v e : ℝ → VF}

theorem sub (hL : 0 < L) (h : State L I w d) (k : State L I v e) :
    State L I (w-v) (d-e) :=
  ⟨h.u.sub k.u, h.dot.sub k.dot hL, fun x => (h.dt x).sub (k.dt x)⟩

theorem smul (hL : 0 < L) (h : State L I w d) (r : ℝ) :
    State L I (r • w) (r • d) :=
  ⟨h.u.smul_time (c := fun _ => r) continuousOn_const, h.dot.smul_time (.const r) hL,
    fun x => (h.dt x).map (r • ContinuousLinearMap.id ℝ R3)⟩

theorem slice (hL : 0 < L) (P : Sec) (g : Grade)
    {x y : Fork → ℝ → VF} (h : ∀ c, State L I (x c) (y c)) :
    State L I (g.read P x) (g.read P y) := by
  exact g.read_rel P (State L I) (fun _ _ _ _ i k => i.sub hL k) (fun r _ _ i => i.smul hL r) h

end State

abbrev charge (R : ℝ) (j : ℕ) (D : ℝ) := R^4 * (R^2048)^(j+1) * D

/-- IC bound + sup trajectory bound + instantaneous linear cost of source
in terms of solution imply high bound through, with a Hölder
gain after a short wait. Wrapper about `Tame.Controlled`, taking care
of the classical → Duhamel and BUC transitions. -/
theorem State.gain {j : ℕ} {L R D c b : ℝ} {w d : ℝ → VF} {ν : ℝ → ℝ}
    (h : State L (Icc c b) w d) (costs : Costs L R j) (hD : 1 ≤ D)
    (vis : Visc ν (Icc c b)) (lo : Lower ν (Icc c b) R)
    (ic : JetBoundOn (j+1) 1 1 (w c) univ D)
    (up : ∀ t ∈ Icc c b, ∀ x, ‖w t x‖ ≤ R)
    (fb : ∀ t ∈ Icc c b, ∀ M, D ≤ M → JetBoundOn (j+1) 1 1 (w t) univ M →
      JetBoundOn j 1 1 (d t - ν t • coordLaplacian (w t)) univ (R^40 * M)) :
    ∀ t ∈ Icc c b, JetBoundOn (j+1) 1 1 (w t) univ (charge R j D) ∧
      (2*(R^2048)⁻¹ ≤ t-c → HolderJetOn (j+1) (9/10) 1 (w t) univ (charge R j D)) := by
  have hL := costs.period
  let s t := d t - ν t • coordLaplacian (w t)
  have hs : CxRPer ∞ L s (Icc c b) :=
    h.dot.sub (((h.u.cxRPer hL isCompact_Icc).lin hL (BUCLin.coordLaplacian ℝ) (by decide)).smul_time
      vis.brcOn hL) hL
  have eq : Duhamel ν s w (Icc c b) := by
    apply (vis.classical_iff hL (hs.of_le (by decide)) (h.u.of_le (by decide))).mp
    have e : (fun t x => ν t • coordLaplacian (w t) x + s t x) = d :=
      funext fun _ => funext fun _ => add_sub_cancel ..
    rw [e]
    exact h.dt
  have u := h.u.of_le (show ((j+1:ℕ) : ℕ∞ω) ≤ ∞ by per_order)
  have s₀ := hs.of_le (show (j : ℕ∞ω) ≤ ∞ by per_order)
  have k : Tame.Controlled ν (fun t => toBUC (j+1) (w t))
      (fun t => toBUC j (s t)) c b R D := by
    refine ⟨costs.toLarge, hD, eq.congr (fun _ => s₀.coe_toBUC hL _)
      (fun _ => u.coe_toBUC hL _), vis, lo,
      (s₀.brcOn_toBUC hL).histOn measurableSet_Icc, u.continuousOn_toBUC hL,
      fun t ht => ?_, fun t ht => ?_⟩
    · rw [u.coe_toBUC hL t ht]
      exact fun x => (up t ht x).trans (by pay [costs.ample])
    · apply BUC.norm_le_iff.mpr
      rw [s₀.coe_toBUC hL t ht]
      apply fb t ht _ (le_add_of_nonneg_right (norm_nonneg _))
      have jet := (toBUC (j+1) (w t)).jetOn
      rw [u.coe_toBUC hL t ht] at jet
      exact jet.weaken (le_add_of_nonneg_left (zero_le_one.trans hD))
  intro t ht
  rw [← u.coe_toBUC hL c (left_mem_Icc.mpr (ht.1.trans ht.2))] at ic
  rw [← u.coe_toBUC hL t ht]
  exact ⟨BUC.norm_le_iff.mp (k.bounds.1 _ ht (.inr (BUC.norm_le_iff.mpr ic))), k.bounds.2 _ ht⟩

/-! ## Heat upgrade by induction

### Orders and costs -/

def sourceOrder (g : Grade) := g.pick (m+1) m (m-1)
abbrev order (g : Grade) := sourceOrder g + 1

theorem order_eq (g) : order g = g.pick (m+2) (m+1) m := by cases g <;> rfl

theorem order_height (g) : order g + g.height = m+2 := by cases g <;> rfl

theorem strict : StrictAnti order := by
  intro g r h
  change g.height < r.height at h
  have := order_height g
  have := order_height r
  omega

/-- After n grades along a dependency chain. -/
abbrev tab (R : ℝ) (n : ℕ) := R ^ (1 + n * 10000000000)

theorem charge_le {R : ℝ} (h : 1 ≤ R) {j : ℕ} (hj : j+1 ≤ m+2) (n : ℕ) :
    charge R j (tab R n) ≤ tab R (n+1) := by
  unfold charge tab
  rw [← pow_mul, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ h (by unfold m at hj; omega)

theorem tab_mono {R : ℝ} (h : 1 ≤ R) : Monotone (tab R) :=
  fun _ _ _ => pow_le_pow_right₀ h (by gcongr)

section
variable [Scale] [p : Params] [Separated p]

/-- Sufficient margins for all orders used at one late index. -/
class Ready (i : ℕ) : Prop where
  costs : ∀ g {R}, vpow 5 i ≤ R → Costs (cash 218 i) R (sourceOrder g)

theorem ready : Ev i, Reheat.Ready i := by
  have afford := holds_le_scalePower (mul_pos (p.B_pos 1000) (show 0 < 5 by norm_num))
  have oneOrder j : Ev i, ∀ R, vpow 5 i ≤ R → Costs (cash 218 i) R j := by
    obtain ⟨c, hc⟩ := eventually_atTop.mp (Tame.eventually_large ℝ 3 R3 j)
    filter_upwards [eventually_funded, holds_le_scalePower (p.S_pos 1100) chamberBSC,
      afford c, afford (lapCost 3 j 1 1), afford ‖lieTwoCoeff 3 ℝ‖] with i hi hb hc' hp hl
    intro R hR
    exact ⟨hc R (hc'.trans hR), by bank [hR], scalePower_pos _ _, by bank [hR, hb],
      hp.trans hR, hl.trans hR⟩
  filter_upwards [oneOrder (m-1), oneOrder m, oneOrder (m+1)] with i h k l
  exact ⟨fun g {_} hr => g.pick_cases (l _ hr) (k _ hr) (h _ hr)⟩
end

/-! ### Bootstrapping -/

namespace Offered
variable {P : Sec} {A : ℝ}

theorem norms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fork → E} (h : P.Bill A f) (k : ‖f .base‖ ≤ A) (g : Grade) :
    ‖g.read P f‖ ≤ A := by
  simpa only [Grade.pick_self] using h.read_all k g

theorem jets {f : Fork → VF} (h : P.Jets (m+2) (m+1) m A A f univ) (g : Grade) :
    JetBoundOn (order g) 1 1 (g.read P f) univ A := by
  rw [order_eq]
  simpa only [Grade.pick_self] using h.read g

theorem of_jets {f : Fork → VF} (h : ∀ g : Grade, JetBoundOn (order g) 1 1 (g.read P f) univ A) :
    P.Jets (m+2) (m+1) m A A f univ := by
  refine .of_read fun g => ?_
  rw [Grade.pick_self, ← order_eq]
  exact h g

variable [Scale] [p : Params] [KernelTheory] [Separated p]
  {i : ℕ} [Funded i] [Reheat.Ready i]
  {a b : ℝ} {z : Fork → Span}
  (h : Offered i P A a b z)
include h
local notation "w" t:max => fun l => Span.w (z l) t

theorem snap {t : ℝ} (ht : t ∈ Icc a b) (g : Grade) :
    Snapshot P g (cash 218 i) A (sourceOrder g)
      (fun l => (z l).ν t) (fun l => (z l).σ t)
      (fun l => (z l).H t) (fun l => (z l).v t) (w t) where
  toCosts := Ready.costs g h.room
  small := h.small
  whirls l := ((h.lit l).whirl_smooth ht).of_le (by decide)
  velocities l := ((h.lit l).vR.slice t ht).smooth.of_le (by decide)
  wind l := (h.lit l).wind t ht
  ambient r hr := (jets (h.ambient t ht) r).order (strict.antitone hr)
  up r _ x := by
    rw [Grade.read_apply]
    refine norms (h.up t ht x) ?_ r
    exact ((h.lit _).cheap t ht x).trans (by bank [h.room])
  visc r _ := by
    refine norms (h.visc t ht) ?_ r
    exact ((h.lit _).visc_bound ht).trans (by bank [h.room])
  speed r _ := by
    refine norms (h.speed t ht) ?_ r
    exact ((h.lit _).rate_le t ht).trans (by bank [h.room])

local notation "bill" g:max => tab A (Grade.height g + 1)

/-- Whirl upgrade. Each grade uses the through estimate one order up
from lower grades. -/
theorem heats (g : Grade) :
    ∀ t ∈ Icc a b,
      JetBoundOn (order g) 1 1 (g.read P (w t)) univ (bill g) ∧
      (vpow (-3) i ≤ t-a →
        HolderJetOn (order g) (9/10) 1 (g.read P (w t)) univ (bill g)) := by
  have one : 1 ≤ A := by bank [h.room]
  induction g using (measure Grade.height).wf.induction with
  | h g ih =>
    intro t ht
    -- Tab through lower grades
    let D := tab A g.height
    have hd : A ≤ D := le_self_pow₀ one (by omega)
    have costs := (h.snap ht g).toCosts
    -- Apply the parabolic theory to one slice, using diffusion
    -- at the anchor (so the remainder fits our static bound).
    have states l : State (cash 218 i) (Icc a b) (z l).w (z l).source :=
      ⟨(h.lit l).whirl, (h.lit l).source_per, (h.lit l).dt⟩
    have q := (State.slice costs.period P g states).gain costs (one.trans hd)
      (h.lit g.anchor).diffusion (lower_of_inv one (fun u hu => by
        change _ ≤ (z g.anchor).ν u
        bank [((h.lit g.anchor).visc_mem u hu).1, h.room]))
    rw [funext (g.read_apply P (fun l => (z l).w)),
      funext (g.read_apply P (fun l => (z l).source))] at q
    have ic := (jets h.ic g).weaken hd
    have cost := charge_le one (strict.antitone g.base_le) g.height
    have fast : 2*(A^2048)⁻¹ ≤ vpow (-3) i := by bank [h.room]
    refine (q ic (fun _ hu => (h.snap hu g).up g le_rfl) ?_ t ht).imp
      (·.weaken cost) (fun k ht' => (k (fast.trans ht')).weaken cost)
    -- Feedback estimate: pay the high jet of this slice linearly;
    -- all other jets needed are given by the induction hypothesis.
    intro u hu M hm current
    apply (h.snap hu g).source (hd.trans hm) current
    intro r hr
    exact ((ih r hr u hu).1.order (strict hr)).weaken ((tab_mono one hr).trans hm)

theorem warmed [Display.Ready i] : Warmed i P A a b z := by
  have room := h.room
  have low (g : Grade) : g.height ≤ 2 :=
    g.pick_le (by decide) (by decide) le_rfl
  have cap g : bill g ≤ tab A 3 :=
    tab_mono (by bank [room]) (Nat.succ_le_succ (low g))
  have through {t} (ht : t ∈ Icc a b) :
      P.Jets (m+2) (m+1) m (tab A 3) (tab A 3) (w t) univ :=
    of_jets fun g => (h.heats g t ht).1.weaken (cap g)
  constructor
  · have c : tab A 3 ≤ fee A := by bank [room]
    exact fun _ ht => (through ht).weaken c c
  · intro t ht
    refine of_jets fun g => ?_
    have hw r (hr : r ≤ g) := (jets (through ht) r).order (strict.antitone hr)
    exact ((h.snap ht g).wind_bill le_rfl (by bank [room]) hw g le_rfl).weaken (by bank [room])
  · intro t ht
    have c : vpow 1 i * tab A 3 ≤ fee A := by bank [room]
    exact ((through ht).display i (by decide) (by decide) (by decide)).weaken c c
  · intro t ht after
    have bonus g : HolderJetOn (order g) 0.5 1 (g.read P (w t)) univ (fee A) := by
      have earned := ((h.heats g t ht).2 after).weaken (cap g)
      have half := earned.softer (β := 0.5) (by norm_num) (by norm_num)
      exact half.weaken (by bank [room])
    exact Sec.Holders.display (.of_read (bonus .base) (fun l => bonus (.diff l))) i

end Offered

public theorem upgrade [KernelTheory] : WStep () (: Upgrade) := by
  filter_upwards [eventually_isSeparated] with p hp
  intro _
  constructor
  filter_upwards [eventually_funded, Reheat.ready, Display.ready] with i hi hr hd
  exact fun h => h.warmed

end Reheat
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
