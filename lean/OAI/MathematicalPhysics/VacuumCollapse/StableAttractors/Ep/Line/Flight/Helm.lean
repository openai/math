module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.HelmDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.HelmDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Bridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.LiftNet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.FifthLineSoftProp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Cx -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelAction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

-- internal

/-!
# Positive-branch solver on a flight interval

An internal approximate evolution through all powers, chosen for
rolling profile data; elemental estimates use the central leading ODE.
The full solution does not amplify forward (or backward over a short interval).
If the generator has suppressed off-triangular blocks, exploit the rapid
central damping of constraints and gauge components to forget initial errors.

Main results in `Reach`:

* `propagate`: no growth beyond launch and source sizes. Gives `unique`.
* `damp_c`: C estimate with transient.
* `damp`: full estimate with gauge transient.
* `solution`: internal solution for packed data.
* `solve_plot`: Plot property on arcs.

Key: `haul` bootstraps a value bound on a single block (or whole solution)
on the strength of the central propagator alone and power smallness.
Using this, we can estimate unified costs for propagation (`haul_flat`) and
damping (`haul_decay`). Only the tail *values* on modes are used here.
Existence: Picard iteration; saturation yields an all-powers solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

noncomputable section

open StableAttractors.Extensions
open scoped Dominance Price Sat.Tactic
open Packet Fifth ER PS
open scoped Matrix.Norms.Elementwise
open scoped Matrix
open Ode Scale Gauge Set

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

/-! ## Auxiliary results -/

/-- Projection to selected entries. -/
@[expose] public def pickCLM (a : ι → κ) : (κ → ℂ) →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (a i))

public theorem dom_pick {v : ℋ (κ → ℂ)} {w : ℋ ℝ} (h : K.g.Dom v w) (a : ι → κ) :
    K.g.Dom (v ∘ a) w := /-impl-/
  h.clm ((pickCLM a).restrictScalars ℝ)

/-- Block projection. -/
@[expose] public def cutCLM (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ι → ρ) (d : κ → ρ) :
    Matrix ρ ρ E →L[ℝ] Matrix ι κ E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.submatrix a d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

public theorem decay_le {s v : ℋ ℝ} (hsv : Ev (s ≤ v)) :
    Ev (|Real.exp (-90 * (v-s))| ≤ 1) := /-impl-/ by
  evt [hsv]
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  price only [hsv]

-- begin internal

theorem dom_cx {v : ℋ (Matrix ι κ ℝ)} {w : ℋ ℝ} (h : K.g.Dom v w) :
    K.g.Dom (cx v) w :=
  h.clm cxL

theorem wake_sub [Epoch] [Cur] (b : Birth) (l : LF) (q q' : State) :
    wake b l (q - q') = wake b l q - wake b l q' := by
  funext y
  exact cpOp_sub_right b (y 0) (fun z => tailSym l (X.cons (y 0) z.1, z.2))
    (berth (y 0) q) (berth (y 0) q') _

theorem flow_smul [Epoch] [Cur] {q : State} {y : X 4}
    (h : DifferentiableAt ℝ q y) (b : Birth) (l : LF) (c : ℝ) :
    flow b l (c • q) y = c • flow b l q y := by
  have hw : wake b l (c • q) y = c • wake b l q y := by
    simp only [wake, cpOpT, Pi.smul_apply]
    simpa only [Complex.coe_smul] using! cpOp_smul_right b (y 0)
      (fun z => tailSym l (X.cons (y 0) z.1, z.2)) (berth (y 0) q) (X.tail y) c
  simp only [flow, linear, Pi.sub_apply, hw, Pi.smul_apply, Matrix.mulVec_smul, smul_sub]
  erw [pd_smul _ (differentiableAt_const c) h, pd_const, zero_smul, zero_add]

/-- A real matrix as a complex operator. -/
def extendC [DecidableEq ι] :
    Matrix ι ι ℝ →L[ℝ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
  let op : Matrix ι ι ℂ →L[ℂ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  (op.restrictScalars ℝ).comp cxL

-- end internal

variable [Epoch] [Ladder] [Fact (Source.Good cfg rates)] [FlightFilm]
    {b : ℋ Birth} {I : ℋ (Set ℝ)} {t : ℋ ℝ} {l : ℋ LF} {q q' : ℋ State}
    {f f' : ℋ (X 3 → BranchVec)} {r m g : ℝ}

omit [FlightFilm] in
public theorem flow_sub (l : ℋ LF) (hq : Rollable b I q) (hq' : Rollable b I q')
    {y : ℋ (X 4)} (hy : Here b I y) :
    Ev (flow b l (q - q') y = flow b l q y - flow b l q' y) := /-impl-/ by
  evt [(hq.ucat hy).diff le_top, (hq'.ucat hy).diff le_top] with h h'
  simp only [flow, linear, wake_sub, Pi.sub_apply, Matrix.mulVec_sub]
  erw [pd_sub _ h h']
  abel

omit [FlightFilm] in
public theorem flow_add (hs : Sea b I) (l : ℋ LF)
    (hq : Rollable b I q) (hq' : Rollable b I q')
    {y : ℋ (X 4)} (hy : Here b I y) :
    Ev (flow b l (q + q') y = flow b l q y + flow b l q' y) := /-impl-/ by
  evt [flow_sub l (hq.add hq' hs) hq' hy] with h
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

omit [Ladder] [Fact (Source.Good cfg rates)] in
/-- The part above the diagonal blocks of `axisMatrix` vanishes. -/
public theorem axis_triangle (s : ℋ ℝ) :
    Ev ((axisMatrix s).submatrix BIndex.c BIndex.y = 0) ∧
    Ev ((axisMatrix s).submatrix BIndex.c BIndex.x = 0) ∧
    Ev ((axisMatrix s).submatrix BIndex.y BIndex.x = 0) := /-impl-/ by
  have h := (FlightFilm.axis_damped (s := s) (t := s)
    (by simp only [sub_self]; dominance only)).reg s (.all right_mem_uIcc)
  rw [← Ev.and_iff, ← Ev.and_iff]
  evt [h]
  simp only [axisMatrix, Glass.central, Matrix.submatrix_sub, Pi.sub_apply]
  erw [h.turn_cy, h.turn_cx, h.turn_yx]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;>
    simp [BIndex.c, BIndex.y, BIndex.x]

-- Use uniform ambient hypotheses (Epoch, Ladder, Fact and FlightFilm)
-- for the solver results and internal lemmas below.

set_option linter.unusedSectionVars false

-- begin internal

/-! ## Subsegments and propagators -/

namespace Reach
variable (hs : Reach b I t) {u v : ℋ ℝ}
include hs

theorem segment (hu : Ev (u ∈ I)) : Ev (uIcc t u ⊆ I) := by
  evt [hs.thick.interval, hs.mem, hu] with h ht hu
  exact h.uIcc_subset ht hu

theorem during (hu : Ev (u ∈ I)) (hv : Ev (v ∈ uIcc t u)) : Ev (v ∈ I) := by
  evt [hs.segment hu, hv] with h hv
  exact h hv

theorem duration (hu : Ev (u ∈ I)) : K.Bd 0 (u - t) := by
  have : Ev (|u - t| ≤ 3 + 3 * |slotLag|) := by
    evt [hs.bound, hu] with hb hu
    price only [hb hu]
  unfold slotLag at this
  dominance only [this, K.log_mag]

theorem gentle (hu : Ev (u ∈ I)) : Gentle axisMatrix t u :=
  (FlightFilm.axis_damped (hs.duration hu)).gentle

theorem prop_bd (hu : Ev (u ∈ I)) (hv : Ev (v ∈ uIcc t u)) :
    K.Bd 0 (matProp axisMatrix v u) := by
  have hu' : Ev (u ∈ uIcc t u) := .all right_mem_uIcc
  have hg := hs.gentle hu
  by_cases h : Ev (v ≤ u)
  · exact hg.forward _ _ hv hu' h
  apply hg.short _ _ hv hu'
  apply Dom.trans (.of_le _) (.const (3 : ℝ))
  evt [hs.bound, hu, hv, Ev.not_iff.mpr h] with hb hu hv h
  change |v-u| ≤ _
  change v ∈ Icc (min t u) (max t u) at hv
  price only [hb hu, hv, lt_of_not_ge h]

end Reach

theorem axis_coeff (t u : ℋ ℝ) : Ev (MatCoeff axisMatrix t u) := by
  unfold MatCoeff
  refine Ev.forall_iff.mpr fun s => ?_
  have h : UCAt ⊤ axisMatrix s := (FlightFilm.axis_sym s).1
  evt [h 0 le_top] with h
  exact fun _ => h

/-! ## Propagation principle for a single block -/

def block [Cur] (a : ι → BIndex) (s : ℝ) : Matrix ι ι ℝ :=
  (axisMatrix s).submatrix a a

/-- Block source after putting the corresponding diagonal block of
the leading ODE on the LHS. -/
def supply [Cur] (a : ι → BIndex) (q : State) (s : ℝ) (x : X 3) : ι → ℂ :=
  (pd 0 q (X.cons s x)) ∘ a - cx (block a s) *ᵥ (berth s q x ∘ a)

section

variable [DecidableEq ι]

theorem segment_formula [Cur] {q : State} {x : X 3} {t v : ℝ} (a : ι → BIndex)
    (hq : ∀ s ∈ uIcc t v, CAt 1 q (X.cons s x)) (hA : MatCoeff axisMatrix t v) :
    berth v q x ∘ a = cx (matProp (block a) t v) *ᵥ (berth t q x ∘ a) +
      ∫ s in t..v, cx (matProp (block a) s v) *ᵥ supply a q s x := by
  let L := (pickCLM a).restrictScalars ℝ
  have hb : MatCoeff (block a) t v := fun s hs =>
    (cutCLM ℝ a a).contDiff.contDiffAt.comp s (hA s hs)
  have hd (s) (hs : s ∈ uIcc t v) :
      HasDerivAt (fun r => berth r q x ∘ a) (pd 0 q (X.cons s x) ∘ a) s :=
    (L.hasFDerivAt.comp_hasDerivAt s (hq s hs).diff1.along_time :)
  apply hb.duhamelC (f := fun s => berth s q x ∘ a) (g := fun s => supply a q s x)
  · apply ContinuousOn.intervalIntegrable
    intro s hs
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.sub
    · have h := ((hq s hs).pd 0 (l := 0) le_rfl).continuousAt
      have h' := h.comp (f := fun t => X.cons t x) (by fun_prop)
      exact (L.continuous.continuousAt.comp h' :)
    · have h := extendC.continuous.continuousAt.comp (hb s hs).continuousAt
      exact (h.clm_apply (hd s hs).continuousAt :)
  · intro s hs
    change HasDerivWithinAt _ (cx (block a s) *ᵥ _ + (_ - _)) _ _
    rw [add_sub_cancel]
    exact (hd s hs).hasDerivWithinAt

/-- Weighted Duhamel. -/
theorem duhamel_dom {v : ℋ ℝ} (hw : K.Bd 0 (v - t))
    {A : ℋ (ℝ → Matrix ι ι ℝ)} {W : ℋ (ℝ → ℝ)}
    (hp : ∀ s : ℋ ℝ, Ev (s ∈ uIcc t v) →
      K.g.Dom (‖matProp A s v‖ * W s) (W v))
    {x : ℋ (ι → ℂ)} (hx : K.g.Dom x (W t))
    {f : ℋ (ℝ → ι → ℂ)} (hf : ∀ s : ℋ ℝ, Ev (s ∈ uIcc t v) → K.g.Dom (f s) (W s)) :
    K.g.Dom (cx (matProp A t v) *ᵥ x + ∫ s in t..v, cx (matProp A s v) *ᵥ f s) (W v) := by
  have ha (s : ℋ ℝ) : K.g.Dom (cx (matProp A s v)) ‖matProp A s v‖ :=
    dom_cx (by dominance only)
  apply (((ha t).el_mulVec hx).trans (hp _ (.all left_mem_uIcc))).add
  apply (Mass.one (by dominance only [hw])).dom_integral
  intro s hs
  simpa only [one_mul] using (((ha s).el_mulVec (hf _ hs)).trans (hp _ hs))

theorem enough_n (r s : ℝ) : ∃ n : ℕ, r-n*nine ≤ s := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((r-s)/nine)
  rw [div_lt_iff₀ (by price only)] at hn
  exact ⟨n, by price only [hn]⟩

theorem cut_price {P : ℝ → Prop}
    (h : ∃ r, ∀ s, r ≤ s → P s)
    (step : ∀ s, 0 ≤ s → P (s+nine) → P s) : P 0 := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨n, hn⟩ := enough_n r 0
  have hp : 0 < nine := by price only
  have loop (m : ℕ) (hm : P (m*nine)) : P 0 := by
    induction m with
    | zero => simpa using hm
    | succ m ih =>
      apply ih
      apply step _ (by positivity)
      simpa only [Nat.cast_succ, add_mul, one_mul] using hm
  exact loop n (hr _ (by price only [hn]))

/-- Bound one block at a given time, over the whole box. -/
def Cost (b : ℋ Birth) (a : ι → BIndex) (q : ℋ State) (s B : ℋ ℝ) : Prop :=
  ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.g.Dom (berth s q x ∘ a) B

omit [DecidableEq ι] in
theorem Cost.trans {a : ι → BIndex} {s B C : ℋ ℝ}
    (h : Cost b a q s B) (hle : K.g.Dom B C) : Cost b a q s C :=
  fun _ hx => (h _ hx).trans hle

/-- Conditional source estimate. For a given slice, to establish an estimate
at cost B (at or above residual tolerance), the solution block need only
be estimated at higher cost. -/
def Economy (b : ℋ Birth) (a : ι → BIndex) (q : ℋ State) (r : ℝ) (s : ℋ ℝ) : Prop :=
  ∀ B : ℋ ℝ, K.g.Dom (K.val ^ r) B →
    Cost b a q s (K.val ^ nine * B) →
    ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.g.Dom (supply a q s x) B

namespace Reach

-- Optionally restrict the estimate to forward times (P)

variable (hs : Reach b I t) (hq : Rollable b I q)
    (a : ι → BIndex) (P : (ℋ ℝ) → Prop)
    (hseg : ∀ v : ℋ ℝ, P v → ∀ s : ℋ ℝ, Ev (s ∈ uIcc t v) → P s)
include hs hq hseg

/-- Abstract propagation with a transported cost envelope W. -/
theorem haul
    (hec : ∀ s : ℋ ℝ, Ev (s ∈ I) → P s → Economy b a q r s)
    (W : ℋ (ℝ → ℝ))
    (hw : ∀ s : ℋ ℝ, K.g.Dom (K.val ^ r) (W s))
    (hp : ∀ v : ℋ ℝ, Ev (v ∈ I) → P v → ∀ s : ℋ ℝ, Ev (s ∈ uIcc t v) →
      K.g.Dom (‖matProp (block a) s v‖ * W s) (W v))
    (hic : Cost b a q t (W t)) :
    ∀ v : ℋ ℝ, Ev (v ∈ I) → P v → Cost b a q v (W v) := by
  -- Allow an extra exponent e for this block over the entire interval.
  let Good (e : ℝ) :=
    ∀ v : ℋ ℝ, Ev (v ∈ I) → P v → Cost b a q v (K.val ^ e * W v)
  suffices h : Good 0 by simpa only [Good, Real.rpow_zero, one_mul] using h
  apply cut_price
  · obtain ⟨d, hd⟩ := hq
    refine ⟨d-r, fun e he v hv _ x hx =>
      dom_pick ((hd.sized _ (.cons hv hx)).dom.trans ?_) a⟩
    dominance only [he, hw v]
  -- Improve e+nine → e: Duhamel at the improved exponent;
  -- at each intermediate time the block source already costs this much,
  -- by economy and the old bound.
  intro e he ih v hv hvp x hx
  have hreg : Ev (∀ s ∈ uIcc t v, CAt 1 q (X.cons s x)) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hm =>
      (hq.ucat (.cons (hs.during hv hm) hx)) 1 le_top
  apply Dom.congr _ (by
    evt [hreg, axis_coeff t v] with hreg ha
    exact (segment_formula a hreg ha).symm)
  apply duhamel_dom (W := fun s => K.val ^ e * W s) (hs.duration hv)
  · intro s hm
    dominance only [hp _ hv hvp _ hm]
  · exact (hic _ hx).trans (by dominance only [he])
  intro s hm
  have hsi := hs.during hv hm
  have hsp := hseg _ hvp s hm
  have hold : Cost b a q s (K.val ^ nine * (K.val ^ e * W s)) :=
    (ih s hsi hsp).trans (by dominance only)
  exact hec s hsi hsp _ ((hw s).trans (by dominance only [he])) hold x hx

theorem haul_flat
    (hec : ∀ s : ℋ ℝ, Ev (s ∈ I) → P s → Economy b a q r s)
    (hp : ∀ v : ℋ ℝ, Ev (v ∈ I) → P v → ∀ s : ℋ ℝ, Ev (s ∈ uIcc t v) →
      K.Bd 0 (matProp (block a) s v))
    (hic : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.Bd r (berth t q x ∘ a)) :
    ∀ v : ℋ ℝ, Ev (v ∈ I) → P v → Cost b a q v (K.val ^ r) :=
  hs.haul hq a P hseg hec (fun _ => K.val ^ r) (fun _ => .refl)
    (fun _ hv hvp _ hm => by dominance only [hp _ hv hvp _ hm])
    (fun _ hx => (hic _ hx).dom)

end Reach

def env (t : ℋ ℝ) (r h : ℝ) : ℋ (ℝ → ℝ) :=
  fun s => K.val ^ r + K.val ^ h * Real.exp (-90 * (s - t))

theorem floor_env {t s : ℋ ℝ} {h : ℝ} :
    K.g.Dom (K.val ^ r) (env t r h s) := by
  unfold env
  have : Ev (0 < Real.exp (-90 * (s - t))) := .all (Real.exp_pos _)
  dominance only [this]

theorem decay_env {s v : ℋ ℝ} {h : ℝ} (hsv : Ev (s ≤ v)) :
    K.g.Dom (Real.exp (-90 * (v - s)) * env t r h s) (env t r h v) := by
  apply Dom.of_le
  evt [decay_le hsv] with hD
  have hp := K.pos
  unfold env
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  rw [mul_add, mul_left_comm (Real.exp _) (K.val ^ h), ← Real.exp_add,
    show -90*(v-s) + -90*(s-t) = -90*(v-t) by ring]
  exact add_le_add (mul_le_of_le_one_left (by positivity) (le_trans (le_abs_self _) hD)) le_rfl

theorem forward {v s : ℋ ℝ} (h : Ev (t ≤ v)) (h' : Ev (s ∈ uIcc t v)) :
    Ev (t ≤ s) ∧ Ev (s ≤ v) := by
  rw [← Ev.and_iff]
  evt [h, h']
  rwa [uIcc_of_le h] at h'

theorem Reach.haul_decay (hs : Reach b I t) (hq : Rollable b I q)
    (a : ι → BIndex)
    (hec : ∀ s : ℋ ℝ, Ev (s ∈ I) → Ev (t ≤ s) → Economy b a q r s)
    (hp : ∀ v : ℋ ℝ, Ev (v ∈ I) → ∀ s : ℋ ℝ, Ev (s ∈ uIcc t v) → Ev (s ≤ v) →
      K.g.Dom (matProp (block a) s v) (Real.exp (-90 * (v - s))))
    {h : ℝ} (hic : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) →
      K.Bd h (berth t q x ∘ a)) :
    ∀ v : ℋ ℝ, Ev (v ∈ I) → Ev (t ≤ v) → Cost b a q v (env t r h v) := by
  apply hs.haul hq a (fun v => Ev (t ≤ v)) (fun _ h _ h' => (forward h h').1) hec _ (fun _ => floor_env)
  · intro v hv hvp s hm
    have hsv := (forward hvp hm).2
    have hh := hp v hv s hm hsv
    exact .trans (by dominance only [hh]) (decay_env hsv)
  intro x hx
  simp only [env, sub_self, mul_zero, Real.exp_zero, mul_one]
  dominance only [hic _ hx]

end

/-! ## Small source estimates -/

section
variable [Cur]

/-- Contribution to block a from block d via the wake. -/
def spray (b : Birth) (a : ι → BIndex) (d : κ → BIndex)
    (l : LF) (q : State) (s : ℝ) (x : X 3) : ι → ℂ :=
  cpOp b s
    (fun z => (tailSym l (X.cons s z.1, z.2)).submatrix a d)
    (fun x => berth s q x ∘ d) x

/-- Total contribution to block a from block d. -/
def gust (b : Birth) (a : ι → BIndex) (d : κ → BIndex)
    (l : LF) (q : State) (s : ℝ) (x : X 3) : ι → ℂ :=
  spray b a d l q s x + cx ((axisMatrix s).submatrix a d) *ᵥ (berth s q x ∘ d)

theorem wake_cons (b : Birth) (l : LF) (q : State) (s : ℝ) (x : X 3) :
    wake b l q (X.cons s x) = spray b id id l q s x := by
  simp only [wake, cpOpT, X.cons_zero, X.tail_cons]
  rfl

end

section
variable {s : ℋ ℝ} (hs : Sail b s) (hl : Soft s l)
include hs hl

theorem Sail.spray_gain
    (a : ι → BIndex) (d : κ → BIndex) {B : ℋ ℝ}
    (hf : Cost b d q s (K.val ^ nine * B))
    (x : ℋ (X 3)) (hx : Ev (x ∈ b.parcel.box)) :
    K.g.Dom (spray b a d l q s x) B := by
  unfold spray
  unfold Cost at hf
  refine (cp_box (N := K.val ^ (-100*nine)) hs.shape ?_ hf).trans ?_
  · intro k hk
    exact (hs.tail_mode hl hx hk).dom.clm (cutCLM ℂ a d)
  · dominance only

theorem Sail.gust_small
    (a : ι → BIndex) (d : κ → BIndex)
    (hf : Cost b d q s (K.val ^ r))
    (x : ℋ (X 3)) (hx : Ev (x ∈ b.parcel.box)) :
    K.g.Dom (gust b a d l q s x) (K.val ^ r) := by
  apply (hs.spray_gain hl a d (hf.trans (by dominance only)) _ hx).add
  have h : K.g.Dom (cx ((axisMatrix s).submatrix a d)) (K.val ^ (0 : ℝ)) :=
    dom_cx ((FlightFilm.axis_sym s).val.clm (cutCLM ℝ a d))
  exact (h.el_mulVec (hf _ hx)).trans (by dominance only)

end

theorem Sea.wake_gain (hs : Sea b I) (hl : Bearing I l)
    (hf : Sized b I g q) :
    Sized b I (g-nine) (wake b l q) := by
  intro y hy
  apply Bd.of_dom
  apply ((hs.sail hy.time).spray_gain (hl hy.time) id id (fun _ hx =>
    (hf _ (.cons hy.time hx)).dom.trans (by dominance only)) _ hy.box).congr
  evt []
  rw [← wake_cons, X.cons_tail]

theorem Sea.econ_id (hs : Sea b I) (hl : Bearing I l)
    (he : Sized b I r (flow b l q))
    (s : ℋ ℝ) (hm : Ev (s ∈ I)) :
    Economy b id q r s := by
  intro B hB hf x hx
  have hw := (hs.sail hm).spray_gain (hl hm) id id hf _ hx
  apply (((he _ (.cons hm hx)).dom.trans hB).add hw).congr
  evt []
  simp only [flow, Pi.sub_apply, wake_cons, sub_add_cancel, linear, X.cons_zero]
  rfl

-- end internal

/-- Basic propagation of sizes, also giving uniqueness to high powers by subtraction. -/
public theorem Reach.propagate (hs : Reach b I t) (hl : Bearing I l)
    (hq : Rollable b I q)
    (he : Sized b I r (flow b l q))
    (h0 : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.Bd r (berth t q x)) :
    Sized b I r q := /-impl-/ by
  intro y hy
  apply Bd.of_dom
  have h := hs.haul_flat hq id (fun _ => True) (fun _ _ _ _ => trivial)
    (fun _ hv _ => hs.econ_id hl he _ hv)
    (fun _ hv _ _ hm => hs.prop_bd hv hm)
    h0 _ hy.time trivial _ hy.box
  simpa only [Function.comp_id, berth, X.cons_tail] using h

-- begin internal

/-! ## Splitting into C, physical and gauge -/

section
variable [Cur]

omit [Cur] [Fintype ι] in
theorem matrix_split (a : ι → BIndex) (M : Matrix BIndex BIndex ℂ) (v : BranchVec) :
    (M *ᵥ v) ∘ a = M.submatrix a BIndex.c *ᵥ (v ∘ BIndex.c) +
      M.submatrix a BIndex.y *ᵥ (v ∘ BIndex.y) +
      M.submatrix a BIndex.x *ᵥ (v ∘ BIndex.x) := by
  funext i
  simp only [Function.comp_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    add_assoc]
  rfl

theorem hear_pick (b : Birth) (a : ι → BIndex) (f : X 3 → BranchVec) (k : Net.Key) :
    b.parcel.hear (fun x => f x ∘ a) k = b.parcel.hear f k ∘ a :=
  PO.hear_map (pickCLM a) b.parcel f k

theorem wake_split (b : Birth) (a : ι → BIndex) (l : LF)
    (q : State) (s : ℝ) (x : X 3) :
    wake b l q (X.cons s x) ∘ a = spray b a BIndex.c l q s x +
      spray b a BIndex.y l q s x + spray b a BIndex.x l q s x := by
  change pickCLM a (wake b l q (X.cons s x)) = _
  simp only [wake, cpOpT, X.cons_zero, X.tail_cons, spray, cpOp, ← Finset.sum_add_distrib, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [← smul_add, map_smul]
  congr 1
  simp only [hear_pick]
  exact matrix_split a (tailSym l _) (b.parcel.hear (berth s q) k)

theorem flow_split (b : Birth) (a : ι → BIndex) (l : LF)
    (q : State) (s : ℝ) (x : X 3) :
    flow b l q (X.cons s x) ∘ a =
      pd 0 q (X.cons s x) ∘ a -
        (gust b a BIndex.c l q s x + gust b a BIndex.y l q s x + gust b a BIndex.x l q s x) := by
  simp only [flow, Pi.sub_apply, linear, X.cons_zero]
  change pd 0 q (X.cons s x) ∘ a - (cx (axisMatrix s) *ᵥ berth s q x) ∘ a -
    wake b l q (X.cons s x) ∘ a = _
  have cut {κ : Type} (d : κ → BIndex) :
      cx ((axisMatrix s).submatrix a d) = (cx (axisMatrix s)).submatrix a d := rfl
  rw [matrix_split, wake_split]
  simp only [gust, cut]
  abel

end

section
variable (hs : Sea b I) (hl : Bearing I l)
include hs hl

/-- It suffices to estimate the two other blocks as sources. -/
theorem Sea.econ_cross
    (hf : Sized b I r (flow b l q)) {s : ℋ ℝ} (hh : Ev (s ∈ I))
    (a : ι → BIndex) (d : κ → BIndex) (e : ρ → BIndex)
    (split : ∀ x : ℋ (X 3), Ev (
      gust b a BIndex.c l q s x + gust b a BIndex.y l q s x + gust b a BIndex.x l q s x =
      gust b a d l q s x + gust b a e l q s x + gust b a a l q s x))
    (hd : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.g.Dom (gust b a d l q s x) (K.val ^ r))
    (he : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.g.Dom (gust b a e l q s x) (K.val ^ r)) :
    Economy b a q r s := by
  intro B hB hb x hx
  have hc := dom_pick (hf _ (.cons hh hx)).dom a
  have cross := (hd x hx).add (he x hx)
  have spray := (hs.sail hh).spray_gain (hl hh) a a hb x hx
  apply (((hc.add cross).trans hB).add spray).congr
  evt [split x] with h
  rw [flow_split, h]
  unfold supply block gust
  abel

end

theorem gust_leak (hs : Sea b I)
    (hg : Sized b I g q) (hm : g+m+nine ≤ r) {s : ℋ ℝ} (hs' : Ev (s ∈ I))
    (a : ι → BIndex) (d : κ → BIndex)
    (ha : Ev ((axisMatrix s).submatrix a d = 0))
    (ht : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) →
      ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
        K.Bd m ((tailSym l (mode b s x k)).submatrix a d))
    (x : ℋ (X 3)) (hx : Ev (x ∈ b.parcel.box)) :
    K.g.Dom (gust b a d l q s x) (K.val ^ r) := by
  have sp : K.g.Dom (spray b a d l q s x) (K.val ^ r) := by
    unfold spray
    refine (cp_box (N := K.val ^ m) hs.shape ?_
      (fun _ hy => dom_pick (hg _ (.cons hs' hy)).dom d)).trans ?_
    · exact fun k hk => (ht x hx k hk).dom
    · dominance only [hm]
  apply sp.congr
  evt [ha]
  have eq : cx (0 : Matrix ι κ ℝ) = 0 := map_zero cxL
  rw [gust, ha, eq, Matrix.zero_mulVec, add_zero]

theorem dom_branch {v : ℋ BranchVec} {B : ℋ ℝ}
    (hc : K.g.Dom (v ∘ BIndex.c) B) (hy : K.g.Dom (v ∘ BIndex.y) B)
    (hx : K.g.Dom (v ∘ BIndex.x) B) :
    K.g.Dom v B := by
  apply Dom.pi
  rintro (i|i|i)
  · exact hc.clm (ContinuousLinearMap.proj i)
  · exact hy.clm (ContinuousLinearMap.proj i)
  · exact hx.clm (ContinuousLinearMap.proj i)

-- end internal

namespace Reach

variable (hs : Reach b I t) (hl : Bearing I l)
    (hq : Rollable b I q)
    (hg : Sized b I g q)
    (he : Sized b I r (flow b l q))
    (hf : Baffles b I l m)
    (hm : g + m + nine ≤ r)
include hs hl hq hg he hf hm

-- begin internal

theorem thru_c {h : ℝ}
    (hc : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.Bd h (berth t q x ∘ BIndex.c)) :
    ∀ v : ℋ ℝ, Ev (v ∈ I) → Ev (t ≤ v) → Cost b BIndex.c q v (env t r h v) := by
  refine hs.haul_decay hq BIndex.c ?_
    (fun _ hv _ hn => (hs.gentle hv).constraint _ _ hn (.all right_mem_uIcc)) hc
  intro s hh _
  apply hs.econ_cross hl he hh BIndex.c BIndex.y BIndex.x (fun _ => by evt []; abel)
  · exact gust_leak hs.toSea hg hm hh _ _ (axis_triangle s).1
      (fun _ hx _ hk => (hf _ hh _ hx _ hk).1)
  · exact gust_leak hs.toSea hg hm hh _ _ (axis_triangle s).2.1
      (fun _ hx _ hk => (hf _ hh _ hx _ hk).2.1)

-- end internal

/-- Transient estimate for the constraint. -/
public theorem damp_c {h : ℝ}
    (hc : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.Bd h (berth t q x ∘ BIndex.c))
    (y : ℋ (X 4)) (hy : Here b I y) (ht : Ev (t ≤ y 0)) :
    K.g.Dom (q y ∘ BIndex.c)
      (K.val ^ r + K.val ^ h * Real.exp (-90 * (y 0 - t))) := /-impl-/ by
  simpa only [berth, X.cons_tail, env] using
    hs.thru_c hl hq hg he hf hm hc _ hy.time ht _ hy.box

/-- Forgetting gauge data. -/
public theorem damp
    (hc : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.Bd r (berth t q x ∘ BIndex.c))
    (hp : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.Bd r (berth t q x ∘ BIndex.y))
    (y : ℋ (X 4)) (hy : Here b I y) (ht : Ev (t ≤ y 0)) :
    K.g.Dom (q y)
      (K.val ^ r + K.val ^ g * Real.exp (-90 * (y 0 - t))) := /-impl-/ by
  -- C estimate now yields a flat cost.
  have hC (v : ℋ ℝ) (hv : Ev (v ∈ I)) (h : Ev (t ≤ v)) :
      Cost b BIndex.c q v (K.val ^ r) := by
    apply (hs.thru_c hl hq hg he hf hm hc v hv h).trans
    unfold env
    dominance only [decay_le h]
  -- Next Y: neutral; controlled sources from C, leakage only from X.
  have hY : ∀ v : ℋ ℝ, Ev (v ∈ I) → Ev (t ≤ v) → Cost b BIndex.y q v (K.val ^ r) := by
    refine hs.haul_flat hq BIndex.y (fun v => Ev (t ≤ v)) (fun _ h _ h' => (forward h h').1) ?_
      (fun _ hv _ _ hn => (hs.gentle hv).phys _ _ hn (.all right_mem_uIcc)) hp
    intro s hh ht
    apply hs.econ_cross hl he hh BIndex.y BIndex.c BIndex.x (fun _ => by evt []; abel)
    · exact (hs.sail hh).gust_small (hl hh) _ _ (hC s hh ht)
    · exact gust_leak hs.toSea hg hm hh _ _ (axis_triangle s).2.2
        (fun _ hx _ hk => (hf _ hh _ hx _ hk).2.2)
  -- Finally X: larger launch, but damping.
  have hX : ∀ v : ℋ ℝ, Ev (v ∈ I) → Ev (t ≤ v) → Cost b BIndex.x q v (env t r g v) := by
    refine hs.haul_decay hq BIndex.x ?_
      (fun _ hv _ hn => (hs.gentle hv).gauge _ _ hn (.all right_mem_uIcc))
      (fun _ hx => Bd.of_dom (dom_pick (hg _ (.cons hs.mem hx)).dom _))
    intro s hh ht
    exact hs.econ_cross hl he hh BIndex.x BIndex.c BIndex.y (fun _ => by evt []; rfl)
      ((hs.sail hh).gust_small (hl hh) _ _ (hC s hh ht))
      ((hs.sail hh).gust_small (hl hh) _ _ (hY s hh ht))
  suffices K.g.Dom (berth (y 0) q (X.tail y)) (env t r g (y 0)) by
    simpa only [berth, X.cons_tail, env] using this
  exact dom_branch ((hC _ hy.time ht _ hy.box).trans floor_env)
    ((hY _ hy.time ht _ hy.box).trans floor_env)
    (hX _ hy.time ht _ hy.box)

end Reach

/-! ## Combining solutions -/

public theorem Cruise.restart (h : Cruise b I t l f q) (u : ℋ ℝ) :
    Cruise b I u l (berth u q) q := /-impl-/ by
  refine ⟨h.roll, h.eqn, fun _ _ => ?_⟩
  simp only [sub_self]
  exact Negl.zero

public theorem Cruise.add (c : Cruise b I t l f q) (d : Cruise b I t l f' q') (hs : Sea b I) :
    Cruise b I t l (f + f') (q + q') := /-impl-/ by
  refine ⟨c.roll.add d.roll hs, ?_, ?_⟩
  · intro y hy
    apply ((c.eqn _ hy).add (d.eqn _ hy)).congr
    evt [flow_add hs l c.roll d.roll hy] with he
    exact he.symm
  intro x hx
  simpa only [berth, Pi.add_apply, add_sub_add_comm] using (c.start _ hx).add (d.start _ hx)

public theorem Cruise.smul (h : Cruise b I t l f q) (hs : Sea b I)
    {c : ℋ ℝ} (hc : K.Bd 0 c) :
    Cruise b I t l (c • f) (c • q) := /-impl-/ by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := h.roll
    refine ⟨r, fun _ hm => ?_⟩
    exact ((hr hm).smul hs.shape (.const hc.dom)).mono (by dominance only)
  · intro y hy
    suffices K.Negl (c • flow b l q y) from this.congr (by
      evt [(h.roll.ucat hy).diff le_top] with h
      exact (flow_smul h ..).symm)
    dominance only [hc, h.eqn y hy]
  intro x hx
  have h : K.Negl (c • (berth t q x - f x)) := by
    dominance only [hc, h.start x hx]
  simpa only [berth, Pi.smul_apply, smul_sub] using h

/-! ## Finite approximation and uniqueness -/

/-- Launch condition up to negligible, equation up to cost r.
We'll improve r with Picard iteration. -/
public structure Attempt (b : ℋ Birth) (I : ℋ (Set ℝ)) (t : ℋ ℝ)
    (l : ℋ LF) (f : ℋ (X 3 → BranchVec)) (q : ℋ State) (r : ℝ) : Prop where
  roll : Rollable b I q
  err : Sized b I r (flow b l q)
  start (x : ℋ (X 3)) : Ev (x ∈ b.parcel.box) → K.Negl (berth t q x - f x)

public theorem Cruise.attempt (h : Cruise b I t l f q) (r : ℝ) :
    Attempt b I t l f q r := /-impl-/
  ⟨h.roll, absent_iff.mp h.eqn r, h.start⟩

public theorem Attempt.propagate (h : Attempt b I t l f q r) (hs : Reach b I t) (hl : Bearing I l)
    {s : ℝ} (hrs : r ≤ s)
    (hf : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.Bd s (f x)) :
    Sized b I s q := /-impl-/ by
  apply hs.propagate hl h.roll (h.err.mono hrs)
  intro x hx
  simpa only [sub_add_cancel] using (h.start x hx s).add (hf x hx)

public theorem Attempt.sub (h : Attempt b I t l f q r) (h' : Attempt b I t l f' q' r)
    (hs : Sea b I) : Attempt b I t l (f - f') (q - q') r := /-impl-/ by
  refine ⟨h.roll.sub h'.roll hs, ?_, ?_⟩
  · intro y hy
    apply ((h.err y hy).sub (h'.err y hy)).congr
    evt [flow_sub l h.roll h'.roll hy] with hf
    exact hf.symm
  intro x hx
  apply ((h.start x hx).sub (h'.start x hx)).congr
  exact .all (sub_sub_sub_comm ..)

-- begin internal

theorem Reach.close (hs : Reach b I t) (hl : Bearing I l)
    (h : Attempt b I t l f q r) (h' : Attempt b I t l f q' r) :
    Sized b I r (q - q') := by
  apply (h.sub h' hs.toSea).propagate hs hl le_rfl
  simp only [sub_self]
  exact fun _ _ => Bd.zero

-- end internal

public theorem Reach.unique (hs : Reach b I t) (hl : Bearing I l) {q' : ℋ State}
    (h : Cruise b I t l f q) (h' : Cruise b I t l f q') : Absent b I (q - q') := /-impl-/
  absent_iff.mpr fun r => hs.close hl (h.attempt r) (h'.attempt r)

-- begin internal

/-! ## Duhamel solution -/

def carrier [Cur] (z : ℝ × ℝ) :=
  extendC (matProp axisMatrix z.1 z.2)

theorem Reach.carrier_sym (hs : Reach b I t)
    {s v : ℋ ℝ} (hv : Ev (v ∈ I)) (hm : Ev (s ∈ uIcc t v)) :
    K.g.Sym ⊤ carrier (s, v) (fun _ => fastT) 1 := by
  have h : K.Sym z 0 (fun z : ℝ × ℝ => matProp axisMatrix z.1 z.2) (s, v) :=
    sym_matProp_inside (fun w _ => (FlightFilm.axis_sym w).mono (by dominance only))
      (fun _ hw _ => hs.prop_bd (hs.during hv hw)) hm
  exact ((h.clm extendC).mono (by dominance only)).cost
    (fun _ => by unfold fastT; dominance only)

/-- Duhamel for the leading ODE. -/
def addOn [Cur] (t : ℝ) (f : X 3 → BranchVec) (e : State) : State :=
  fun y => carrier (t, y 0) (f (X.tail y)) +
    ∫ s in t..y 0, carrier (s, y 0) (berth s e (X.tail y))

theorem addOn_berth [Cur] (f : X 3 → BranchVec) (e : State) (t v : ℝ) (x : X 3) :
    berth v (addOn t f e) x = cx (matProp axisMatrix t v) *ᵥ f x +
      ∫ s in t..v, cx (matProp axisMatrix s v) *ᵥ berth s e x := by
  simp only [berth, addOn, X.cons_zero, X.tail_cons]
  rfl

theorem addOn_start [Cur] (f : X 3 → BranchVec) (e : State) (t : ℝ) :
    berth t (addOn t f e) = f := by
  funext x
  simp [addOn_berth, cx_one]

namespace Reach
variable (hs : Reach b I t) {e : ℋ State}
include hs

theorem roll_addOn (hf : Packed b.parcel f (K.val ^ r)) (he : Roller b I r e) :
    Roller b I r (addOn t f e) := by
  intro v hv
  have cs : K.g.Sym ⊤ (fun s => carrier (t, s)) v (fun _ => fastT) 1 :=
    (hs.carrier_sym hv (.all left_mem_uIcc)).pullAxes (A := fun s => (t, s))
      _ (.all (.right t)) (fun _ _ _ => by dominance only) (fun _ _ _ => trivial)
  unfold addOn
  apply Roll.add _ _ hs.shape
  · exact ((hf.roll hs.shape _ _).clm hs.shape cs).mono (by dominance only)
  · exact Roll.integral_apply hs.shape (by unfold fastT; dominance only)
      (hs.duration hv) (f := e) (L := carrier)
      (fun _ hm => ⟨_, _, he (hs.during hv hm), hs.carrier_sym hv hm, by dominance only⟩)

theorem reg_berth (he : Rollable b I e) {v : ℋ ℝ} (hv : Ev (v ∈ I))
    {x : ℋ (X 3)} (hx : Ev (x ∈ b.parcel.box)) :
    Ev (∀ s ∈ uIcc t v, ContDiffAt ℝ 0 (fun r => berth r e x) s) := by
  refine Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun hm => ?_
  evt [he.ucat (.cons (hs.during hv hm) hx) 0 le_top] with h
  exact h.comp s (f := fun r => X.cons r x) (by clear h; fun_prop)

theorem deriv_addOn (hf : Packed b.parcel f (K.val ^ r)) (he : Roller b I r e)
    {y : ℋ (X 4)} (hy : Here b I y) :
    Ev (pd 0 (addOn t f e) y = linear (addOn t f e) y + e y) := by
  have hr : Rollable b I (addOn t f e) := ⟨_, hs.roll_addOn hf he⟩
  let x : ℋ (X 3) := X.tail y
  let v : ℋ ℝ := y 0
  evt [hs.reg_berth ⟨_, he⟩ hy.time hy.box, (hr.ucat hy).diff le_top,
    axis_coeff t v] with hg hq ha
  have hyx : X.cons v x = y := X.cons_tail y
  rw [← hyx] at hq
  have hd : HasDerivAt (fun s => berth s (addOn t f e) x)
      (cx (axisMatrix v) *ᵥ berth v (addOn t f e) x + berth v e x) v := by
    simp only [addOn_berth]
    exact ha.derivC hg (f x)
  simpa only [berth, hyx] using! hq.along_time.unique hd

theorem roll_wake (hl : Bearing I l) (hq : Roller b I r q) :
    Roller b I r (wake b l q) := by
  have h : Rollable b I q := ⟨_, hq⟩
  exact (h.cp hs.toSea (fun _ hm => (hs.sail hm).tail_ok (hl hm))).renew hs.toSea
    ((hs.wake_gain hl hq.sized).mono (by price only))

end Reach

/-! ## Finite approximants -/

/-- Picard iteration. -/
def train [Cur] (b : Birth) (t : ℝ) (l : LF) (f : X 3 → BranchVec) :
    ℕ → State
  | 0 => 0
  | n+1 => addOn t f (wake b l (train b t l f n))

namespace Reach
variable (hs : Reach b I t) (hl : Bearing I l) (hf : Packed b.parcel f (K.val ^ r))
include hs hl hf

theorem roll_train (n : ℕ) : Roller b I r (train b t l f n) := by
  induction n with
  | zero => simp only [train]; exact fun _ _ => .zero
  | succ _ ih => simp only [train]; exact hs.roll_addOn hf (hs.roll_wake hl ih)

/-- The next iterate's residual is wake on an increment, giving a power gain. -/
theorem improves {n : ℕ} {s : ℝ}
    (h : Sized b I (s+nine) (train b t l f n - train b t l f (n+1))) :
    Attempt b I t l f (train b t l f (n+1)) s := by
  have h' := (hs.wake_gain hl h).mono (add_sub_cancel_right s nine).le
  have he := hs.roll_wake hl (hs.roll_train hl hf n)
  constructor
  · exact ⟨_, hs.roll_train hl hf _⟩
  · intro y hy
    apply (h' y hy).congr
    evt [hs.deriv_addOn hf he hy] with hd
    simp only [train, flow, wake_sub, Pi.sub_apply, hd, add_sub_cancel_left]
  · intro x _
    apply Negl.zero.congr
    evt []
    rw [train, addOn_start, sub_self]

/-- All sufficiently late iterates attain a given accuracy.
For the induction, two consecutive such iterates are also close
to this accuracy (by propagation!), so apply `improves`. -/
theorem accuracy (n m : ℕ) (hm : n ≤ m) :
    Attempt b I t l f (train b t l f (m+1)) (r-n*nine) := by
  have hr := hs.roll_train hl hf
  induction n generalizing m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    apply hs.improves hl hf
    intro y hy
    exact (((hr m).sized y hy).sub ((hr (m+1)).sized y hy)).mono (by price only)
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      apply hs.improves hl hf
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub, sub_add_cancel]
      exact hs.close hl (ih m (by omega)) (ih (m+1) (by omega))

end Reach

/-! ## All orders by saturation -/

-- Like Attempt with uniform Roll bound to use saturation.

def StageOK (b : ℋ Birth) (I : ℋ (Set ℝ)) (t : ℋ ℝ)
    (l : ℋ LF) (f : ℋ (X 3 → BranchVec)) (q : ℋ State) (s : ℝ) : Prop :=
  Roller b I 1e8 q ∧ Sized b I s (flow b l q) ∧
  ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.Negl (berth t q x - f x)

theorem stage_cruise :
    (∀ n : ℕ, StageOK b I t l f q (-n)) ↔ Cruise b I t l f q ∧ Roller b I 1e8 q := by
  constructor
  · intro h
    refine ⟨⟨⟨_, (h 0).1⟩, ?_, (h 0).2.2⟩, (h 0).1⟩
    apply absent_iff.mpr
    intro r
    obtain ⟨n, hn⟩ := exists_nat_gt (-r)
    exact (h n).2.1.mono (by price only [hn])
  · exact fun h _ => ⟨h.2, (h.1.attempt _).err, h.1.start⟩

theorem Reach.compact (hs : Reach b I t) (hl : Bearing I l)
    (hf : Packed b.parcel f (K.val ^ (1e8 : ℝ))) :
    ∃ q : ℋ State, Cruise b I t l f q ∧ Roller b I 1e8 q := by
  simp only [← stage_cruise]
  refine Sat.compact_nat (P := fun n q => StageOK b I t l f q (-n)) (fun _ => by sati) ?_
  intro m
  obtain ⟨n, hn⟩ := enough_n 1e8 (-m)
  have h := hs.accuracy hl hf n n le_rfl
  exact ⟨_, fun i hi => ⟨hs.roll_train hl hf (n+1),
    h.err.mono (hn.trans (by price only [hi])), h.start⟩⟩

theorem selected : Selects solve := by
  obtain ⟨F, hF⟩ := Sat.selector
    (R := fun z : ℋ (Birth × Set ℝ × ℝ × LF × (X 3 → BranchVec)) => fun q =>
      ∀ n : ℕ, StageOK z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 q (-n)) (by sati)
  refine Classical.epsilon_spec (p := Selects) ?_
  refine ⟨fun b I t l f => F (b, I, t, l, f), ?_⟩
  intro b I t l f q h hq
  exact (stage_cruise.mp (hF (b, I, t, l, f) ⟨q, stage_cruise.mpr ⟨h, hq⟩⟩)).1

-- end internal

/-- Solution (up to negligible) selected internally; also rolls to the
same exponent as launch. -/
public theorem Reach.solution (hs : Reach b I t) (hl : Bearing I l)
    (hr : r ≤ 1e8) (hf : Packed b.parcel f (K.val ^ r)) :
    Cruise b I t l f (solve b I t l f) ∧ Roller b I r (solve b I t l f) := /-impl-/ by
  obtain ⟨q, hc, hq⟩ := hs.compact hl (hf.mono (by dominance only [hr]))
  have h := selected _ _ _ _ _ _ hc hq
  exact ⟨h, h.roll.renew hs.toSea
    ((h.attempt r).propagate hs hl le_rfl fun _ hx => Bd.of_dom (hf.val hx))⟩

/-! ## Regularity on arcs -/

/-- Tail values on modes admit arc plots. -/
public theorem Trade.tail_plot (hs : Sea b I)
    {l : ℋ (ℝ → LF)} (hl : Trade I l)
    {t : ℋ ℝ} (ht : Ev (t ∈ I))
    {x : ℋ (X 3)} (hx : Ev (x ∈ b.parcel.box))
    {k : ℋ Net.Key} (hk : Ev (k ∈ b.parcel.band)) :
    K.Plot .arc (fun a => tailSym (l a) (mode b t x k)) := /-impl-/ by
  obtain ⟨P, hz, hp, _⟩ := (hs.sail ht).tip hx hk
  have hg : K.Plot .arc (fun a => pScope.gen (glass (l a)) 1 (mode b t x k)) := by
    refine Eq.mp (congrArg (fun z : ℋ Z4 =>
      K.Plot .arc (fun a => pScope.gen (glass (l a)) 1 z)) hz) ?_
    refine pScope.regular_gen.plot (FlightFilm.axis_arc hp.axis (fun _ ha =>
      hl.bearing _ ha ht) (by price only) (hl.plots _ ht)) (h := fun _ => 1) ?_
    have h1 : K.Bd (0.82*p) (fun [_] => (1 : ℝ)) := by dominance only
    exact ⟨.const h1.modt, fun _ _ => h1⟩
  -- tailSym differs from gen by a moderate constant (evaluate at zero).
  have h₀ := ((hs.sail ht).tail_mode (hl.bearing _ Bd.zero ht) hx hk).modt
  apply (hg.add (.const (h₀.sub (hg.modt Bd.zero)))).congr
  intro a _
  evt []
  unfold tailSym
  abel

-- begin internal

def Flotilla (b : ℋ Birth) (I : ℋ (Set ℝ)) (e : ℋ (ℝ → State)) : Prop :=
  ∀ y : ℋ (X 4), Here b I y → K.Plot .arc (fun a => e a y)

theorem Sea.plot_wake (hs : Sea b I)
    {l : ℋ (ℝ → LF)} (hl : Trade I l)
    {e : ℋ (ℝ → State)} (he : Flotilla b I e) :
    Flotilla b I (fun a => wake b (l a) (e a)) := by
  intro y hy
  unfold wake cpOpT
  exact cp_plot hs.shape (fun _ hk => hl.tail_plot hs hy.time hy.box hk)
    (fun _ hx => he _ (.cons hy.time hx))

theorem Reach.plot_addOn (hs : Reach b I t)
    {f : ℋ (ℝ → X 3 → BranchVec)}
    (hp : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.Plot .arc (fun s => f s x))
    {e : ℋ (ℝ → State)} (he : Flotilla b I e)
    (hr : ∀ a : ℋ ℝ, K.Bd 0 a → Rollable b I (e a)) :
    Flotilla b I (fun a => addOn t (f a) (e a)) := by
  intro y hy
  have hm {s : ℋ ℝ} (h : Ev (s ∈ uIcc t (y 0))) :
      K.Modt ((carrier (s, y 0)).restrictScalars ℝ) := by
    have heq : Ev (‖(carrier (s, y 0)).restrictScalars ℝ‖ = ‖carrier (s, y 0)‖) :=
      .all (ContinuousLinearMap.norm_restrictScalars _)
    dominance only [heq, (hs.carrier_sym hy.time h).val]
  unfold addOn
  apply ((hp _ hy.box).clm (hm (.all left_mem_uIcc))).add
  apply plot_intervalIntegral (hs.duration hy.time).modt
  · intro a ha
    apply Ev.mono (p := ContinuousOn
      (fun s => carrier (s, y 0) (berth s (e a) (X.tail y))) (uIcc t (y 0))) _
      (fun h => h.intervalIntegrable)
    refine Ev.forall_iff.mpr (fun s => Ev.imp_iff.mpr fun h => ?_)
    evt [h, (hs.carrier_sym hy.time h).1 0 le_top,
      hs.reg_berth (hr a ha) hy.time hy.box] with h hc hg
    have hc' := hc.continuousAt.comp (f := fun r => (r, y 0))
      (continuousAt_id.prodMk_nhds (continuousAt_const (y := y 0)))
    exact (hc'.clm_apply (hg s h).continuousAt).continuousWithinAt
  intro s hs'
  have h := hs'.mono (fun h => uIoc_subset_uIcc h)
  exact (he _ (.cons (hs.during hy.time h) hy.box)).clm (hm h)

-- end internal

/-- Solutions preserve arc plots, varying low input and launch. -/
public theorem Reach.solve_plot (hs : Reach b I t)
    {l : ℋ (ℝ → LF)} {f : ℋ (ℝ → X 3 → BranchVec)}
    (hl : Trade I l)
    (hf : ∀ s : ℋ ℝ, K.Bd 0 s → Packed b.parcel (f s) (K.val ^ (1e8 : ℝ)))
    (hp : ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) → K.Plot .arc (fun s => f s x))
    (y : ℋ (X 4)) (hy : Here b I y) :
    K.Plot .arc (fun s => solve b I t (l s) (f s) y) := /-impl-/ by
  have plots (n : ℕ) : Flotilla b I (fun a => train b t (l a) (f a) n) := by
    induction n with
    | zero =>
      simp only [train]
      exact fun _ _ => .const ⟨0, .zero⟩
    | succ n ih =>
      simp only [train]
      apply hs.plot_addOn hp (hs.plot_wake hl ih)
      intro a ha
      have hb := hl.bearing a ha
      exact ⟨_, hs.roll_wake hb (hs.roll_train hb (hf a ha) n)⟩
  apply Plot.of_approx
  intro r
  obtain ⟨n, hn⟩ := enough_n 1e8 r
  refine ⟨_, plots (n+1) _ hy, ?_⟩
  intro a ha
  have hb := hl.bearing a ha
  have hc := (hs.solution hb le_rfl (hf a ha)).1
  exact (hs.close hb
    (hc.attempt _) (hs.accuracy hb (hf a ha) n n le_rfl) y hy).mono hn

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight
