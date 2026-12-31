module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Gronwall -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Primitive -- internal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

-- internal

/-!
# Maximal flows

Once `h : Flows v s t x`,
* `h.hasDerivAt` differentiates `fun t ↦ flow v s t x` at `t`;
* `h.mono` gives existence at all intermediate times;
* `h.regular` extracts regularity at the endpoint;
* `h.symm` and `h.trans` give the groupoid law;
* `h.eventually` and `h.continuousAt` give open domain and continuity.

`Regular.flows` starts the flow at zero time difference.
`Sol.flows`, `Sol.flow_eq` are the canonical comparison to any solution.
`flows_continue` is a bootstrap lemma.

Internally the existence/continuity part is proved together with
smooth dependence (see Smooth). The engine is Picard on a normed
path space; see the Volterra section.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

public noncomputable section

set_option autoImplicit false

open Filter Function Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Regularity -/

-- begin internal

section
variable {P : Type*} [TopologicalSpace P] {p : P}

/-- Joint continuity and uniform spatial Lipschitz; `Regular` with a
general topological parameter in place of time. -/
private def Nice (f : P → E → E) (p : P) (x : E) : Prop :=
  (∀ᶠ z in 𝓝 (p, x), ContinuousAt (uncurry f) z) ∧ ∃ c, Lip c f p x

section
omit [NormedSpace ℝ E]
variable {f : P → E → E} {x : E}

private theorem Nice.eventually (h : Nice f p x) :
    ∀ᶠ z in 𝓝 (p, x), Nice f z.1 z.2 := by
  obtain ⟨hc, c, hl⟩ := h
  filter_upwards [hc.eventually_nhds,
    (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_snd)).eventually
      (Eventually.eventually_nhds hl)] with z h g
  exact ⟨h, c, g⟩

private theorem Nice.param {Q : Type*} [TopologicalSpace Q] {g : Q → P} {q : Q}
    (h : Nice f (g q) x) (hg : Continuous g) :
    Nice (fun z => f (g z)) q x := by
  obtain ⟨hc, c, hl⟩ := h
  refine ⟨?_, c, (hg.continuousAt.tendsto.prodMap_nhds tendsto_id).eventually hl⟩
  filter_upwards [(hg.continuousAt.tendsto.prodMap_nhds tendsto_id).eventually hc] with z h
  exact h.tendsto.comp (hg.continuousAt.tendsto.prodMap_nhds tendsto_id)
end

private theorem nice_of_joint {f : P → E → E} {x : E} (h : Joint 1 f p x) :
    Nice f p x :=
  ⟨joint_zero_iff.mp (h.of_le bot_le), ⟨_, h.lip (lt_add_one _)⟩⟩

private theorem Nice.smul_lip {f : P → E → E} {x : E} (h : Nice f p x)
    {d : P → ℝ} (hd : ContinuousAt d p) :
    ∃ c, Lip c (fun q z => d q • f q z) p x := by
  obtain ⟨_, L, hL⟩ := h
  refine ⟨(‖d p‖+1) * L, ?_⟩
  filter_upwards [hL, (hd.norm.comp continuousAt_fst).eventually
    (ge_mem_nhds (lt_add_one _))] with q h g
  rw [dist_smul₀, mul_assoc]
  exact mul_le_mul g h dist_nonneg (by positivity)
end

-- end internal

theorem regular_of_joint {k : ℕ∞} {t : ℝ} {x : E} {v : ℝ → E → E}
    (h : Joint k v t x) (hk : 1 ≤ k) : Regular v t x := /-impl-/ by
  exact nice_of_joint (h.of_le hk)

section
variable {v : ℝ → E → E} {s t u : ℝ} {x : E}
  {y z : ℝ → E} {I J : Set ℝ}

omit [NormedSpace ℝ E] in
theorem Regular.eventually (h : Regular v t x) :
    ∀ᶠ q : ℝ × E in 𝓝 (t, x), Regular v q.1 q.2 := /-impl-/ by
  exact Nice.eventually h

omit [NormedSpace ℝ E] in
theorem Regular.continuousAt (h : Regular v t x) :
    ContinuousAt (uncurry v) (t, x) :=
  h.1.self_of_nhds

theorem regular_of_contDiffAt {k : WithTop ℕ∞}
    (h : ContDiffAt ℝ k (uncurry v) (t, x)) (hk : k ≠ 0) :
    Regular v t x := /-impl-/ by
  refine nice_of_joint (joint_of_contDiffAt (h.of_le ?_))
  exact ENat.one_le_iff_ne_zero_withTop.mpr hk

/-! ### Uniqueness -/

/-- Induction on an interval: propagate membership in a closed set. -/
theorem propagate_closed {X : Type*} [TopologicalSpace X] {f : ℝ → X} {C : Set X}
    (hI : OrdConnected I) (hf : ContinuousOn f I) (hc : IsClosed C)
    (hs : s ∈ I) (hx : f s ∈ C)
    (step : ∀ a ∈ I, f a ∈ C → ∀ᶠ b in 𝓝[I] a, f b ∈ C) :
    MapsTo f I C := /-impl-/ by
  intro t ht
  refine (hI.isPreconnected.induction₂ (fun a b => (f a ∈ C ↔ f b ∈ C)) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hs ht).mp hx
  intro a ha
  by_cases h : f a ∈ C
  · exact (step a ha h).mono fun _ => iff_of_true h
  · filter_upwards [(hf a ha).eventually (hc.isOpen_compl.mem_nhds h)] with b hb
    exact iff_of_false h hb

theorem eventually_segment {P : ℝ → Prop} (hI : OrdConnected I)
    (hx : s ∈ I) (h : ∀ᶠ x in 𝓝[I] s, P x) :
    ∀ᶠ t in 𝓝[I] s, ∀ x ∈ uIcc s t, P x := /-impl-/ by
  obtain ⟨ε, hε, h⟩ := mem_nhdsWithin_iff.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s hε),
    self_mem_nhdsWithin] with t ht ht' x hxt
  exact h ⟨(convex_ball s ε).ordConnected.uIcc_subset (mem_ball_self hε) ht hxt,
    hI.uIcc_subset hx ht' hxt⟩

theorem Sol.mono (h : Sol v y I) (hJI : J ⊆ I) : Sol v y J :=
  fun t ht => ⟨(h t (hJI ht)).1, (h t (hJI ht)).2.mono hJI⟩

theorem Sol.congr (h : Sol v y I) (hyz : EqOn y z I) : Sol v z I := by
  intro r hr
  rw [← hyz hr]
  exact ⟨(h r hr).1, (h r hr).2.congr (fun a ha => (hyz ha).symm) (hyz hr).symm⟩

theorem Sol.continuousOn (h : Sol v y I) : ContinuousOn y I :=
  fun r hr => (h r hr).2.continuousWithinAt

/-- Uniqueness even without a regularity assumption on the second solution. -/
theorem Sol.unique' (h : Sol v y I)
    (hz : ∀ r ∈ I, HasDerivWithinAt z (v r (z r)) I r) (hI : OrdConnected I)
    (hs : s ∈ I) (hys : y s = z s) : EqOn y z I := /-impl-/ by
  have cz : ContinuousOn z I := fun r hr => (hz r hr).continuousWithinAt
  refine propagate_closed hI (h.continuousOn.prodMk cz) isClosed_diagonal hs hys ?_
  intro a ha e
  change y a = z a at e
  obtain ⟨L, hL⟩ := (h a ha).1.2
  -- Work on a short segment where we have a Lipschitz bound.
  have hl : ∀ᶠ u in 𝓝[I] a, |L| * ‖u - a‖ < 1 ∧
      ‖v u (y u) - v u (z u)‖ ≤ |L| * ‖y u - z u‖ := by
    have ht : Tendsto z (𝓝[I] a) (𝓝 (y a)) := by rw [e]; exact cz a ha
    have hu : Tendsto (fun b => (b, y b, z b)) (𝓝[I] a) (𝓝 (a, y a, y a)) :=
      continuousWithinAt_id.tendsto.prodMk_nhds ((h.continuousOn a ha).tendsto.prodMk_nhds ht)
    have hd : ContinuousAt (fun u => |L| * ‖u - a‖) a := by fun_prop
    filter_upwards [hd.continuousWithinAt.eventually (gt_mem_nhds (show _ < 1 by simp)),
      hu.eventually hL]
      with u hu hL
    refine ⟨hu, ?_⟩
    simpa [dist_eq_norm_sub] using hL.trans (mul_le_mul_of_nonneg_right (le_abs_self L) dist_nonneg)
  filter_upwards [eventually_segment hI ha hl, self_mem_nhdsWithin] with b hl hb
  -- The maximum separation can't be positive (MVT).
  change y b = z b
  by_contra hne
  have hs := hI.uIcc_subset ha hb
  obtain ⟨u, hu, hm⟩ := isCompact_uIcc.exists_isMaxOn ⟨_, left_mem_uIcc⟩
    ((h.continuousOn.sub cz).norm.mono hs)
  have hp : 0 < ‖y u - z u‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (hm right_mem_uIcc)
  have hd (r : ℝ) (hr : r ∈ uIcc a b) :
      HasDerivWithinAt (fun x => y x - z x) (v r (y r) - v r (z r)) (uIcc a b) r :=
    ((h r (hs hr)).2.sub (hz r (hs hr))).mono hs
  have hc := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun r hr => (hl r hr).2.trans (mul_le_mul_of_nonneg_left (hm hr) (abs_nonneg _)))
    left_mem_uIcc hu
  rw [e, sub_self, sub_zero, mul_right_comm] at hc
  exact (mul_lt_of_lt_one_left hp (hl _ hu).1).not_ge hc

theorem Sol.unique (h : Sol v y I) (hz : Sol v z I) (hI : OrdConnected I)
    (hs : s ∈ I) (hys : y s = z s) : EqOn y z I :=
  h.unique' (fun r hr => (hz r hr).2) hI hs hys

/-! ### Groupoid law -/

theorem Regular.flows (h : Regular v s x) : Flows v s s x := /-impl-/ by
  refine ⟨fun _ => x, ?_, rfl⟩
  rw [uIcc_self]
  rintro _ rfl
  exact ⟨h, by simp [hasDerivWithinAt_iff_tendsto_slope]⟩

theorem Flows.start (h : Flows v s t x) : Regular v s x := by
  obtain ⟨y, hy, rfl⟩ := h
  exact (hy s left_mem_uIcc).1

theorem Flows.mono (h : Flows v s t x) (hu : u ∈ uIcc s t) : Flows v s u x := by
  obtain ⟨y, hy, rfl⟩ := h
  exact ⟨y, hy.mono (uIcc_subset_uIcc_left hu), rfl⟩

@[simp] theorem flow_self : flow v s s x = x := by
  unfold flow
  split
  · rename_i h; exact h.choose_spec.2
  · rfl

theorem Sol.flows (h : Sol v y (uIcc s t)) : Flows v s t (y s) :=
  ⟨y, h, rfl⟩

theorem Sol.flow_eq (h : Sol v y (uIcc s t)) : flow v s t (y s) = y t := by
  rw [flow, dite_eq_left h.flows]
  obtain ⟨hy, hys⟩ := h.flows.choose_spec
  exact hy.unique h ordConnected_uIcc left_mem_uIcc hys right_mem_uIcc

theorem Flows.sol (h : Flows v s t x) :
    Sol v (fun r => flow v s r x) (uIcc s t) := by
  obtain ⟨y, hy, rfl⟩ := h
  exact hy.congr fun a ha => (hy.mono (uIcc_subset_uIcc_left ha)).flow_eq.symm

theorem Flows.regular (h : Flows v s t x) : Regular v t (flow v s t x) :=
  (h.sol t right_mem_uIcc).1

theorem Flows.flow_of_sol (h : Flows v s t x)
    (hz : ∀ r ∈ uIcc s t, HasDerivWithinAt z (v r (z r)) (uIcc s t) r)
    (hs : z s = x) :
    flow v s t x = z t :=
  h.sol.unique' hz ordConnected_Icc left_mem_uIcc (flow_self.trans hs.symm) right_mem_uIcc

theorem flow_zero (h : ∀ r ∈ uIcc s t, v r 0 = 0) :
    flow v s t 0 = 0 := /-impl-/ by
  by_cases hv : Flows v s t 0
  · refine hv.flow_of_sol (z := fun _ => 0) (fun r hr => ?_) rfl
    rw [h r hr]
    exact hasDerivWithinAt_const _ _ _
  · rw [flow, dite_eq_right hv]

theorem Flows.symm (h : Flows v s t x) : Flows v t s (flow v s t x) := by
  have h' := h.sol
  rw [uIcc_comm] at h'
  exact h'.flows

theorem Flows.flow_symm (h : Flows v s t x) : flow v t s (flow v s t x) = x := by
  have h' := h.sol
  rw [uIcc_comm] at h'
  exact h'.flow_eq.trans flow_self

-- begin internal

private theorem Sol.deriv (h : Sol v y I) (hi : IsClosed I) (a : ℝ) :
    HasDerivWithinAt y (v a (y a)) I a := by
  by_cases ha : a ∈ I
  · exact (h _ ha).2
  refine HasFDerivWithinAt.of_not_accPt fun hp => ha ?_
  exact hi.closure_eq ▸ mem_closure_iff_clusterPt.mpr hp.clusterPt

private theorem Flows.cross (h : Flows v t s x) (g : Flows v t u x) :
    Sol v (fun r => flow v t r x) (uIcc s u) := by
  refine Sol.mono ?_ (uIcc_subset_uIcc_union_uIcc (b := t))
  rw [uIcc_comm s]
  intro r hr
  exact ⟨hr.elim (fun e => (h.mono e).regular) (fun e => (g.mono e).regular),
    (h.sol.deriv isClosed_Icc r).union (g.sol.deriv isClosed_Icc r)⟩

-- end internal

theorem Flows.trans (h : Flows v s t x) (g : Flows v t u (flow v s t x)) :
    Flows v s u x := /-impl-/ by
  simpa only [h.flow_symm] using (h.symm.cross g).flows

theorem Flows.flow_trans (h : Flows v s t x) (g : Flows v t u (flow v s t x)) :
    flow v t u (flow v s t x) = flow v s u x := /-impl-/ by
  simpa only [h.flow_symm] using (h.symm.cross g).flow_eq.symm

theorem Flows.change (h : Flows v s t x) (g : Flows v s u x) :
    Flows v t u (flow v s t x) :=
  h.symm.trans (by rwa [h.flow_symm])

theorem Flows.flow_change (h : Flows v s t x) (g : Flows v s u x) :
    flow v t u (flow v s t x) = flow v s u x :=
  h.flow_trans (h.change g)

theorem ordConnected_flows : OrdConnected {t | Flows v s t x} := /-impl-/ by
  exact ordConnected_of_uIcc_subset_left fun _ ha _ => Flows.mono ha

/-! ### Changes of time origin -/

omit [NormedSpace ℝ E] in
theorem Regular.shift {w : ℝ → E → E} {c : ℝ} (hc : ∀ t, w (t + c) = v t)
    (h : Regular v t x) : Regular w (t + c) x := /-impl-/ by
  have hw : w = fun r => v (r - c) := funext fun r => by simpa using hc (r - c)
  rw [hw]
  have h' : Nice v ((t + c) - c) x := by rw [add_sub_cancel_right]; exact h
  exact Nice.param (f := v) (g := fun r => r - c) h' (by fun_prop)

theorem Flows.shift {w : ℝ → E → E} {c : ℝ} (hc : ∀ t, w (t + c) = v t)
    (h : Flows v s t x) :
    Flows w (s + c) (t + c) x ∧ flow w (s + c) (t + c) x = flow v s t x := /-impl-/ by
  let f (r : ℝ) := flow v s (r - c) x
  have hm : MapsTo (fun r => r - c) (uIcc (s + c) (t + c)) (uIcc s t) := by
    have : Monotone (fun r => r - c) := fun _ _ h => sub_le_sub_right h c
    simpa using this.mapsTo_uIcc (a := s + c) (b := t + c)
  have hs : Sol w f (uIcc (s + c) (t + c)) := by
    intro r hr
    obtain ⟨hv, hd⟩ := h.sol _ (hm hr)
    constructor
    · simpa using hv.shift hc
    · rw [← hc, sub_add_cancel] at hd
      exact (hd.scomp (h := fun r => r - c) r
        ((hasDerivAt_id' r).sub_const c).hasDerivWithinAt hm).congr_deriv (one_smul _ _)
  simpa [f] using And.intro hs.flows hs.flow_eq

theorem flows_shift {w : ℝ → E → E} {c : ℝ} (hc : ∀ t, w (t + c) = v t) :
    Flows w (s + c) (t + c) x ↔ Flows v s t x := /-impl-/ by
  refine ⟨fun h => ?_, fun h => (h.shift hc).1⟩
  have h' (r) : v (r + -c) = w r := by simpa using (hc (r + -c)).symm
  simpa using (h.shift h').1

theorem flow_shift {w : ℝ → E → E} {c : ℝ} (hc : ∀ t, w (t + c) = v t) :
    flow w (s + c) (t + c) = flow v s t := /-impl-/ by
  funext x
  by_cases h : Flows v s t x
  · exact (h.shift hc).2
  · rw [flow, dite_eq_right ((flows_shift hc).not.mpr h), flow, dite_eq_right h]

end

-- begin internal

/-! ### Volterra

Work on the Banach space of continuous paths on a fixed unit interval.
The Picard map is as regular as the field by the superposition lemma;
in the merely continuous case the field needs to be locally Lipschitz
in the state. Conjugation by a fixed exponential turns Picard near
an existing solution into a contraction. Now solve with parameters
using the implicit function theorem (or plain contraction).
-/

section
open MeasureTheory
variable {P A : Type*} [TopologicalSpace P] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {p : P} {a : A} {k : ℕ∞}

/-! #### Weighted Picard -/

attribute [local instance] compact_uIcc
local notation "I" => (uIcc (0 : ℝ) 1)
open Real (exp)

private def weight (c : ℝ) : C(I, E) →L[ℝ] C(I, E) where
  toFun y := ⟨fun t => exp (c * t) • y t, by fun_prop⟩
  map_add' _ _ := ContinuousMap.ext fun _ => smul_add ..
  map_smul' _ _ := ContinuousMap.ext fun _ => smul_comm ..
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : C(I, E) × I => exp (c * q.2) • q.1 q.2)
    fun_prop

private theorem weight_apply (c : ℝ) (y : C(I, E)) (t : I) :
    weight c y t = exp (c * t) • y t := rfl

private theorem cancel (c d : ℝ) (h : c + d = 0) (y : C(I, E)) :
    weight c (weight d y) = y := by
  refine ContinuousMap.ext fun t => ?_
  rw [weight_apply, weight_apply, smul_smul, ← Real.exp_add, ← add_mul, h,
    zero_mul, Real.exp_zero, one_smul]

section

variable [CompleteSpace E]

/-- Primitive gains a factor in the weighted norm. -/
private theorem weight_prim {y : C(I, E)} {b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ t, ‖y t‖ ≤ c * (exp (2 * c * t) * b)) :
    ‖weight (-(2 * c)) (prim 0 1 y)‖ ≤ 1 / 2 * b := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  have ht : 0 ≤ (t : ℝ) := ((uIcc_of_le zero_le_one).subset t.property).1
  rw [weight_apply, prim_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  have hi : IntervalIntegrable (fun r => c * (exp (2 * c * r) * b)) volume 0 t :=
    (by fun_prop : Continuous _).intervalIntegrable ..
  refine (intervalIntegral.norm_integral_le_of_norm_le ht
    (Eventually.of_forall fun r hr => ?_) hi).trans ?_
  · have hr : r ∈ I := uIcc_subset_uIcc_left t.property
      (Icc_subset_uIcc ⟨hr.1.le, hr.2⟩)
    simpa only [clamp_mem hr] using h (clamp 0 1 r)
  · have hd (r : ℝ) (_ : r ∈ uIcc 0 (t : ℝ)) :
        HasDerivAt (fun x => exp (2 * c * x) * (1 / 2 * b)) (c * (exp (2 * c * r) * b)) r := by
      convert! ((hasDerivAt_id' r).const_mul (2 * c)).exp.mul_const (1 / 2 * b) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    exact sub_le_self _ (by positivity)

/-- Solve near one existing fixed point; dependence on both continuous
parameters P and differentiable ones A. V is the RHS of Picard in
derivative form; the Lipschitz bound is pointwise along paths.
R and L insert/remove an exponential weight so the conjugated fixed
point problem is locally contractive on a full unit interval. -/
private theorem picard [CompleteSpace A]
    {V : P → A × C(I, E) → C(I, E)} {x : P → A → C(I, E)} {y : C(I, E)}
    {c : ℝ} (hc : 0 < c)
    (hv : Joint k V p (a, y))
    (hx : Joint k x p a)
    (hl : ∀ᶠ q in 𝓝 ((p, a), y, y), ∀ t,
      dist (V q.1.1 (q.1.2, q.2.1) t) (V q.1.1 (q.1.2, q.2.2) t) ≤
        c * dist (q.2.1 t) (q.2.2 t))
    (hy : x p a + prim 0 1 (V p (a, y)) = y) :
    ∃ g : P → A → C(I, E), Joint k g p a ∧ g p a = y ∧
      ∀ᶠ q in 𝓝 (p, a), x q.1 q.2 + prim 0 1 (V q.1 (q.2, g q.1 q.2)) = g q.1 q.2 := by
  let R : C(I, E) →L[ℝ] C(I, E) := weight (2 * c)
  let L : C(I, E) →L[ℝ] C(I, E) := weight (-(2 * c))
  have e : R (L y) = y := cancel _ _ (add_neg_cancel _) y
  let f (q : P) (z : A × C(I, E)) := L (x q z.1 + prim 0 1 (V q (z.1, R z.2)))
  have hj : Joint k f p (a, L y) := by
    refine ((hx.comp joint_id.fst).add ?_).post' L.contDiff
    rw [← e] at hv
    exact (hv.comp (joint_id.fst.prodMk (joint_id.snd.post' R.contDiff))).post'
      (prim (E := E) 0 1).contDiff
  have hlip : Lip (1 / 2) (fun q : P × A => fun z => f q.1 (q.2, z)) (p, a) (L y) := by
    have hr : Tendsto R (𝓝 (L y)) (𝓝 y) := by
      simpa only [e] using R.continuous.continuousAt.tendsto (x := L y)
    filter_upwards [(tendsto_id.prodMap_nhds (hr.prodMap_nhds hr)).eventually hl] with q h
    dsimp only [f]
    rw [dist_eq_norm_sub, ← map_sub, add_sub_add_left_eq_sub, ← map_sub]
    apply weight_prim dist_nonneg
    intro t
    rw [ContinuousMap.sub_apply, ← dist_eq_norm_sub]
    refine (h t).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    change dist (R q.2.1 t) (R q.2.2 t) ≤ _
    simp only [R, weight_apply, dist_eq_norm_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left ((q.2.1 - q.2.2).norm_coe_le_norm t) (Real.exp_pos _).le
  obtain ⟨g, hg, h0, he⟩ := fixed hj (by simp only [f, e, hy]) hlip
  refine ⟨_, hg.post' R.contDiff, ?_, he.mono fun q h => ?_⟩
  · rw [h0, e]
  exact (cancel _ _ (add_neg_cancel (2 * c)) _).symm.trans (congrArg R h)

end

/-! #### Rescaling to the unit interval -/

private def line (s t r : ℝ) : ℝ := (1 - r) * s + r * t

private theorem image_line (s t : ℝ) : line s t '' I = uIcc s t := by
  rw [uIcc_of_le zero_le_one, ← segment_eq_uIcc, segment_eq_image]
  rfl

private theorem line_mem (s t : ℝ) {r : ℝ} (hr : r ∈ I) : line s t r ∈ uIcc s t :=
  image_line s t ▸ mem_image_of_mem _ hr

private theorem continuous_line {s t : P → ℝ} (hs : Continuous s) (ht : Continuous t) :
    Continuous (fun q : P × I => line (s q.1) (t q.1) q.2) := by
  unfold line
  apply Continuous.add <;> fun_prop

private theorem deriv_line (s t r : ℝ) : HasDerivAt (line s t) (t - s) r := by
  convert! (((hasDerivAt_id' r).const_sub 1).mul_const s).add ((hasDerivAt_id' r).mul_const t)
    using 1
  ring

variable [CompleteSpace E]
section
variable {v : ℝ → E → E} {s t : ℝ} {z : ℝ → E} {y g : C(I, E)}

private theorem sol_prim (hz : Sol v z (uIcc s t))
    (hy : ∀ r, y r = z (line s t r))
    (hg : ∀ r, g r = (t - s) • v (line s t r) (y r)) :
    ContinuousMap.const I (z s) + prim 0 1 g = y := by
  have hd (r : ℝ) (hr : r ∈ I) :
      HasDerivWithinAt (z ∘ line s t) (g (clamp 0 1 r)) I r := by
    rw [hg, hy, clamp_mem hr]
    exact (hz _ (line_mem s t hr)).2.scomp r (deriv_line ..).hasDerivWithinAt
      (fun _ => line_mem s t)
  apply ContinuousMap.ext
  intro r
  rw [hy, ContinuousMap.add_apply, ContinuousMap.const_apply, prim_apply]
  have hs : uIcc 0 (r : ℝ) ⊆ I := uIcc_subset_uIcc_left r.property
  rw [ftc_uIcc (f' := fun u => g (clamp 0 1 u)) (fun u hu => (hd u (hs hu)).mono hs)
    ((g.continuous.comp continuous_clamp).intervalIntegrable ..)]
  simp [line]

private theorem prim_sol {x : E} (hy : ContinuousMap.const I x + prim 0 1 g = y)
    (hg : ∀ r, g r = (t - s) • v (line s t r) (y r))
    (hv : ∀ r : I, Regular v (line s t r) (y r)) :
    Flows v s t x ∧ flow v s t x = y ⟨1, right_mem_uIcc⟩ := by
  rcases eq_or_ne t s with rfl | h
  · have : g = 0 := ContinuousMap.ext fun r => by rw [hg]; simp
    rw [this, map_zero, add_zero] at hy
    subst y
    refine ⟨Regular.flows ?_, flow_self⟩
    simpa [line] using hv ⟨1, right_mem_uIcc⟩
  let f (r : ℝ) := x + ∫ u in 0..r, g (clamp 0 1 u)
  have eq (r : I) : f r = y r := ContinuousMap.ext_iff.mp hy r
  let j (r : ℝ) := (r - s) / (t - s)
  have h0 : t - s ≠ 0 := sub_ne_zero.mpr h
  have hz : Sol v (f ∘ j) (uIcc s t) := by
    intro r hr
    rw [← image_line] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    have he : j (line s t u) = u := by
      apply (div_eq_iff h0).mpr
      unfold line
      ring
    have hderiv : HasDerivAt (f ∘ j)
        ((t - s)⁻¹ • g (clamp 0 1 u)) (line s t u) := by
      have hj : HasDerivAt j (t - s)⁻¹ (line s t u) := by
        simpa [one_div] using (((hasDerivAt_id' (line s t u)).sub_const s).div_const (t - s))
      exact HasDerivAt.scomp _ (by rw [he]; exact (prim_deriv g u).const_add x) hj
    have hu' : y (clamp 0 1 u) = (f ∘ j) (line s t u) := by
      rw [← eq, clamp_mem hu, Function.comp_apply, he]
    rw [hg, hu', clamp_mem hu, inv_smul_smul₀ h0] at hderiv
    exact ⟨by simpa only [hu', clamp_mem hu] using hv (clamp 0 1 u),
      hderiv.hasDerivWithinAt⟩
  have hs : (f ∘ j) s = x := by simp [j, f]
  rw [← hs, hz.flow_eq]
  refine ⟨hz.flows, ?_⟩
  simpa [j, h0] using eq ⟨1, right_mem_uIcc⟩
end

/-! #### Putting it together -/

private theorem uniform_all {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {R : ℝ → P → K → Prop}
    (hm : ∀ c d, c ≤ d → ∀ q t, R c q t → R d q t)
    (h : ∀ t, ∃ c, ∀ᶠ q in 𝓝 (p, t), R c q.1 q.2) :
    ∃ c, 0 < c ∧ ∀ᶠ q in 𝓝 p, ∀ t, R c q t := by
  -- Regard the constant as a variable filtered at +∞.
  have h' : ∀ᶠ z in (atTop ×ˢ 𝓝 p) ×ˢ 𝓝ˢ univ, R z.1.1 z.1.2 z.2 := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro t _
    obtain ⟨c, hc⟩ := h t
    have hd : Tendsto (fun z => (z.1.2, z.2)) (((atTop : Filter ℝ) ×ˢ 𝓝 p) ×ˢ 𝓝 t)
        (𝓝 (p, t)) := tendsto_fst.snd.prodMk_nhds tendsto_snd
    filter_upwards [hd.eventually hc, tendsto_fst.fst.eventually (eventually_ge_atTop c)]
      with _ hr h using hm _ _ h _ _ hr
  rw [nhdsSet_univ] at h'
  exact ((eventually_gt_atTop 0).and (h'.curry.curry.mono fun _ h =>
    h.mono fun _ g => eventually_top.mp g)).exists

omit [CompleteSpace E] in
/-- Promote a regular velocity to the path-space map V used in Picard:
pair up parameter and path, use superposition, then extract a uniform
Lipschitz constant by compactness. -/
private theorem path_super {v : (P × A) × I → E → E} {y : C(I, E)}
    (hv : ∀ r, Joint k (fun q : P × I => fun z : A × E =>
      v ((q.1, z.1), q.2) z.2) (p, r) (a, y r))
    (hl : ∀ r, ∃ c, Lip c v ((p, a), r) (y r)) :
    ∃ V : P → A × C(I, E) → C(I, E), Joint k V p (a, y) ∧
      (∀ᶠ q in 𝓝 (p, a, y), ∀ t, V q.1 q.2 t = v ((q.1, q.2.1), t) (q.2.2 t)) ∧
      ∃ c, 0 < c ∧ ∀ᶠ q in 𝓝 ((p, a), y, y), ∀ t,
        dist (V q.1.1 (q.1.2, q.2.1) t) (V q.1.1 (q.1.2, q.2.2) t) ≤
          c * dist (q.2.1 t) (q.2.2 t) := by
  let pair : A × C(I, E) →L[ℝ] C(I, A × E) :=
    { toFun := fun z => ⟨fun r => (z.1, z.2 r), by fun_prop⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by
        apply ContinuousMap.continuous_of_continuous_uncurry
        change Continuous fun z : (A × C(I, E)) × I => (z.1.1, z.1.2 z.2)
        fun_prop }
  obtain ⟨F, hF, e⟩ := joint_superposition (x := pair (a, y)) hv
  let V := fun q z => F q (pair z)
  have hv : ∀ᶠ q in 𝓝 (p, a, y), ∀ t, V q.1 q.2 t = v ((q.1, q.2.1), t) (q.2.2 t) :=
    (tendsto_id.prodMap_nhds pair.continuous.continuousAt.tendsto).eventually e
  refine ⟨V, hF.comp (joint_const_param pair.contDiff.contDiffAt), hv, ?_⟩
  apply uniform_all
  · exact fun _ _ h _ _ he => he.trans (mul_le_mul_of_nonneg_right h dist_nonneg)
  intro t
  obtain ⟨c, h⟩ := hl t
  refine ⟨c, ?_⟩
  -- Perturb parameters and both paths; evaluate the paths at
  -- a (perturbed) time in order to apply h.
  let pts (q : ((P × A) × C(I, E) × C(I, E)) × I) :=
    ((q.1.1, q.2), q.1.2.1 q.2, q.1.2.2 q.2)
  have hc : Continuous pts := by unfold pts; fun_prop
  have he : ContinuousAt (fun q => (q.1.1, q.1.2, q.2)) ((p, a), y) := by fun_prop
  have hex := he.eventually hv
  filter_upwards [
    (continuousAt_fst.fst.prodMk continuousAt_fst.snd.fst).eventually hex,
    (continuousAt_fst.fst.prodMk continuousAt_fst.snd.snd).eventually hex,
    hc.continuousAt.eventually h] with q e f h
  rw [e, f]
  exact h

/-- Master existence and smooth dependence. Parameters in P are for
continuous dependence, A for differentiable dependence. Vary both
endpoints and the initial state around an existing trajectory. Use
`line` to affine-rescale each varying time interval to [0,1], trading
off variation in endpoints for dependence in the RHS on parameters.

The hypotheses here are tailored to allow options for which variables
are to have differentiable dependence. We need hn (uniform Lipschitz,
for the original field) and hv (C^k along the rescaled path). -/
private theorem endpoint [CompleteSpace A]
    {v : P × A → ℝ → E → E}
    {s t : P × A → ℝ} {x : P → A → E}
    (hs : Continuous s) (ht : Continuous t)
    (hd : Joint k (fun q b => t (q, b) - s (q, b)) p a)
    (hx : Joint k x p a)
    (hf : Flows (v (p, a)) (s (p, a)) (t (p, a)) (x p a))
    (hn : ∀ r ∈ uIcc (s (p, a)) (t (p, a)), Nice (uncurry v) ((p, a), r)
      (flow (v (p, a)) (s (p, a)) r (x p a)))
    (hv : ∀ r : I, Joint k
      (fun q : P × I => fun w : A × E =>
        v (q.1, w.1) (line (s (q.1, w.1)) (t (q.1, w.1)) q.2) w.2)
      (p, r) (a, flow (v (p, a)) (s (p, a)) (line (s (p, a)) (t (p, a)) r) (x p a))) :
    Joint k (fun q b => flow (v (q, b)) (s (q, b)) (t (q, b)) (x q b)) p a ∧
    (∀ᶠ q in 𝓝 (p, a), Flows (v q) (s q) (t q) (x q.1 q.2)) := by
  -- Rescale.
  let z r := flow (v (p, a)) (s (p, a)) r (x p a)
  have hz : Sol (v (p, a)) z _ := hf.sol
  let ρ (q : (P × A) × I) := line (s q.1) (t q.1) q.2
  have hρ : Continuous ρ := continuous_line hs ht
  let y : C(I, E) :=
    ⟨fun r => z (ρ ((p, a), r)), hz.continuousOn.comp_continuous
      (hρ.comp (continuous_const.prodMk continuous_id)) (fun r => line_mem _ _ r.property)⟩
  let w (q : (P × A) × I) (u : E) := (t q.1 - s q.1) • v q.1 (ρ q) u
  have hw (r : I) :
      Joint k (fun q : P × I => fun z : A × E => w ((q.1, z.1), q.2) z.2)
        (p, r) (a, y r) :=
    ((hd.param' (q := (p, r)) continuous_fst).comp joint_id.fst).smul (hv r)
  have hwl (r : I) : ∃ c, Lip c w ((p, a), r) (y r) :=
    ((hn _ (line_mem _ _ r.property)).param (f := uncurry v) (q := ((p, a), r))
      (continuous_fst.prodMk hρ)).smul_lip ((ht.sub hs).comp continuous_fst).continuousAt
  -- Picard argument.
  obtain ⟨V, hV, hVe, c, hc, hL⟩ := path_super hw hwl
  let Cx : E →L[ℝ] C(I, E) := ContinuousLinearMap.const ℝ _
  have hy : Cx (x p a) + prim 0 1 (V p (a, y)) = y := by
    have h0 : z (s (p, a)) = x p a := flow_self
    rw [← h0]
    exact sol_prim hz (fun _ => rfl) hVe.self_of_nhds
  obtain ⟨g, hg, hgy, hge⟩ := picard hc hV (hx.post' Cx.contDiff) hL hy
  -- Check regularity along the resulting paths.
  have ht : Tendsto (uncurry g) (𝓝 (p, a)) (𝓝 y) := by rw [← hgy]; exact hg.continuousAt
  have hr : ∀ᶠ q in 𝓝 (p, a), ∀ r ∈ univ,
      Regular (v q) (ρ (q, r)) (g q.1 q.2 r) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro r _
    have hev : Tendsto (fun q => uncurry g q.1 q.2) (𝓝 ((p, a), r)) (𝓝 (y r)) :=
      (ht.comp continuousAt_fst.tendsto).eval continuousAt_snd.tendsto
    have he := ((continuousAt_fst.prodMk hρ.continuousAt).tendsto.prodMk_nhds hev).eventually
      (hn _ (line_mem _ _ r.property)).eventually
    exact he.mono fun q h => Nice.param (q := ρ q) (g := fun x => (q.1, x))
      (f := uncurry v) h (continuous_const.prodMk continuous_id)
  -- Hence read off flow as evaluation at time 1.
  let π : C(I, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ ⟨1, right_mem_uIcc⟩
  suffices h : ∀ᶠ q in 𝓝 (p, a), Flows (v q) (s q) (t q) (x q.1 q.2) ∧
      flow (v q) (s q) (t q) (x q.1 q.2) = π (g q.1 q.2) from
    ⟨(hg.post' π.contDiff).congr (h.mono fun _ => And.right), h.mono fun _ => And.left⟩
  filter_upwards [hge, hr,
    (continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds ht)).eventually hVe]
    with q he h hV
  exact prim_sol he hV (fun r => h r (mem_univ r))

end

-- end internal

/-! ### Openness and continuity -/

variable {v : ℝ → E → E} {s t : ℝ} {x : E} [CompleteSpace E]

-- begin internal

private theorem Flows.core {k : ℕ∞} (h : Flows v s t x)
    (hv : ∀ r ∈ uIcc s t, Joint k v r (flow v s r x)) :
    Joint k (fun q : ℝ × ℝ => flow v q.1 q.2) (s, t) x ∧
    ∀ᶠ q in 𝓝 ((s, t), x), Flows v q.1.1 q.1.2 q.2 := by
  refine endpoint (p := (s, t)) (a := x) (v := fun _ => v)
    (s := fun q => q.1.1) (t := fun q => q.1.2) (x := fun _ x => x)
    continuous_fst.fst continuous_fst.snd
    (joint_const_space' (continuous_snd.sub continuous_fst)) joint_id h
    (fun r hr => Nice.param (f := v) (g := Prod.snd) (h.mono hr).regular continuous_snd) ?_
  intro r
  have g := (hv _ (line_mem s t r.property)).param'
    (q := ((s, t), r)) (continuous_line continuous_fst continuous_snd)
  exact g.comp (x := (x, flow v s (line s t r) x)) joint_id.snd

private theorem Flows.open_cont (h : Flows v s t x) :
    (∀ᶠ q in 𝓝 (s, t, x), Flows v q.1 q.2.1 q.2.2) ∧
    ContinuousAt (fun q => flow v q.1 q.2.1 q.2.2) (s, t, x) := by
  obtain ⟨j, e⟩ := h.core fun r hr => joint_zero_iff.mpr (h.mono hr).regular.1
  have hc : ContinuousAt (fun q => ((q.1, q.2.1), q.2.2)) (s, t, x) := by fun_prop
  have hj := j.continuousAt.tendsto.comp hc
  exact ⟨hc.eventually e, hj⟩

-- end internal

theorem Flows.eventually (h : Flows v s t x) :
    ∀ᶠ q in 𝓝 (s, t, x), Flows v q.1 q.2.1 q.2.2 := /-impl-/ by
  exact h.open_cont.1

theorem Flows.continuousAt (h : Flows v s t x) :
    ContinuousAt (fun q : ℝ × ℝ × E => flow v q.1 q.2.1 q.2.2) (s, t, x) := /-impl-/ by
  exact h.open_cont.2

theorem isOpen_flows : IsOpen {t | Flows v s t x} := by
  refine isOpen_iff_mem_nhds.mpr fun t h => ?_
  exact (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).eventually
    (Flows.eventually h)

theorem Flows.hasDerivAt (h : Flows v s t x) :
    HasDerivAt (fun u => flow v s u x) (v t (flow v s t x)) t := /-impl-/ by
  have he : ∀ᶠ r in 𝓝 t, Flows v s r x := isOpen_flows.mem_nhds h
  obtain ⟨a, ha, ga⟩ := (frequently_lt_nhds t |>.and_eventually he).exists
  obtain ⟨b, hb, gb⟩ := (frequently_gt_nhds t |>.and_eventually he).exists
  have hu : uIcc a b ∈ 𝓝 t := mem_of_superset (Icc_mem_nhds ha hb) Icc_subset_uIcc
  exact (ga.cross gb _ (mem_of_mem_nhds hu)).2.hasDerivAt hu

theorem sol_flow : Sol v (fun u => flow v s u x) {t | Flows v s t x} :=
  fun _ h => ⟨Flows.regular h, (Flows.hasDerivAt h).hasDerivWithinAt⟩

/-! ### Continuation -/

/-- No finite-time breakdown at any regular cluster point. -/
theorem flows_of_frequently {z : E} (hz : Regular v t z)
    (h : ∃ᶠ q in 𝓝 (t, z), Flows v s q.1 x ∧ flow v s q.1 x = q.2) :
    Flows v s t x := /-impl-/ by
  obtain ⟨⟨r, y⟩, ⟨hr, he⟩, hg⟩ := (h.and_eventually
    ((continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)).eventually
      hz.flows.eventually)).exists
  exact hr.trans (by rw [he]; exact hg)

/-- Bootstrap on a closed set. Supply a bound on path speed and openness of
the condition to stay in D, assuming existence and containment so far. -/
theorem flows_continue {D : Set (ℝ × E)} {B : ℝ}
    (hD : IsClosed D) (hv : ∀ q ∈ D, Regular v q.1 q.2) (hx : (s, x) ∈ D)
    (step : ∀ u ∈ uIcc s t, Flows v s u x →
      (∀ r ∈ uIcc s u, (r, flow v s r x) ∈ D) →
      ‖v u (flow v s u x)‖ ≤ B ∧ ∀ᶠ r in 𝓝[uIcc s t] u, (r, flow v s r x) ∈ D) :
    Flows v s t x ∧ ∀ u ∈ uIcc s t, (u, flow v s u x) ∈ D := /-impl-/ by
  let f r := flow v s r x
  -- The good times form an interval U. There the solution is Lipschitz.
  let U := {u ∈ uIcc s t | Flows v s u x ∧ ∀ r ∈ uIcc s u, (r, f r) ∈ D}
  have hs : s ∈ U :=
    ⟨left_mem_uIcc, (hv _ hx).flows, by simpa [f] using hx⟩
  have hm {u} (hu : u ∈ U) : uIcc s u ⊆ U :=
    fun _ hr => ⟨uIcc_subset_uIcc_left hu.1 hr, hu.2.1.mono hr,
      fun _ ha => hu.2.2 _ (uIcc_subset_uIcc_left hr ha)⟩
  have ho : OrdConnected U := ordConnected_of_uIcc_subset_left fun _ => hm
  have huc : UniformContinuousOn f U := by
    have h : LipschitzOnWith B.toNNReal f U :=
      ho.convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun u hu => hu.2.1.hasDerivAt.hasDerivWithinAt)
        (fun u hu => NNReal.coe_le_coe.mp
          ((step u hu.1 hu.2.1 hu.2.2).1.trans (Real.le_coe_toNNReal _)))
    exact h.uniformContinuousOn
  -- The solution has limits at closure points by completeness.
  -- Hence it extends there by the no-breakdown lemma.
  have lim (u) (hu : u ∈ closure U) : Flows v s u x ∧ (u, f u) ∈ D := by
    have := mem_closure_iff_nhdsWithin_neBot.mp hu
    obtain ⟨y, hy⟩ := cauchy_map_iff_exists_tendsto.mp
      ((cauchy_nhds.mono (nhdsWithin_le_nhds (a := u) (s := U))).map_of_le huc inf_le_right)
    have hD' : ∀ᶠ r in 𝓝[U] u, (r, f r) ∈ D := by
      filter_upwards [self_mem_nhdsWithin] with r hr using hr.2.2 _ right_mem_uIcc
    have hid : Tendsto id (𝓝[U] u) (𝓝 u) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hyD : (u, y) ∈ D := hD.mem_of_tendsto (hid.prodMk_nhds hy) hD'
    have h : Flows v s u x := by
      apply flows_of_frequently (hv _ hyD)
      exact (hid.prodMk_nhds hy).frequently <| (eventually_mem_nhdsWithin.mono fun r hr =>
        ⟨hr.2.1, rfl⟩).frequently
    exact ⟨h, hD.mem_of_tendsto (hid.prodMk_nhds
      (h.hasDerivAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)) hD'⟩
  have hc : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro u hu
    have hsu : closure U ⊆ uIcc s t :=
      closure_minimal (fun _ h => h.1) isClosed_Icc
    refine ⟨hsu hu, (lim _ hu).1, ?_⟩
    intro r hr
    exact (lim r (ho.isPreconnected.closure.ordConnected.uIcc_subset
      (subset_closure hs) hu hr)).2
  -- By the step hypothesis U is also open in the interval, so we're done.
  suffices t ∈ U from this.2
  refine propagate_closed ordConnected_uIcc continuousOn_id hc left_mem_uIcc hs
    ?_ right_mem_uIcc
  intro u hu h
  have he := (step u hu h.2.1 h.2.2).2
  filter_upwards [eventually_segment ordConnected_uIcc hu he, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_flows.mem_nhds h.2.1)]
    with w hw hw' hwf
  exact ⟨hw', hwf, fun _ ha => (uIcc_subset_uIcc_union_uIcc ha).elim (h.2.2 _) (hw _)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
