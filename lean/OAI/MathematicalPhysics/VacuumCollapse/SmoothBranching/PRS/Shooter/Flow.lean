module

public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Star
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Holo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Tempo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Analytic functions from a sink

Tools for the PRS shooting construction (I.B). Suppose the equilibria
of an analytic ODE contain a "sink": near any one of the equilibria in
this set, a continuous gauge of distance to the set contracts in
forward time (one time step). We get an open basin and analytic endpoint
data; in particular, for analytic `f` vanishing on the equilibria,
an analytic function `P` with derivative `−f` along the trajectory,
normalized to vanish at the equilibrium endpoint. (Integral to infinity.)

Also basic interface for a smooth autonomous flow and its complex
analyticity, and tools for our phase space: we will use a flow on
states in a disk-algebra dual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped RealArith

open Filter Set Topology
open scoped ContDiff FastInstances FastInstances.Normed Spec.Tempo

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Dyn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  D : Set E
  v : E → E
  isOpen : IsOpen D
  smooth : ∀ x ∈ D, ContDiffAt ℝ ∞ v x

namespace Dyn

variable {x : E} {s t u : ℝ} (A : Dyn E)

def evo : Evolution E := ode (Prod.snd ⁻¹' A.D) (A.v ∘ Prod.snd)

def flow (x : E) (t : ℝ) := A.evo.flow 0 x t

def Has (x : E) (t : ℝ) := A.evo.Lives 0 x t

def life (x : E) : Set ℝ := {t | A.Has x t}

theorem flow_zero (x : E) : A.flow x 0 = x := A.evo.flow_self ..

variable [CompleteSpace E]

theorem good : A.evo.Good :=
  ode_good_of_contDiffOn (A.isOpen.preimage continuous_snd) (fun x hx =>
    (((A.smooth x.2 hx).of_le (by simp)).comp x contDiffAt_snd).contDiffWithinAt)

theorem isOpen_life (x : E) : IsOpen (A.life x) :=
  A.good.isOpen_life 0 x

theorem pre_life (x : E) : IsPreconnected (A.life x) :=
  A.good.isPreconnected_life 0 x

variable {A}

theorem zero (hx : x ∈ A.D) : A.Has x 0 := A.good.lives_refl hx

namespace Has

theorem start (hs : A.Has x s) : x ∈ A.D := A.good.start hs

theorem finish (hs : A.Has x s) : A.flow x s ∈ A.D := A.good.finish hs

theorem deriv (hs : A.Has x s) : HasDerivAt (A.flow x) (A.v (A.flow x s)) s :=
  Evolution.Good.hasDerivAt A.good hs

theorem seg (hs : A.Has x s) (ht : t ∈ uIcc 0 s) : A.Has x t :=
  A.good.uIcc_life hs ht

theorem near (hs : A.Has x s) : ∀ᶠ p in 𝓝 (x,s), A.Has p.1 p.2 :=
  (show Tendsto (fun p => (0,p)) _ (𝓝 ((0:ℝ),x,s)) from
    tendsto_const_nhds.prodMk_nhds tendsto_id)
    (A.good.isOpen_flowSet.mem_nhds hs)

theorem nearby (hs : A.Has x s) : ∀ᶠ y in 𝓝 x, A.Has y s :=
  A.good.isOpen_states 0 s |>.mem_nhds hs

theorem cd (hs : A.Has x s) :
    ContDiffAt ℝ ∞ (Function.uncurry A.flow) (x,s) :=
  (Evolution.Good.contDiffAt_flowMap A.good hs (by simp) (by simp) (fun u hu =>
    (A.smooth _ (hs.seg hu).finish).comp (f := Prod.snd) (u,A.flow x u) contDiffAt_snd)).comp
      (x,s) (contDiffAt_const.prodMk contDiffAt_id)

theorem cont (hs : A.Has x s) : ContinuousAt (A.flow · s) x :=
  hs.cd.continuousAt.comp (f := (·,s)) (continuousAt_id.prodMk continuousAt_const)

end Has

theorem shot {γ : ℝ → E} {I : Set ℝ}
    (hc : IsPreconnected I) (hz : (0:ℝ) ∈ I)
    (hx : γ 0 = x)
    (hγ : ∀ t ∈ I, γ t ∈ A.D ∧ HasDerivWithinAt γ (A.v (γ t)) I t)
    (ht : t ∈ I) :
    A.Has x t ∧ A.flow x t = γ t := by
  subst x
  exact ⟨A.good.lives_of_sol hc hγ hz ht, A.good.eq_of_sol hc hγ hz ht⟩

namespace Has

theorem next (hs : A.Has x s) (ht : A.Has x (s+t)) :
    A.Has (A.flow x s) t ∧ A.flow (A.flow x s) t = A.flow x (s+t) := by
  refine shot (γ := fun v => A.flow x (s+v)) isPreconnected_uIcc left_mem_uIcc
    (by simp) ?_ right_mem_uIcc
  intro v hv
  have hu : s+v ∈ uIcc s (s+t) := by
    rcases mem_uIcc.mp hv with h|h
    · exact mem_uIcc.mpr (.inl ⟨le_add_of_nonneg_right h.1, by gcongr; exact h.2⟩)
    · exact mem_uIcc.mpr (.inr ⟨by gcongr; exact h.1, add_le_of_nonpos_right h.2⟩)
  have h : A.Has x (s+v) := (A.pre_life x).ordConnected.uIcc_subset hs ht hu
  exact ⟨h.finish, (h.deriv.comp_const_add s v).hasDerivWithinAt⟩

theorem back (hs : A.Has x s) : A.Has (A.flow x s) (-s) ∧ A.flow (A.flow x s) (-s) = x := by
  simpa [flow_zero] using hs.next (t := -s) (by rw [add_neg_cancel]; exact zero hs.start)

theorem step (hs : A.Has x s) (ht : A.Has (A.flow x s) t) : A.Has x (s+t) := by
  simpa only [hs.back.2] using (hs.back.1.next (t := s+t) (by simpa using ht)).1

end Has

def variation (A : Dyn E) := A.evo.stateDeriv 0

omit [CompleteSpace E] in
theorem variation_zero (A : Dyn E) (x : E) : A.variation x 0 = .id ℝ E :=
  A.evo.stateDeriv_self ..

private theorem cd1 (hs : A.Has x s) (u : ℝ) (hu : u ∈ uIcc 0 s) :
    ContDiffAt ℝ 1 (A.v ∘ Prod.snd) (u,A.flow x u) :=
  ((A.smooth _ (hs.seg hu).finish).of_le (by simp)).comp
    (f := Prod.snd) (u,A.flow x u) contDiffAt_snd

theorem Has.fder (hs : A.Has x s) :
    HasFDerivAt (A.flow · s) (A.variation x s) x :=
  Evolution.Good.hasFDerivAt_states A.good hs (cd1 hs)

theorem Has.var_deriv (hs : A.Has x s) (a : E) :
    HasDerivAt (fun u => A.variation x u a)
      (fderiv ℝ A.v (A.flow x s) (A.variation x s a)) s :=
  Evolution.Good.hasDerivAt_stateDeriv_apply A.good hs (cd1 hs) a

theorem fixed (hx : x ∈ A.D) (hv : A.v x = 0) (t : ℝ) :
    A.Has x t ∧ A.flow x t = x :=
  shot isPreconnected_univ (γ := fun _ => x) trivial rfl (by
    intro s hs
    rw [hv]
    exact ⟨hx, (hasDerivAt_const ..).hasDerivWithinAt⟩) trivial

section

variable [NormedSpace ℂ E]

def Hol (A : Dyn E) : Prop := ∀ x ∈ A.D, DifferentiableAt ℂ A.v x

theorem Hol.diff (h : A.Hol) (hs : A.Has x s) :
    DifferentiableAt ℂ (A.flow · s) x := by
  have sm (c : ℂ) (a : E) : A.variation x s (c • a) = c • A.variation x s a := by
    refine unique_homogeneous_ode (γ := fun u => A.variation x u (c • a))
      (δ := fun u => c • A.variation x u a)
      (A := fun u => fderiv ℝ A.v (A.flow x u))
      isPreconnected_uIcc ?_ (fun _ hu => ((hs.seg hu).var_deriv _).hasDerivWithinAt)
      ?_ left_mem_uIcc (by rw [variation_zero]; rfl) right_mem_uIcc
    · intro u hu
      exact (((A.smooth _ (hs.seg hu).finish).continuousAt_fderiv (by simp)).comp
        (hs.seg hu).deriv.continuousAt).continuousWithinAt
    · intro u hu
      have d := ((hs.seg hu).var_deriv a).const_smul c
      have e := ((h _ (hs.seg hu).finish).hasFDerivAt.restrictScalars ℝ).fderiv
      rw [e] at d ⊢
      rw [ContinuousLinearMap.coe_restrictScalars', map_smul]
      exact d.hasDerivWithinAt
  let L : E →L[ℂ] E := {
    toFun := A.variation x s
    map_add' := map_add _
    map_smul' := sm
    cont := (A.variation x s).continuous }
  exact ⟨L, hasFDerivAt_iff_isLittleO_nhds_zero.mpr (hasFDerivAt_iff_isLittleO_nhds_zero.mp hs.fder)⟩

end

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

def accum (A : Dyn E) (f : E → F) (x : E) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, f (A.flow x u)

omit [CompleteSpace E] in
theorem accum_zero (A : Dyn E) (f : E → F) (x : E) : A.accum f x 0 = 0 :=
  intervalIntegral.integral_same

open MeasureTheory

omit [NormedSpace ℝ F] in
private theorem integrable (hc : ∀ u, A.Has x u → ContinuousAt f (A.flow x u))
    (hs : A.Has x s) (ht : A.Has x t) :
    IntervalIntegrable (fun u => f (A.flow x u)) volume s t := by
  refine ContinuousOn.intervalIntegrable ?_
  intro u hu
  have h : A.Has x u := (A.pre_life x).ordConnected.uIcc_subset hs ht hu
  exact ((hc u h).comp h.deriv.continuousAt).continuousWithinAt

theorem accum_add (hc : ∀ u, A.Has x u → ContinuousAt f (A.flow x u))
    (hs : A.Has x s) (ht : A.Has x (s+t)) :
    A.accum f x (s+t) = A.accum f x s + A.accum f (A.flow x s) t := by
  unfold accum
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable hc (zero hs.start) hs)
    (integrable hc hs ht)]
  congr 1
  have e := intervalIntegral.integral_comp_add_left (a := 0) (b := t)
    (fun u => f (A.flow x u)) s
  rw [add_zero] at e
  rw [← e]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [(hs.next (hs.step ((hs.next ht).1.seg hv))).2]

variable [CompleteSpace F]

theorem accum_deriv (hc : ∀ u, A.Has x u → ContinuousAt f (A.flow x u))
    (hs : A.Has x s) :
    HasDerivAt (A.accum f x) (f (A.flow x s)) s := by
  have h (u) (hu : A.Has x u) : ContinuousAt (f ∘ A.flow x) u :=
    (hc u hu).comp hu.deriv.continuousAt
  refine intervalIntegral.integral_hasDerivAt_right (integrable hc (zero hs.start) hs) ?_ (h s hs)
  exact ContinuousOn.stronglyMeasurableAtFilter (A.isOpen_life _)
    (fun u hu => (h u hu).continuousWithinAt) s hs

theorem Hol.diff_accum [NormedSpace ℂ E] [NormedSpace ℂ F] (hA : A.Hol)
    {S : Set E} (ho : IsOpen S) (hx : x ∈ S)
    (hinv : ∀ y ∈ S, ∀ t, A.Has y t → A.flow y t ∈ S)
    (hf : ∀ y ∈ S, DifferentiableAt ℂ f y) (hs : A.Has x s) :
    DifferentiableAt ℂ (A.accum f · s) x := by
  have topen : IsOpen {y | A.Has y s} := A.good.isOpen_states 0 s
  refine DifferentiableOn.differentiableAt
    (Holo.interval (ho.inter topen) ?_ ?_) ((ho.inter topen).mem_nhds ⟨hx,hs⟩)
  · intro p hp
    have ht := Has.seg hp.1.2 hp.2
    exact ((hf _ (hinv _ hp.1.1 _ ht)).continuousAt.comp
      (f := Function.uncurry A.flow) ht.cd.continuousAt).continuousWithinAt
  · exact fun t ht y hy => ((hf _ (hinv y hy.1 t (Has.seg hy.2 ht))).comp y
      (hA.diff (Has.seg hy.2 ht))).differentiableWithinAt

end Dyn

/-! ## Sink -/

structure Sink (A : Dyn E) where
  rest : Set E
  z : E → ℝ
  proj : E → E
  nonneg : ∀ x, 0 ≤ z x
  eqm : ∀ p ∈ rest, p ∈ A.D ∧ A.v p = 0 ∧ z p = 0 ∧ proj p = p
  reg : ∀ p ∈ rest, ∀ᶠ x in 𝓝 p, ContinuousAt z x ∧ proj x ∈ rest
  cont : ∀ p ∈ rest, ContinuousAt proj p
  bound : ∀ p ∈ rest, ∃ C : ℝ, ∀ᶠ x in 𝓝 p, dist x (proj x) ≤ C * z x
  contracts : ∀ p ∈ rest, ∃ r ∈ Ico (0:ℝ) 1, ∀ᶠ x in 𝓝 p, z (A.flow x 1) ≤ r * z x

namespace Sink

variable {A : Dyn E} (S : Sink A)

-- Limit independent of gauge/path to infinity.

def Stable (x : E) : Prop :=
  (∀ t : ℝ, 0 ≤ t → A.Has x t) ∧ ∃ p ∈ S.rest, Tendsto (A.flow x) atTop (𝓝 p)

end Sink

namespace Dyn

def last (A : Dyn E) (x : E) := limUnder atTop (A.flow x)

def total {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Dyn E) (f : E → F) (x : E) :=
  limUnder atTop (fun n : ℕ => A.accum f x n)

end Dyn

namespace Sink

variable {A : Dyn E} {S : Sink A} {x p : E} {s t : ℝ}

theorem Stable.last (hx : S.Stable x) :
    A.last x ∈ S.rest ∧ Tendsto (A.flow x) atTop (𝓝 (A.last x)) := by
  obtain ⟨p,hp,ht⟩ := hx.2
  rw [Dyn.last, ht.limUnder_eq]
  exact ⟨hp,ht⟩

variable [CompleteSpace E]

theorem rest_fixed (hp : p ∈ S.rest) (t : ℝ) : A.Has p t ∧ A.flow p t = p :=
  Dyn.fixed (S.eqm p hp).1 (S.eqm p hp).2.1 t

theorem rest_stable (hp : p ∈ S.rest) : S.Stable p ∧ A.last p = p := by
  have ht : Tendsto (A.flow p) atTop (𝓝 p) := tendsto_const_nhds.congr fun t => (rest_fixed hp t).2.symm
  exact ⟨⟨fun t _ => (rest_fixed hp t).1, p,hp,ht⟩, ht.limUnder_eq⟩

theorem Stable.shift (hx : S.Stable x) (hs : A.Has x s) :
    S.Stable (A.flow x s) ∧ A.last (A.flow x s) = A.last x := by
  have h (t : ℝ) (ht : 0 ≤ t) : A.Has x (s+t) := by
    rcases le_total 0 (s+t) with h|h
    · exact hx.1 _ h
    exact hs.seg (mem_uIcc.mpr (.inr ⟨le_add_of_nonneg_right ht, h⟩))
  have ht : Tendsto (A.flow (A.flow x s)) atTop (𝓝 (A.last x)) :=
    (hx.last.2.comp (tendsto_atTop_add_const_left atTop s tendsto_id)).congr'
      ((eventually_ge_atTop _).mono fun t ht => (hs.next (h t ht)).2.symm)
  exact ⟨⟨fun t ht => (hs.next (h t ht)).1, _, hx.last.1, ht⟩, ht.limUnder_eq⟩

theorem stable_of (hs : A.Has x s) (hy : S.Stable (A.flow x s)) : S.Stable x :=
  hs.back.2 ▸ (hy.shift hs.back.1).1

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

omit [CompleteSpace E] in
private theorem vanishes (hp : p ∈ S.rest) (hd : ContDiffAt ℝ 1 f p)
    (hz : ∀ y ∈ S.rest, f y = 0) :
    ∃ K ≥ (0:ℝ), ∀ᶠ y in 𝓝 p, ‖f y‖ ≤ K * S.z y := by
  obtain ⟨L,V,hV,hL⟩ := hd.exists_lipschitzOnWith
  obtain ⟨C,hC⟩ := S.bound p hp
  refine ⟨max 0 (L*C), le_max_left .., ?_⟩
  have ht : Tendsto S.proj (𝓝 p) (𝓝 p) := by
    simpa only [(S.eqm p hp).2.2.2] using (S.cont p hp).tendsto
  filter_upwards [S.reg p hp,hC,hV,ht hV] with y hy hb hyV hyV'
  calc
    ‖f y‖ = dist (f y) (f (S.proj y)) := by rw [hz _ hy.2, dist_zero_right]
    _ ≤ L * dist y (S.proj y) := hL.dist_le_mul _ hyV _ hyV'
    _ ≤ L * (C * S.z y) := mul_le_mul_of_nonneg_left hb L.coe_nonneg
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (S.nonneg y)

variable {W : Set E}

private theorem one (hp : p ∈ S.rest) (hW : W ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 p, ∀ t ∈ uIcc (0:ℝ) 1, A.flow y t ∈ W := by
  refine Evolution.eventually_uIcc tendsto_const_nhds tendsto_const_nhds ?_
  intro u _
  rw [← nhds_prod_eq]
  exact (rest_fixed hp u).1.cd.continuousAt
    (show W ∈ 𝓝 (A.flow p u) by rw [(rest_fixed hp u).2]; exact hW)

private theorem stable_nat (hex : ∀ n : ℕ, A.Has x n) (hp : p ∈ S.rest)
    (ht : Tendsto (fun n : ℕ => A.flow x n) atTop (𝓝 p)) : S.Stable x := by
  have h (t : ℝ) (ht : 0 ≤ t) : A.Has x t := by
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact (hex n).seg (mem_uIcc.mpr (.inl ⟨ht, hn.le⟩))
  refine ⟨h,p,hp,?_⟩
  intro W hW
  change ∀ᶠ t in atTop, A.flow x t ∈ W
  filter_upwards [eventually_ge_atTop 0,
    (ht.comp tendsto_nat_floor_atTop).eventually (one hp hW)] with t ht h'
  have hu := h' (t - ⌊t⌋₊) (mem_uIcc.mpr (.inl
    ⟨sub_nonneg.mpr (Nat.floor_le ht), sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le⟩))
  change A.flow (A.flow x ⌊t⌋₊) _ ∈ W at hu
  rwa [((hex _).next (by rw [add_sub_cancel]; exact h t ht)).2, add_sub_cancel] at hu

private theorem trap_nat (hp : p ∈ S.rest) (hW : W ∈ 𝓝 p) :
    ∃ r ∈ Ico (0:ℝ) 1, ∀ᶠ y in 𝓝 p, S.Stable y ∧
      ∀ n : ℕ, A.flow y n ∈ W ∧ S.z (A.flow y n) ≤ r^n := by
  obtain ⟨r, hr, step⟩ := S.contracts p hp
  obtain ⟨C,hC⟩ := S.bound p hp
  have cd : ContDiffAt ℝ ∞ (fun y => y - A.flow y 1) p :=
    contDiffAt_id.sub ((rest_fixed hp 1).1.cd.comp
      (f := (·,(1:ℝ))) p (contDiffAt_id.prodMk contDiffAt_const))
  obtain ⟨K,K0,w⟩ := vanishes hp (cd.of_le (by simp)) (fun y hy => by
    rw [(rest_fixed hy 1).2, sub_self])
  let B := K / (1-r)
  have B0 : 0 ≤ B := div_nonneg K0 (sub_nonneg.mpr hr.2.le)
  obtain ⟨d,hd,patch⟩ := Metric.mem_nhds_iff.mp
    ((step.and w).and ((rest_fixed hp 1).1.nearby.and ((S.reg p hp).and hC)) |>.and hW)
  have dp := half_pos hd
  have zc := (S.reg p hp).self_of_nhds.1
  have z0 := (S.eqm p hp).2.2.1
  have start : ∀ᶠ y in 𝓝 p, dist y p + B * S.z y < d/2 :=
    ((continuousAt_id.dist continuousAt_const).add (continuousAt_const.mul zc))
      (gt_mem_nhds (by simpa only [Pi.mul_apply, id, dist_self, z0, mul_zero, add_zero] using dp))
  refine ⟨r, hr, ?_⟩
  filter_upwards [A.isOpen.mem_nhds (S.eqm p hp).1, start,
    zc (ge_mem_nhds (show S.z p < 1 by simp [z0]))] with y hy startY zy
  let Y (n : ℕ) := A.flow y n
  have dd : d/2 < d := half_lt_self hd
  have small (z : E) (hb : dist z p + B * S.z z < d/2) : dist z p < d/2 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg B0 (S.nonneg z))) hb
  have it (n : ℕ) :
      A.Has y n ∧ dist (Y n) p + B * S.z (Y n) < d/2 ∧ S.z (Y n) ≤ r^n := by
    induction n with
    | zero =>
      simp only [Y, Nat.cast_zero, Dyn.flow_zero, pow_zero]
      exact ⟨Dyn.zero hy,startY,zy⟩
    | succ n ih =>
      obtain ⟨⟨⟨step,w⟩,life,-⟩,-⟩ := patch (show Y n ∈ _ from (small _ ih.2.1).trans dd)
      rw [← dist_eq_norm] at w
      have hn := ih.1.step life
      have eq : Y (n+1) = A.flow (Y n) 1 := by simpa [Y] using (ih.1.next hn).2.symm
      rw [eq, Nat.cast_succ, pow_succ']
      refine ⟨hn, lt_of_le_of_lt ?_ ih.2.1,
        step.trans (mul_le_mul_of_nonneg_left ih.2.2 hr.1)⟩
      have b : B * (1-r) = K := div_mul_cancel₀ _ (sub_ne_zero.mpr hr.2.ne')
      rw [dist_comm] at w
      rarith [w, B0 * step, b * S.z (Y n), dist_triangle (A.flow (Y n) 1) (Y n) p]
  have nearY (n) : Y n ∈ Metric.ball p d := (small _ (it n).2.1).trans dd
  refine ⟨?_, fun n => ⟨(patch (nearY n)).2, (it n).2.2⟩⟩
  have hc : CauchySeq Y := by
    refine cauchySeq_of_le_geometric r K hr.2 fun n => ?_
    have w := (patch (nearY n)).1.1.2
    have hn := (it n).1.step (patch (nearY n)).1.2.1
    have eq : Y (n+1) = A.flow (Y n) 1 := by simpa [Y] using ((it n).1.next hn).2.symm
    rw [eq, dist_eq_norm]
    exact w.trans (mul_le_mul_of_nonneg_left (it n).2.2 K0)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  refine stable_nat (fun n => (it n).1) ?_ hz
  have close : dist z p ≤ d/2 :=
    le_of_tendsto' (hz.dist tendsto_const_nhds) fun n => (small _ (it n).2.1).le
  obtain ⟨⟨zc,zp⟩,hC⟩ := (patch (show z ∈ _ from close.trans_lt dd)).1.2.2
  have zb : S.z z = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' (zc.tendsto.comp hz)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2) fun n => (it n).2.2)
    (S.nonneg z)
  rw [zb, mul_zero, dist_le_zero] at hC
  exact hC.symm ▸ zp

theorem trap (hp : p ∈ S.rest) (hW : W ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 p, S.Stable y ∧ ∀ t : ℝ, 0 ≤ t → A.flow y t ∈ W := by
  obtain ⟨r,-,h⟩ := trap_nat hp (W := {y | ∀ t ∈ uIcc (0:ℝ) 1, A.flow y t ∈ W})
    (one hp hW)
  filter_upwards [h] with y hy
  refine ⟨hy.1, fun t ht => ?_⟩
  have e := (hy.2 ⌊t⌋₊).1 (t - ⌊t⌋₊) (mem_uIcc.mpr (.inl
    ⟨sub_nonneg.mpr (Nat.floor_le ht), sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le⟩))
  rwa [((hy.1.1 _ (Nat.cast_nonneg _)).next
    (by rw [add_sub_cancel]; exact hy.1.1 t ht)).2, add_sub_cancel] at e

theorem Stable.late (hx : S.Stable x) (hW : W ∈ 𝓝 (A.last x)) :
    ∃ T ≥ (0:ℝ), ∀ᶠ y in 𝓝 x, S.Stable y ∧ ∀ t ≥ T, A.flow y t ∈ W := by
  have h := trap hx.last.1 hW
  obtain ⟨T,hT,mark⟩ := ((eventually_ge_atTop 0).and
    (hx.last.2.eventually h.eventually_nhds)).exists
  refine ⟨T,hT,?_⟩
  have r := hx.1 T hT
  filter_upwards [r.nearby,r.cont.eventually mark] with y hy h
  have ys := stable_of hy h.1
  refine ⟨ys, fun t ht => ?_⟩
  have e := h.2 (t-T) (sub_nonneg.mpr ht)
  rwa [(hy.next (by rw [add_sub_cancel]; exact ys.1 t (hT.trans ht))).2, add_sub_cancel] at e

theorem Stable.near (hx : S.Stable x) : ∀ᶠ y in 𝓝 x, S.Stable y := by
  obtain ⟨_,_,h⟩ := hx.late univ_mem
  exact h.mono fun _ r => r.1

theorem isOpen (S : Sink A) : IsOpen {x | S.Stable x} :=
  isOpen_iff_mem_nhds.mpr fun _ => Stable.near

variable [NormedSpace ℂ E]

theorem Stable.diff_last (hx : S.Stable x) (hA : A.Hol) :
    DifferentiableAt ℂ A.last x := by
  obtain ⟨T,-,h⟩ := hx.late (W := {y | ‖y‖ ≤ ‖A.last x‖+1})
    (continuousAt_id.norm (ge_mem_nhds (lt_add_one _)))
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp h
  refine Holo.at_of_tendsto (g := fun t y => A.flow y t) hr
    ((eventually_ge_atTop 0).mono fun t ht _ hy =>
      (hA.diff ((k hy).1.1 t ht)).differentiableWithinAt)
    ((eventually_ge_atTop T).mono fun t ht _ hy => (k hy).2 t ht)
    (fun _ hy => (k hy).1.last.2)

variable [NormedSpace ℂ F] [CompleteSpace F]

structure Integrand (S : Sink A) (f : E → F) : Prop where
  hol : A.Hol
  diff : ∀ x, S.Stable x → DifferentiableAt ℂ f x
  vanish : ∀ p ∈ S.rest, f p = 0

namespace Integrand

variable (h : S.Integrand f)
include h

theorem diff_accum (hx : S.Stable x) (hs : A.Has x s) :
    DifferentiableAt ℂ (A.accum f · s) x :=
  h.hol.diff_accum S.isOpen hx (fun _ hy _ hs => (Stable.shift hy hs).1) h.diff hs

omit [CompleteSpace F] in
theorem rest_accum (hp : p ∈ S.rest) (s : ℝ) :
    A.accum f p s = 0 := by
  unfold Dyn.accum
  simp_rw [fun u => (rest_fixed hp u).2, h.vanish p hp]
  simp

omit [NormedSpace ℝ F] [CompleteSpace F] in
private theorem along (hx : S.Stable x) (t : ℝ) (ht : A.Has x t) :
    ContinuousAt f (A.flow x t) :=
  (h.diff _ (hx.shift ht).1).continuousAt

private theorem tail (hp : p ∈ S.rest) :
    ∃ K : ℝ, ∀ᶠ y in 𝓝 p,
      Tendsto (fun n : ℕ => A.accum f y n) atTop (𝓝 (A.total f y)) ∧
      ∀ n : ℕ, ‖A.accum f y n‖ ≤ K := by
  have cd := (Holo.smooth S.isOpen (f := fun y => A.accum f y 1) (fun _ hy =>
    (h.diff_accum hy (hy.1 _ zero_le_one)).differentiableWithinAt)).contDiffAt
      (S.isOpen.mem_nhds (rest_stable hp).1)
  obtain ⟨K,K0,w⟩ := vanishes hp (((cd.restrict_scalars ℝ).of_le (by simp)))
    (fun y hy => h.rest_accum hy 1)
  obtain ⟨r,hr,k⟩ := trap_nat hp (W := {y | ‖A.accum f y 1‖ ≤ K * S.z y}) w
  refine ⟨2 * (K / (1-r)), ?_⟩
  filter_upwards [k] with y hy
  let u (n : ℕ) := A.accum f y n
  have step (n : ℕ) : dist (u n) (u (n+1)) ≤ K * r^n := by
    dsimp only [u]
    rw [Nat.cast_succ, Dyn.accum_add (h.along hy.1) (hy.1.1 _ (Nat.cast_nonneg _))
      (hy.1.1 _ (by positivity)), dist_comm, dist_self_add_left]
    exact le_trans (hy.2 n).1 (mul_le_mul_of_nonneg_left (hy.2 n).2 K0)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r K hr.2 step)
  constructor
  · exact (show A.total f y = z from hz.limUnder_eq) ▸ hz
  have d (n) : dist (u n) z ≤ K / (1-r) :=
    (dist_le_of_le_geometric_of_tendsto r K hr.2 step hz n).trans
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right K0
        (pow_le_one₀ hr.1 hr.2.le)) (sub_nonneg.mpr hr.2.le))
  intro n
  rw [show A.accum f y n = u n from rfl, ← dist_zero_right,
    ← show u 0 = 0 by simp [u,Dyn.accum_zero], two_mul]
  exact (dist_triangle_right _ _ z).trans (add_le_add (d n) (d 0))

theorem tends (hx : S.Stable x) :
    Tendsto (fun n : ℕ => A.accum f x n) atTop (𝓝 (A.total f x)) := by
  obtain ⟨_,w⟩ := h.tail hx.last.1
  obtain ⟨m,t,-⟩ := ((hx.last.2.comp tendsto_natCast_atTop_atTop).eventually w).exists
  have u : Tendsto (fun n : ℕ => A.accum f x n) atTop
      (𝓝 (A.accum f x m + A.total f (A.flow x m))) := by
    rw [← tendsto_add_atTop_iff_nat m]
    refine (tendsto_const_nhds.add t).congr (fun n => ?_)
    rw [add_comm n, Nat.cast_add, Dyn.accum_add (h.along hx)
      (hx.1 _ (Nat.cast_nonneg _)) (hx.1 _ (by positivity))]
    rfl
  rwa [Dyn.total, u.limUnder_eq]

theorem shift (hx : S.Stable x) (hs : A.Has x s) :
    A.total f (A.flow x s) = A.total f x - A.accum f x s := by
  have t : Tendsto (fun n : ℕ => A.accum f (A.flow x n) s) atTop (𝓝 0) := by
    rw [← h.rest_accum hx.last.1 s]
    exact (h.diff_accum (rest_stable hx.last.1).1 (rest_fixed hx.last.1 s).1).continuousAt.tendsto.comp
      (hx.last.2.comp tendsto_natCast_atTop_atTop)
  have v := (h.tends hx).add t
  rw [add_zero] at v
  rw [eq_sub_iff_add_eq', add_comm]
  refine tendsto_nhds_unique ?_ v
  refine ((h.tends (hx.shift hs).1).add tendsto_const_nhds).congr (fun n => ?_)
  have y := hs.step ((hx.shift hs).1.1 n (Nat.cast_nonneg n))
  rw [add_comm, ← Dyn.accum_add (h.along hx) hs y, add_comm s]
  exact Dyn.accum_add (h.along hx) (hx.1 _ (Nat.cast_nonneg _)) (by rwa [add_comm])

theorem rest_total (hp : p ∈ S.rest) : A.total f p = 0 :=
  tendsto_nhds_unique (h.tends (rest_stable hp).1)
    (tendsto_const_nhds.congr (fun _ => (h.rest_accum hp _).symm))

theorem deriv (hx : S.Stable x) (hs : A.Has x s) :
    HasDerivAt (fun u => A.total f (A.flow x u)) (-f (A.flow x s)) s :=
  ((Dyn.accum_deriv (h.along hx) hs).const_sub _).congr_of_eventuallyEq
    (eventually_of_mem ((A.isOpen_life x).mem_nhds hs) fun _ hu => h.shift hx hu)

theorem diff_total (hx : S.Stable x) : DifferentiableAt ℂ (A.total f) x := by
  obtain ⟨K,w⟩ := h.tail hx.last.1
  obtain ⟨t,ht,hwt⟩ := ((eventually_ge_atTop 0).and
    (hx.last.2.eventually w.eventually_nhds)).exists
  have a := hx.1 _ ht
  obtain ⟨r,rpos,k⟩ := Metric.mem_nhds_iff.mp (hwt.and (hx.shift a).1.near)
  have d : DifferentiableAt ℂ (A.total f) (A.flow x t) :=
    Holo.at_of_tendsto (g := fun (n : ℕ) y => A.accum f y n) (l := atTop) rpos
      (.of_forall fun n _ hy => (h.diff_accum (k hy).2
        ((k hy).2.1 _ (Nat.cast_nonneg _))).differentiableWithinAt)
      (.of_forall fun n _ hy => (k hy).1.2 n)
      (fun _ hy => (k hy).1.1)
  refine ((d.comp (f := (A.flow · t)) x (h.hol.diff a)).add (h.diff_accum hx a)).congr_of_eventuallyEq ?_
  filter_upwards [hx.near,a.nearby] with y hy ht
  exact (eq_sub_iff_add_eq.mp (h.shift hy ht)).symm

end Integrand
end Sink
end

/-! ## Energy measures in the disk-algebra dual

For thickening atomic solutions. Multiplication by a test is
continuous and Dirac masses vary smoothly in this norm.
-/

open scoped ComplexConjugate

namespace Plate

def D : Set ℂ := Metric.ball 1.75 0.3
def K : Set ℂ := Metric.closedBall 1.75 0.3

theorem op : IsOpen D := Metric.isOpen_ball
theorem sub : D ⊆ K := Metric.ball_subset_closedBall

instance : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)

open Classical in
def spot (e : ℂ) : K := if h : e ∈ K then ⟨e,h⟩ else
  ⟨1.75, Metric.mem_closedBall_self (by norm_num)⟩

theorem spot_eq {e : ℂ} (he : e ∈ K) : spot e = ⟨e,he⟩ := dite_eq_left he

-- Explicit `noncomputable` avoids a compiler issue in ExplicitBoxing.

noncomputable def alg : Subalgebra ℂ C(K,ℂ) where
  carrier := {f | DifferentiableOn ℂ (fun e => f (spot e)) D}
  mul_mem' := fun ha hb => DifferentiableOn.mul ha hb
  add_mem' := fun ha hb => DifferentiableOn.add ha hb
  algebraMap_mem' := fun _ => differentiableOn_const _

end Plate

open Plate

/-- Disk algebra of energy test functions. -/
def Disk := ↥alg

instance : NormedCommRing Disk := inferInstanceAs (NormedCommRing ↥alg)
instance : NormedAlgebra ℂ Disk := inferInstanceAs (NormedAlgebra ℂ ↥alg)

-- Shortcuts for using this normed space repeatedly.

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup Disk := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ Disk := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ Disk := by infer_instance

instance : NormOneClass Disk where
  norm_one := by
    have : Nonempty K := ⟨spot 0⟩
    exact norm_one (α := C(K,ℂ))

instance : CompleteSpace Disk := by
  have h : IsClosed (alg : Set C(K,ℂ)) := by
    apply IsSeqClosed.isClosed
    intro f g hf ht
    have t := ContinuousMap.tendsto_iff_tendstoUniformly.mp ht
    exact Holo.of_tendstoLocallyUniformlyOn Plate.op (g := fun n e => f n (spot e))
      (.of_forall hf) (((t.comp spot).tendstoUniformlyOn).tendstoLocallyUniformlyOn)
  exact h.completeSpace_coe

/-- Energy "measure". -/
abbrev Mass := Disk →L[ℂ] ℂ

@[reducible] scoped instance (priority := 1200) : NormedAddCommGroup Mass := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ Mass := by infer_instance
@[reducible] scoped instance (priority := 1200) : NormedSpace ℝ Mass := by infer_instance

def forget (f : Disk) : C(K,ℂ) := (show ↥alg from f).val

/-- Dirac mass. -/
def atom (e : ℂ) : Mass :=
  LinearMap.mkContinuous
    (⟨⟨fun f => forget f (spot e), fun _ _ => rfl⟩,fun _ _ => rfl⟩ : Disk →ₗ[ℂ] ℂ)
    1 fun f => by rw [one_mul]; exact (forget f).norm_coe_le_norm _

theorem norm_atom_le (e : ℂ) (f : Disk) : ‖atom e f‖ ≤ ‖f‖ :=
  (forget f).norm_coe_le_norm _

theorem atom_mul (e : ℂ) (f g : Disk) : atom e (f*g) = atom e f * atom e g := rfl
theorem atom_one (e : ℂ) : atom e 1 = 1 := rfl

variable {f g : Disk} {e : ℂ} {C : ℝ}

theorem atom_eq (f : Disk) (he : e ∈ K) :
    atom e f = forget f ⟨e,he⟩ := by rw [← spot_eq he]; rfl

theorem atom_bound (f : Disk) (h : ∀ e ∈ K, ‖atom e f‖ ≤ C) : ‖f‖ ≤ C := by
  have C0 := (norm_nonneg _).trans (h _ (spot 0).prop)
  refine ((forget f).norm_le C0).mpr fun ⟨e,he⟩ => ?_
  rw [← atom_eq]
  exact h e he

theorem atom_ext (h : ∀ e ∈ K, atom e f = atom e g) : f = g :=
  sub_eq_zero.mp (norm_le_zero_iff.mp (atom_bound (f-g) fun e he => by
    rw [map_sub, h e he, sub_self, norm_zero]))

theorem diff_atom (he : e ∈ D) : DifferentiableAt ℂ atom e := by
  have h : DifferentiableOn ℂ atom D :=
    Holo.of_clm_banach op fun f => (show ↥alg from f).property
  exact h.differentiableAt (op.mem_nhds he)

namespace Disk

open Classical in
def ofFun (a : ℂ → ℂ) : Disk :=
  Classical.epsilon (fun f : Disk => ∀ e ∈ K, atom e f = a e)

theorem ofFun_eq {a : ℂ → ℂ} (hc : ContinuousOn a K) (hd : DifferentiableOn ℂ a D) :
    ∀ e ∈ K, atom e (ofFun a) = a e := by
  let f : C(K,ℂ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩
  have hf : f ∈ alg :=
    hd.congr (fun e he => show f (spot e) = a e by rw [spot_eq (sub he)]; rfl)
  let b : Disk := (⟨f,hf⟩ : ↥alg)
  exact Classical.epsilon_spec (p := fun f : Disk => ∀ e ∈ K, atom e f = a e)
    ⟨b, fun _ he => atom_eq b he⟩

variable {U : Set ℂ} {a : ℂ → ℂ → ℂ}

theorem assemble_eq (hd : ∀ q ∈ U, ∀ e ∈ K,
    DifferentiableAt ℂ (Function.uncurry a) (q,e)) {q : ℂ} (hq : q ∈ U) :
    ∀ e ∈ K, atom e (ofFun (a q)) = a q e := by
  have d (e) (he : e ∈ K) : DifferentiableAt ℂ (a q) e :=
    (hd q hq e he).comp (f := (q,·)) e ((differentiableAt_const _).prodMk differentiableAt_id)
  exact ofFun_eq (fun e he => (d e he).continuousAt.continuousWithinAt)
    (fun e he => (d e (sub he)).differentiableWithinAt)

theorem assemble (ho : IsOpen U)
    (hd : ∀ q ∈ U, ∀ e ∈ K, DifferentiableAt ℂ (Function.uncurry a) (q,e)) :
    DifferentiableOn ℂ (fun q => ofFun (a q)) U := by
  have d (e) (he : e ∈ K) : DifferentiableOn ℂ (fun q => a q e) U := fun q hq =>
    ((hd q hq e he).comp (f := (·,e)) q
      (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt
  refine Holo.of_test (fun e : K => atom e) (fun e => norm_atom_le e)
    (fun y _ _ h => atom_bound y (fun _ he => h ⟨_,he⟩)) ho ?_
    (fun e => (d e e.2).congr (fun _ hq => assemble_eq hd hq e e.2))
  have val (q) (hq : q ∈ U) (e : K) : forget (ofFun (a q)) e = a q e :=
    (atom_eq _ e.2).symm.trans (assemble_eq hd hq e e.2)
  have h : DifferentiableOn ℂ (fun q => forget (ofFun (a q))) U := by
    refine Holo.of_uncurry ho ?_ (fun e => (d e e.2).congr (fun q hq => val q hq e))
    refine ContinuousOn.congr (f := fun p => a p.1 p.2) ?_ (fun p hp => val _ hp.1 _)
    intro p hp
    exact ((hd _ hp.1 _ p.2.2).continuousAt.comp
      (f := fun p : ℂ × K => (p.1,(p.2:ℂ)))
      (continuousAt_fst.prodMk (continuous_subtype_val.comp continuous_snd).continuousAt)).continuousWithinAt
  exact fun _ hq => Holo.bound_of_continuousAt
    (f := fun q => forget (ofFun (a q))) (h.differentiableAt (ho.mem_nhds hq)).continuousAt

def exp (f : Disk) := NormedSpace.exp f

theorem diff_exp (f : Disk) : DifferentiableAt ℂ exp f :=
  hasFDerivAt_exp.differentiableAt

theorem deriv_exp {h : ℝ → Disk} {t : ℝ} {h' : Disk} (d : HasDerivAt h h' t) :
    HasDerivAt (fun u => exp (h u)) (exp (h t) * h') t :=
  (hasFDerivAt_exp (𝕂 := ℝ) (x := h t)).comp_hasDerivAt t d

end Disk

theorem atom_exp (e : ℂ) (f : Disk) : atom e f.exp = Complex.exp (atom e f) := by
  let m : Disk →+* ℂ :=
    { (atom e).toLinearMap.toAddMonoidHom with map_one' := rfl, map_mul' := fun _ _ => rfl }
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) m (atom e).continuous f
    (by simp [NormedSpace.expSeries_radius_eq_top])

theorem Disk.exp_zero : Disk.exp 0 = 1 :=
  atom_ext (fun _ _ => by rw [atom_exp,map_zero,Complex.exp_zero,atom_one])

theorem Disk.exp_add (f g : Disk) : (f + g).exp = f.exp * g.exp :=
  atom_ext (fun _ _ => by rw [atom_exp,map_add,Complex.exp_add,atom_mul,atom_exp,atom_exp])

/-- Weight a mass by a test. -/
def weight : Disk →L[ℂ] Mass →L[ℂ] Mass :=
  (ContinuousLinearMap.compL ℂ Disk Disk ℂ).flip.comp (ContinuousLinearMap.mul ℂ Disk)

theorem weight_apply (f : Disk) (n : Mass) (g : Disk) : weight f n g = n (f*g) := rfl

theorem weight_one (n : Mass) : weight 1 n = n :=
  ContinuousLinearMap.ext fun _ => by rw [weight_apply,one_mul]

theorem weight_weight (f g : Disk) (n : Mass) : weight f (weight g n) = weight (g*f) n :=
  ContinuousLinearMap.ext fun _ => by rw [weight_apply,weight_apply,weight_apply,mul_assoc]

theorem weight_atom (f : Disk) (e : ℂ) : weight f (atom e) = atom e f • atom e :=
  ContinuousLinearMap.ext fun _ => atom_mul e f _

theorem norm_weight_le (f : Disk) (n : Mass) : ‖weight f n‖ ≤ ‖f‖ * ‖n‖ := by
  rw [mul_comm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  rw [weight_apply,mul_assoc]
  exact (n.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le ..) (norm_nonneg _))

/-! ### Real structure -/

private theorem conj_dist (e : ℂ) : dist (conj e) 1.75 = dist e 1.75 := by
  convert Complex.dist_conj_conj e 1.75 using 2
  norm_num [map_ofNat]

theorem conj_K (he : e ∈ K) : conj e ∈ K := by
  rw [K,Metric.mem_closedBall,conj_dist]
  exact he

theorem cont_atom (f : Disk) : ContinuousOn (fun e => atom e f) K :=
  continuousOn_iff_continuous_domRestrict.mpr ((forget f).continuous.congr
    (fun e => (atom_eq f e.2).symm))

def mirrorFun (f : Disk) : Disk :=
  Disk.ofFun fun e => conj (atom (conj e) f)

private theorem mir (f : Disk) : ∀ e ∈ K,
    atom e (mirrorFun f) = conj (atom (conj e) f) := by
  apply Disk.ofFun_eq
  · exact Complex.continuous_conj.comp_continuousOn
      ((cont_atom f).comp Complex.continuous_conj.continuousOn fun _ => conj_K)
  · intro e he
    have h : conj e ∈ D := by rw [D,Metric.mem_ball,conj_dist]; exact he
    exact (differentiableAt_conj_conj_iff.mpr ((diff_atom h).clm_apply
      (differentiableAt_const f))).differentiableWithinAt

def mirror : Disk →L[ℝ] Disk :=
  LinearMap.mkContinuous
    (⟨⟨mirrorFun, fun _ _ => atom_ext fun e he => by
          rw [map_add, mir _ _ he, mir _ _ he, mir _ _ he, map_add,map_add]⟩,
      fun c f => atom_ext fun e he => by
        change atom e (mirrorFun (c • f)) = atom e (c • mirrorFun f)
        rw [← IsScalarTower.algebraMap_smul ℂ c f,
          mir _ _ he, ← IsScalarTower.algebraMap_smul ℂ c (mirrorFun f),
          map_smul, map_smul (atom _), mir _ _ he]
        simp⟩ : Disk →ₗ[ℝ] Disk)
    1 fun f => by
      rw [one_mul]
      exact atom_bound (mirrorFun f) fun _ he => by
        rw [mir _ _ he,Complex.norm_conj]; exact norm_atom_le _ _

theorem atom_mirror (he : e ∈ K) (f : Disk) :
    atom e (mirror f) = conj (atom (conj e) f) := mir f e he

theorem mirror_mul (f g : Disk) : mirror (f*g) = mirror f * mirror g :=
  atom_ext fun _ he => by simp only [atom_mul,atom_mirror he,map_mul]

theorem mirror_smul (c : ℂ) (f : Disk) : mirror (c • f) = conj c • mirror f :=
  atom_ext fun _ he => by rw [atom_mirror he,map_smul,map_smul (atom _),atom_mirror he]; simp

theorem mirror_one : mirror 1 = 1 :=
  atom_ext fun _ he => by rw [atom_mirror he,atom_one,atom_one,map_one]

theorem mirror_mirror (f : Disk) : mirror (mirror f) = f :=
  atom_ext fun _ he => by rw [atom_mirror he,atom_mirror (conj_K he)]; simp

theorem mirror_norm_le (f : Disk) : ‖mirror f‖ ≤ ‖f‖ :=
  atom_bound _ fun _ he => by rw [atom_mirror he,Complex.norm_conj]; exact norm_atom_le _ _

def flipFun (n : Mass) : Mass where
  toFun f := conj (n (mirror f))
  map_add' := by intros; rw [map_add,map_add,map_add]
  map_smul' := by intros; rw [mirror_smul,map_smul]; simp
  cont := Complex.continuous_conj.comp (n.continuous.comp mirror.continuous)

private theorem flipFun_apply (n : Mass) (f : Disk) : flipFun n f = conj (n (mirror f)) := rfl

def starMass : Mass →L[ℝ] Mass :=
  LinearMap.mkContinuous
    (⟨⟨flipFun, fun n m => ContinuousLinearMap.ext fun f => map_add (starRingEnd ℂ) _ _⟩,
      fun c n => ContinuousLinearMap.ext fun f => by
        change conj (c • n (mirror f)) = c • conj (n (mirror f))
        simp⟩ : Mass →ₗ[ℝ] Mass)
    1 fun n => by
      rw [one_mul]
      refine (flipFun n).opNorm_le_bound (norm_nonneg n) fun f => ?_
      rw [flipFun_apply,Complex.norm_conj]
      exact (n.le_opNorm _).trans (mul_le_mul_of_nonneg_left (mirror_norm_le _) (norm_nonneg n))

theorem starMass_apply (n : Mass) (f : Disk) : starMass n f = conj (n (mirror f)) := rfl

theorem starMass_atom (he : e ∈ K) : starMass (atom e) = atom (conj e) :=
  ContinuousLinearMap.ext fun _ => by rw [starMass_apply,atom_mirror he]; simp

theorem starMass_weight (f : Disk) (n : Mass) :
    starMass (weight f n) = weight (mirror f) (starMass n) :=
  ContinuousLinearMap.ext fun _ => by
    rw [starMass_apply,weight_apply,weight_apply,starMass_apply,mirror_mul,mirror_mirror]

theorem starMass_starMass (n : Mass) : starMass (starMass n) = n :=
  ContinuousLinearMap.ext fun _ => by
    rw [starMass_apply,starMass_apply,mirror_mirror]; simp

/-! ## Kinematic kernels

Energy variable `e` in the closed disk K; `q` with real part bigger than −.4.
-/

namespace Kernel

def Good (q : ℂ) := -(4/10) < q.re

def root (q e : ℂ) : ℂ := Complex.sqrt (e^2 + 2*q)

variable {q : ℂ}

theorem isOpen : IsOpen {q | Good q} := isOpen_lt continuous_const Complex.continuous_re

theorem zero : Good 0 := by unfold Good; norm_num

theorem bounds (he : e ∈ K) : 14/10 < e.re ∧ |e.im| ≤ 3/10 := by
  have h : ‖1.75 - e‖ ≤ 0.3 := by rw [← dist_eq_norm,dist_comm]; exact he
  have z := (Complex.re_le_norm _).trans h
  have y := (Complex.abs_im_le_norm _).trans h
  norm_num at z y
  exact ⟨by rarith [z], y⟩

theorem pos (he : e ∈ K) : 0 < e.re := lt_trans (by norm_num) (bounds he).1

theorem ne (he : e ∈ K) : e ≠ 0 := fun h => (pos he).ne (by rw [h]; rfl)

theorem real_pos (hq : Good q) (he : e ∈ K) : 0 < (e^2 + 2*q).re := by
  obtain ⟨a,b⟩ := bounds he
  rw [abs_le] at b
  simp [sq]
  rarith [show -(4/10) < q.re from hq, a, a*a, b.1*b.2]

private theorem sqrt_real_pos {z : ℂ} (h : 0 < z.re) : 0 < (Complex.sqrt z).re := by
  have r : 0 < Real.sqrt ((‖z‖ + z.re)/2) := by positivity
  rw [Complex.sqrt_eq_real_add_ite]
  split <;> simpa using r

theorem root_pos (hq : Good q) (he : e ∈ K) : 0 < (root q e).re :=
  sqrt_real_pos (real_pos hq he)

theorem root_ne (hq : Good q) (he : e ∈ K) : root q e ≠ 0 :=
  fun h => (root_pos hq he).ne (by rw [h]; rfl)

theorem plus_ne (hq : Good q) (he : e ∈ K) : e + root q e ≠ 0 := by
  have r : 0 < (e + root q e).re := add_pos (pos he) (root_pos hq he)
  exact fun h => r.ne (by rw [h]; rfl)

theorem root_sq (q e : ℂ) : (root q e)^2 = e^2 + 2*q := by
  rw [root,Complex.sqrt,← Complex.cpow_mul_nat]
  norm_num

theorem root_eq (hq : Good q) (he : e ∈ K) {a : ℂ}
    (ha : a^2 = e^2 + 2*q) (hp : 0 ≤ a.re) : root q e = a := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((root_sq q e).trans ha.symm) with h|h
  · exact h
  have r := root_pos hq he
  rw [h,Complex.neg_re] at r
  exact (r.not_ge (neg_nonpos.mpr hp)).elim

theorem root_zero (he : e ∈ K) : root 0 e = e :=
  root_eq zero he (by simp) (pos he).le

theorem conj_root (hq : Good q) (he : e ∈ K) :
    conj (root q e) = root (conj q) (conj e) := by
  symm
  apply root_eq (a := conj (root q e)) (show Good (conj q) from hq) (conj_K he) _ (root_pos hq he).le
  rw [← map_pow,root_sq,map_add,map_pow,map_mul,map_ofNat]

theorem diff_root (hq : Good q) (he : e ∈ K) :
    DifferentiableAt ℂ (Function.uncurry root) (q,e) :=
  (Complex.differentiableAt_sqrt (.inl (real_pos hq he))).comp
    (f := fun x : ℂ × ℂ => x.2^2 + 2*x.1) (q,e)
    ((differentiableAt_snd.pow 2).add (differentiableAt_fst.const_mul _))

def d (q : ℂ) : Disk := Disk.ofFun (fun e => root q e / e)

private theorem ok_d (q : ℂ) (hq : Good q) (e : ℂ) (he : e ∈ K) :
    DifferentiableAt ℂ (Function.uncurry (fun q e => root q e / e)) (q,e) :=
  (diff_root hq he).mul (differentiableAt_snd.inv (ne he))

theorem eval_d (hq : Good q) (he : e ∈ K) :
    atom e (d q) = root q e / e :=
  Disk.assemble_eq (U := {q | Good q}) ok_d hq e he

theorem diff_d (hq : Good q) : DifferentiableAt ℂ d q :=
  (Disk.assemble isOpen ok_d).differentiableAt (isOpen.mem_nhds hq)

def di (q : ℂ) : Disk := Disk.ofFun (fun e => e / root q e)

private theorem ok_di (q : ℂ) (hq : Good q) (e : ℂ) (he : e ∈ K) :
    DifferentiableAt ℂ (Function.uncurry (fun q e => e / root q e)) (q,e) :=
  differentiableAt_snd.mul ((diff_root hq he).inv (root_ne hq he))

theorem eval_di (hq : Good q) (he : e ∈ K) :
    atom e (di q) = e / root q e :=
  Disk.assemble_eq (U := {q | Good q}) ok_di hq e he

theorem diff_di (hq : Good q) : DifferentiableAt ℂ di q :=
  (Disk.assemble isOpen ok_di).differentiableAt (isOpen.mem_nhds hq)

def cc (q : ℂ) : Disk := Disk.ofFun (fun e => (e * root q e)⁻¹)

private theorem ok_cc (q : ℂ) (hq : Good q) (e : ℂ) (he : e ∈ K) :
    DifferentiableAt ℂ (Function.uncurry (fun q e => (e * root q e)⁻¹)) (q,e) :=
  (differentiableAt_snd.mul (diff_root hq he)).inv (mul_ne_zero (ne he) (root_ne hq he))

theorem eval_cc (hq : Good q) (he : e ∈ K) :
    atom e (cc q) = (e * root q e)⁻¹ :=
  Disk.assemble_eq (U := {q | Good q}) ok_cc hq e he

theorem diff_cc (hq : Good q) : DifferentiableAt ℂ cc q :=
  (Disk.assemble isOpen ok_cc).differentiableAt (isOpen.mem_nhds hq)

def dd (q : ℂ) : Disk := Disk.ofFun (fun e => (e * root q e)⁻¹ / (e + root q e)^2)

private theorem ok_dd (q : ℂ) (hq : Good q) (e : ℂ) (he : e ∈ K) :
    DifferentiableAt ℂ (Function.uncurry (fun q e => (e * root q e)⁻¹ / (e + root q e)^2)) (q,e) :=
  (ok_cc q hq e he).mul (((differentiableAt_snd.add (diff_root hq he)).pow 2).inv
    (pow_ne_zero _ (plus_ne hq he)))

theorem eval_dd (hq : Good q) (he : e ∈ K) :
    atom e (dd q) = (e * root q e)⁻¹ / (e + root q e)^2 :=
  Disk.assemble_eq (U := {q | Good q}) ok_dd hq e he

theorem diff_dd (hq : Good q) : DifferentiableAt ℂ dd q :=
  (Disk.assemble isOpen ok_dd).differentiableAt (isOpen.mem_nhds hq)

theorem d_zero : d 0 = 1 := atom_ext fun _ he => by
  rw [eval_d zero he,root_zero he,div_self (ne he),atom_one]

theorem di_zero : di 0 = 1 := atom_ext fun _ he => by
  rw [eval_di zero he,root_zero he,div_self (ne he),atom_one]

theorem d_mul_di (hq : Good q) : d q * di q = 1 := atom_ext fun _ he => by
  rw [atom_mul,eval_d hq he,eval_di hq he,atom_one]
  field_simp [ne he, root_ne hq he]

theorem d_sub_di (hq : Good q) : d q - di q = (2*q) • cc q := atom_ext fun e he => by
  rw [map_sub,map_smul,eval_d hq he,eval_di hq he,eval_cc hq he,smul_eq_mul]
  field_simp [ne he, root_ne hq he]
  linear_combination root_sq q e

theorem mirror_d (hq : Good q) : mirror (d q) = d (conj q) := atom_ext fun e he => by
  rw [atom_mirror he, eval_d hq (conj_K he), eval_d (show Good (conj q) from hq) he,
    map_div₀, conj_root hq (conj_K he)]
  simp

theorem mirror_di (hq : Good q) : mirror (di q) = di (conj q) := atom_ext fun e he => by
  rw [atom_mirror he, eval_di hq (conj_K he), eval_di (show Good (conj q) from hq) he,
    map_div₀, conj_root hq (conj_K he)]
  simp

theorem deriv_root (hq : Good q) (he : e ∈ K) :
    HasDerivAt (root · e) (root q e)⁻¹ q := by
  convert! (Complex.hasDerivAt_sqrt (.inl (real_pos hq he))).comp
    (h := fun z => e^2 + 2*z) q
    (((hasDerivAt_id' q).const_mul (2:ℂ)).const_add _) using 1
  rw [root,Complex.sqrt,show (-1:ℂ)/2 = -(2:ℂ)⁻¹ by ring, Complex.cpow_neg]
  ring

theorem deriv_d (hq : Good q) : HasDerivAt d (cc q) q := by
  have h := (diff_d hq).hasDerivAt
  suffices deriv d q = cc q from this ▸ h
  refine atom_ext fun e he => ((atom e).hasFDerivAt.comp_hasDerivAt q h).unique ?_
  rw [eval_cc hq he,mul_inv_rev]
  refine ((deriv_root hq he).mul_const _).congr_of_eventuallyEq ?_
  filter_upwards [isOpen.mem_nhds hq] with x hx using eval_d hx he

end Kernel

theorem plate_real {e : ℝ} (h : e ∈ Ioo 1.5 2) : (e : ℂ) ∈ D := by
  rw [D,Metric.mem_ball, show (1.75 : ℂ) = ((1.75 : ℝ) : ℂ) by norm_num,
    dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  obtain ⟨ha,hb⟩ := h
  norm_num at ha ⊢
  constructor <;> rarith [ha,hb]

/-- Band center energy. -/
def center : ℂ := ↑(Real.sqrt 3)

theorem center_mem : center ∈ K :=
  sub (plate_real ⟨by norm_num; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)⟩)

theorem conj_center : conj center = center := Complex.conj_ofReal _

theorem center_sq : center^2 = 3 := by rw [center, ← Complex.ofReal_pow, Real.sq_sqrt]; norm_num; norm_num

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter
