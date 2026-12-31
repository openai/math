module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero

-- end internal

/-!
# Smoothness and variations of tidal measurements

For a `Family` (Christoffels and curvature jointly C¹):

* Tidal readings along a geodesic are C¹ jointly in the metric
  parameter, launch point and frame, and travel time:
  `Family.isOpen_domain`, `Family.regular_readout`.
* Sensitivity (`Quiet.readout_limit`): in a limit of parameter
  variations where connection variations vanish locally uniformly,
  just vary the curvature at the endpoint (can ignore variations
  of geodesic and frame themselves).

Use geodesic frame flow. `variation_end` accounts for the flow variation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Set Filter Topology

open CAt.Extensions

-- begin internal

/-- State for carrying geodesic + frame, storing columns first. -/
abbrev State := X 4 × Mat 4

/-- RHS for the geodesic frame ODE. -/
def rhs (Γ : Arr3 4) (C : Mat 4) : State :=
  let M : Mat 4 := fun i j => ∑ a, Γ i a j * C 0 a
  (C 0, fun i => 0 - M.mv (C i))

theorem rhs_reg : ContDiff ℝ 1 (fun z : Arr3 4 × Mat 4 => rhs z.1 z.2) := by
  unfold rhs Mat.mv
  fun_prop

def field (G : X 4 → Mat 4) (_t : ℝ) (z : State) : State :=
  rhs (christ G z.1) z.2

-- end internal

section Field

variable {G : X 4 → Mat 4} {W W' : Set (X 4)} {x : X 4} {F : Mat 4}
  {t : ℝ} {γ : ℝ → X 4} {E : ℝ → Mat 4}

public theorem Carries.travels (h : Carries G W x F t γ E) : Travels G W x F t := ⟨_, _, h⟩

public theorem Carries.mono (h : Carries G W x F t γ E) (hsub : W ⊆ W') :
    Carries G W' x F t γ E :=
  { h with mem := fun _ hs => hsub (h.mem hs) }

-- begin internal

theorem carries_iff :
    Carries G W x F t γ E ↔
      γ 0 = x ∧ E 0 = F ∧ MapsTo γ (uIcc 0 t) W ∧
      ∀ s ∈ uIcc 0 t, HasDerivWithinAt (fun s => (γ s, (E s).tp))
        (field G s (γ s, (E s).tp)) (uIcc 0 t) s := by
  constructor
  · intro h
    refine ⟨h.start, h.frame, h.mem, fun s hs => ?_⟩
    exact (h.geodesic.deriv s hs).prodMk (hasDerivWithinAt_pi.mpr fun i => h.parallel i s hs)
  · rintro ⟨a, b, c, h⟩
    have h' (i : Fin 4) : Coord.Parallel G γ (fun s => (E s).col 0)
        (fun s => (E s).col i) (uIcc 0 t) := by
      intro s hs
      exact hasDerivWithinAt_pi.mp ((h s hs).hasFDerivWithinAt.snd) i
    exact ⟨a, b, c, ⟨fun s hs => (h s hs).hasFDerivWithinAt.fst, h' 0⟩, h'⟩

-- end internal

public theorem travels_zero (hx : x ∈ W) : Travels G W x F 0 := /-impl-/ by
  refine ⟨fun _ => x, fun _ => F, carries_iff.mpr ⟨rfl, rfl, fun _ _ => hx, ?_⟩⟩
  rw [uIcc_self]
  exact fun _ _ => HasFDerivWithinAt.singleton

public theorem Carries.shorter (h : Carries G W x F t γ E) {s : ℝ} (hs : s ∈ uIcc 0 t) :
    Carries G W x F s γ E := /-impl-/ by
  have sub := uIcc_subset_uIcc left_mem_uIcc hs
  rw [carries_iff] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1.mono_left sub, fun _ ha => (h.2.2.2 _ (sub ha)).mono sub⟩

-- begin internal

theorem sol_and_eq (h : Carries G W x F t γ E) (hr : COn 1 (christ G) W) :
    Ode.Flows (field G) 0 t (x, F.tp) ∧
      Ode.flow (field G) 0 t (x, F.tp) = (γ t, (E t).tp) := by
  have hs : Ode.Sol (field G) (fun s => (γ s, (E s).tp)) (uIcc 0 t) := by
    intro s hs
    refine ⟨Ode.regular_of_contDiffAt ?_ one_ne_zero, (carries_iff.mp h).2.2.2 s hs⟩
    have hi : ContDiffAt ℝ 1 id (s, γ s, (E s).tp) := contDiffAt_id
    exact ((hi.snd.fst.thenPost (hr _ (h.mem hs))).prodMk hi.snd.snd).thenPost rhs_reg.contDiffAt
  rw [← h.start, ← h.frame]
  exact ⟨hs.flows, hs.flow_eq⟩

-- end internal

/-- Uniqueness of the tidal readout in an open chart. (Doesn’t require openness if
regularity always means ambient regularity, as in `COn`.) -/
public theorem Carries.tidal_eq (h : Carries G W x F t γ E)
    (_ho : IsOpen W) (hr : COn 1 (christ G) W) :
    tidal G W x F t = reading G (γ t) (E t) := /-impl-/ by
  obtain ⟨_, _, h', hval⟩ := Classical.epsilon_spec
    (p := fun z => ∃ γ' E', Carries G W x F t γ' E' ∧ reading G (γ' t) (E' t) = z)
    ⟨_, γ, E, h, rfl⟩
  have e := congrArg (fun z : State => reading G z.1 z.2.tp)
    ((sol_and_eq h' hr).2.symm.trans (sol_and_eq h hr).2)
  exact hval.symm.trans e

end Field

/-- Project an array onto the tidal matrix. -/
public def projectTide (F : Mat 4) : Arr4 4 →L[ℝ] Mat 4 := /-impl-/
  LinearMap.toContinuousLinearMap {
    toFun := fun R i j => R.pull F 0 i 0 j
    map_add' R S := by funext i j; rw [Arr4.add_pull]; rfl
    map_smul' c R := by funext i j; rw [Arr4.smul_pull]; rfl
  }

public theorem projectTide_apply (F : Mat 4) (R : Arr4 4) :
    projectTide F R = fun i j => R.pull F 0 i 0 j := /-impl-/ by rfl

section Family

variable (B : Family)

-- begin internal

def traj (p : B.P) (x : X 4) (F : Mat 4) (t : ℝ) : State :=
  Ode.flow (field (B.g p)) 0 t (x, F.tp)

-- end internal

public theorem Family.regΓ_slice {p : B.P} (hp : p ∈ B.U) : COn 1 (christ (B.g p)) B.W := /-impl-/
  fun x hx => CAt.right (B.regΓ (p, x) ⟨hp, hx⟩)

-- begin internal

def obs (p : B.P) (z : State) : Mat 4 := reading (B.g p) z.1 z.2.tp

theorem obs_reg {p : B.P} (hp : p ∈ B.U) {z : State} (hz : z.1 ∈ B.W) :
    ContDiffAt ℝ 1 (Function.uncurry (obs B)) (p, z) := by
  have i : ContDiffAt ℝ 1 id (p, z) := contDiffAt_id
  have h : ContDiffAt ℝ 1 (fun q : B.P × State => riem (B.g q.1) q.2.1) (p, z) :=
    (i.fst.prodMk i.snd.fst).thenPost (B.regR (p, z.1) ⟨hp, hz⟩)
  unfold Function.uncurry obs reading Arr4.pull Arr4.eval Mat.col Mat.tp Mat.bil
  fun_prop

variable {B} {p : B.P} {x : X 4} {F : Mat 4} {t : ℝ}

theorem readout_eq (hp : p ∈ B.U) (h : B.Goes p x F t) :
    B.readout p x F t = obs B p (traj B p x F t) := by
  obtain ⟨γ, E, h⟩ := h
  rw [traj, (sol_and_eq h (B.regΓ_slice hp)).2]
  exact h.tidal_eq B.openW (B.regΓ_slice hp)

theorem goes_shorter (h : B.Goes p x F t) {s : ℝ} (hs : s ∈ uIcc 0 t) : B.Goes p x F s := by
  obtain ⟨γ, E, h⟩ := h
  exact ⟨_, _, h.shorter hs⟩

theorem goes_flow (hp : p ∈ B.U) (h : B.Goes p x F t) :
    Ode.Flows (field (B.g p)) 0 t (x, F.tp) ∧ (traj B p x F t).1 ∈ B.W := by
  obtain ⟨γ, E, h⟩ := h
  obtain ⟨hh, he⟩ := sol_and_eq h (B.regΓ_slice hp)
  rw [traj, he]
  exact ⟨hh, h.mem right_mem_uIcc⟩

theorem goes_of_flow (h : Ode.Flows (field (B.g p)) 0 t (x, F.tp))
    (hw : ∀ s ∈ uIcc 0 t, (traj B p x F s).1 ∈ B.W) : B.Goes p x F t := by
  refine ⟨fun s => (traj B p x F s).1, fun s => (traj B p x F s).2.tp,
    carries_iff.mpr ⟨?_, ?_, fun s hs => hw s hs, fun s hs => (h.sol s hs).2⟩⟩
  · rw [traj, Ode.flow_self]
  · rw [traj, Ode.flow_self]
    rfl

abbrev Query (B : Family) := B.P × X 4 × Mat 4 × ℝ

theorem traj_reg (hp : p ∈ B.U) (h : B.Goes p x F t) :
    ContDiffAt ℝ 1 (fun z : Query B => traj B z.1 z.2.1 z.2.2.1 z.2.2.2) (p, x, F, t) ∧
    ∀ᶠ z : Query B in 𝓝 (p, x, F, t),
      Ode.Flows (field (B.g z.1)) 0 z.2.2.2 (z.2.1, z.2.2.1.tp) := by
  have hh := Ode.contDiffAt_flow_param (k := 1) (v := fun q => field (B.g q))
    le_rfl (goes_flow hp h).1 fun r hr => by
      have hm := (goes_flow hp (goes_shorter h hr)).2
      have i : ContDiffAt ℝ 1 id (p, r, traj B p x F r) := contDiffAt_id
      have hc := (i.fst.prodMk i.snd.snd.fst).thenPost (B.regΓ (_, _) ⟨hp, hm⟩)
      exact (hc.prodMk i.snd.snd.snd).thenPost rhs_reg.contDiffAt
  have j : ContDiffAt ℝ 1 (fun z : Query B => (z.1, (0 : ℝ), z.2.2.2, z.2.1, z.2.2.1.tp))
      (p, x, F, t) := by
    unfold Mat.tp
    fun_prop
  exact ⟨j.thenPost hh.1, j.continuousAt.eventually hh.2⟩

-- end internal

public theorem Family.isOpen_domain (B : Family) : IsOpen B.domain := /-impl-/ by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨p, x, F, t⟩ ⟨hp, h⟩
  have w : ∀ᶠ z : Query B in 𝓝 (p, x, F, t),
      ∀ s ∈ uIcc 0 z.2.2.2, (traj B z.1 z.2.1 z.2.2.1 s).1 ∈ B.W := by
    apply eventually_all_uIcc continuousAt_const continuousAt_id.snd.snd.snd
    intro s hs
    have h' := goes_shorter h hs
    have j : ContinuousAt (fun z : Query B × ℝ => (z.1.1, z.1.2.1, z.1.2.2.1, z.2))
        ((p, x, F, t), s) := by
      fun_prop
    exact (j.thenPost (traj_reg hp h').1.continuousAt).fst.eventually
      (B.openW.eventually_mem (goes_flow hp h').2)
  filter_upwards [w, (traj_reg hp h).2, continuousAt_fst.eventually (B.openU.eventually_mem hp)]
    with z hw hf hu
  exact ⟨hu, goes_of_flow hf hw⟩

public theorem Family.regular_readout (B : Family) :
    COn 1 (fun z : B.P × X 4 × Mat 4 × ℝ =>
      B.readout z.1 z.2.1 z.2.2.1 z.2.2.2) B.domain := /-impl-/ by
  rintro ⟨p, x, F, t⟩ ⟨hp, h⟩
  have hh := (contDiffAt_id.fst.prodMk (traj_reg hp h).1).thenPost
    (obs_reg B hp (goes_flow hp h).2)
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [B.isOpen_domain.eventually_mem (show (p, x, F, t) ∈ B.domain from ⟨hp, h⟩)]
    with z hz
  exact readout_eq hz.1 hz.2

/-- Restriction of the chart domain. -/
@[expose] public def Family.restrict (B : Family) {V : Set (X 4)}
    (ho : IsOpen V) (hV : V ⊆ B.W) : Family :=
  { B with
    W := V
    openW := ho
    regΓ := fun z hz => B.regΓ z ⟨hz.1, hV hz.2⟩
    regR := fun z hz => B.regR z ⟨hz.1, hV hz.2⟩ }
end Family

section Limits

variable {ι : Type} {l : Filter ι}

public theorem eventually_all_of_compact {X : Type} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {p : ι → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, p z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ K, p i x := /-impl-/ by
  have u : ∀ᶠ z in l ×ˢ 𝓝ˢ K, p z.1 z.2 := hK.mem_prod_nhdsSet_of_forall h
  exact u.curry.mono fun i hi x hx => subset_of_mem_nhdsSet hi hx

variable {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

-- begin internal

theorem tendsto_integral {a b : ℝ} {g : ι → ℝ → E}
    (h : ∀ r ∈ uIcc a b, Tendsto (Function.uncurry g) (l ×ˢ 𝓝 r) (𝓝 0)) :
    Tendsto (fun i => ∫ r in a..b, g i r) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε / (|b - a| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hde : δ * |b - a| < ε := calc
    _ < δ * (|b - a| + 1) := by gcongr; simp
    _ = ε := div_mul_cancel₀ _ (by positivity)
  have hu : ∀ᶠ i in l, ∀ r ∈ uIcc a b, dist (g i r) 0 < δ :=
    eventually_all_of_compact isCompact_uIcc fun r hr => Metric.tendsto_nhds.mp (h r hr) δ hd
  simp only [dist_zero_right] at hu ⊢
  filter_upwards [hu] with i hi
  exact lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r hr => (hi r (uIoc_subset_uIcc hr)).le)) hde

theorem chain_state {v : P → E → F} {x : P → E} {p : P}
    (hx : DifferentiableAt ℝ x p)
    (hv : DifferentiableAt ℝ (Function.uncurry v) (p, x p)) (d : P) :
    fderiv ℝ (fun q => v q (x q)) p d =
      fderiv ℝ (v p) (x p) (fderiv ℝ x p d) + fderiv ℝ (fun q => v q (x p)) p d := by
  rw [add_comm]
  simpa using! fderiv_comp₂ v (a := id) hv differentiableAt_id hx d

-- end internal

public theorem Extensions.Filter.Tendsto.clm_apply_zero {a : E →L[ℝ] F} {u : ι → E →L[ℝ] F} {v : ι → E}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun i => u i (v i)) l (𝓝 0) := /-impl-/ by
  have h : ContinuousAt (fun z : (E →L[ℝ] F) × E => z.1 z.2) (a, 0) := by fun_prop
  simpa only [map_zero] using! h.tendsto.comp (hu.prodMk_nhds hv)

-- begin internal

open Control.Extensions

section Variation

variable [CompleteSpace E] {x : ℝ → P → E} {v : P → E → E} {p : P}

theorem variation {s : ℝ}
    (hx : CAt 1 (Function.uncurry x) (s, p))
    (hv : CAt 1 (Function.uncurry v) (p, x s p))
    (he : ∀ᶠ z : ℝ × P in 𝓝 (s, p),
      HasDerivAt (fun r => x r z.2) (v z.2 (x z.1 z.2)) z.1) (d : P) :
    HasDerivAt (fun r => fderiv ℝ (x r) p d)
      (fderiv ℝ (v p) (x s p) (fderiv ℝ (x s) p d) +
       fderiv ℝ (fun q => v q (x s p)) p d) s := by
  have hd : DifferentiableAt ℝ (x s) p := hx.right.diff1
  rw [← chain_state hd hv.diff1]
  have h := Ode.hasDerivAt_fderiv (g := fun r q => v q (x r q)) (joint_of_contDiffAt hx)
    (joint_of_contDiffAt ((contDiffAt_id.snd.prodMk hx).thenPost hv)) he
  exact ((ContinuousLinearMap.apply ℝ E d).hasFDerivAt.comp_hasDerivAt s h : _)

/-- For a family of solutions of ordinary differential equations,
if directional variations of the field itself tend to zero locally uniformly,
variations at the endpoint tend to zero too (fixed initial data at first order).
Proof: variation equation + Duhamel. -/
theorem variation_end {t : ℝ} {d : ι → P}
    (hx : ∀ s ∈ uIcc 0 t, CAt 1 (Function.uncurry x) (s, p))
    (hv : ∀ s ∈ uIcc 0 t, CAt 1 (Function.uncurry v) (p, x s p))
    (he : ∀ s ∈ uIcc 0 t, ∀ᶠ z : ℝ × P in 𝓝 (s, p),
      HasDerivAt (fun r => x r z.2) (v z.2 (x z.1 z.2)) z.1)
    (hi : fderiv ℝ (x 0) p = 0)
    (h : ∀ s ∈ uIcc 0 t, Tendsto
      (fun z : ι × ℝ => fderiv ℝ (fun q => v q (x z.2 p)) p (d z.1))
      (l ×ˢ 𝓝 s) (𝓝 0)) :
    Tendsto (fun i => fderiv ℝ (x t) p (d i)) l (𝓝 0) := by
  let A := fun s => fderiv ℝ (v p) (x s p)
  let g := fun i s => fderiv ℝ (fun q => v q (x s p)) p (d i)
  have hc s (hs : s ∈ uIcc 0 t) : CAt 0 (fun r => (p, x r p)) s :=
    contDiffAt_const.prodMk ((hx s hs).left.lower (by decide))
  have hA : Ode.Coeff A 0 t :=
    fun s hs => (hc s hs).thenPost ((hv s hs).fderiv_snd le_rfl)
  have eq (i) : fderiv ℝ (x t) p (d i) = ∫ s in (0 : ℝ)..t, Ode.prop A s t (g i s) := by
    have hg : ContinuousOn (g i) (uIcc 0 t) := by
      intro s hs
      have hh := (hc s hs).thenPost ((hv s hs).fderiv_fst le_rfl)
      exact (hh.continuousAt.clm_apply continuousAt_const).continuousWithinAt
    have e := hA.duhamel (f := fun r => fderiv ℝ (x r) p (d i)) hg.intervalIntegrable
      (fun s hs => (variation (hx s hs) (hv s hs) (he s hs) (d i)).hasDerivWithinAt)
    simpa only [hi, zero_apply, map_zero, zero_add] using e
  simp_rw [eq]
  apply tendsto_integral
  intro s hs
  have u : Tendsto (fun z : ι × ℝ => (z.2, t)) (l ×ˢ 𝓝 s) (𝓝 (s, t)) :=
    tendsto_snd.prodMk_nhds tendsto_const_nhds
  exact (((hA.mono hs right_mem_uIcc).continuousAt.tendsto.comp u).clm_apply_zero (h s hs) : _)

end Variation

-- end internal

/-- A chain rule for a varying family of parameter-dependent values,
all composed with a fixed C¹ function. -/
public theorem limit_post_zero {f : E → F} {a : E} {x : ι → P → E} {p : P} {d : ι → P}
    (hf : ContDiffAt ℝ 1 f a)
    (h : Tendsto (fun i => x i p) l (𝓝 a)) (hx : ∀ᶠ i in l, DifferentiableAt ℝ (x i) p)
    (hv : Tendsto (fun i => fderiv ℝ (x i) p (d i)) l (𝓝 0)) :
    Tendsto (fun i => fderiv ℝ (f ∘ x i) p (d i)) l (𝓝 0) := /-impl-/ by
  have hd := (hf.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp h
  refine (hd.clm_apply_zero hv).congr' ?_
  filter_upwards [hx, h.eventually (hf.eventually (by simp))] with i hi ha
  exact (hi.thenPost_apply (ha.differentiableAt one_ne_zero) (d i)).symm

end Limits

section ReadingVariation
open StableAttractors.Extensions Control.Extensions

variable {B : Family} {p : B.P} {x : X 4} {F : Mat 4} {t : ℝ}
  {ι : Type} {l : Filter ι} {d : ι → B.P}

/-- Directional variations of the connection tend to zero locally uniformly. -/
@[expose] public def Quiet (B : Family) (p : B.P) (l : Filter ι) (d : ι → B.P) : Prop :=
  ∀ y ∈ B.W, Tendsto (fun z : ι × X 4 =>
    fderiv ℝ (fun q => christ (B.g q) z.2) p (d z.1))
    (l ×ˢ 𝓝 y) (𝓝 0)

-- begin internal

theorem Quiet.field_small (h : Quiet B p l d) (hp : p ∈ B.U)
    (y : State) (hy : y.1 ∈ B.W) :
    Tendsto (fun z : ι × State => fderiv ℝ (fun q => field (B.g q) 0 z.2) p (d z.1))
      (l ×ˢ 𝓝 y) (𝓝 0) := by
  have hd (w : State) (hw : w.1 ∈ B.W) :
      DifferentiableAt ℝ (fun q => christ (B.g q) w.1) p :=
    CAt.diff1 (CAt.left (B.regΓ (p, w.1) ⟨hp, hw⟩))
  have hw : Tendsto (fun z : ι × State => z.2.1) (l ×ˢ 𝓝 y) (𝓝 y.1) :=
    (continuousAt_fst.tendsto.comp tendsto_snd : _)
  have hm := hw.eventually (B.openW.eventually_mem hy)
  refine (limit_post_zero (x := fun (z : ι × State) q => (christ (B.g q) z.2.1, z.2.2))
    (d := fun z => d z.1) (p := p) (a := (christ (B.g p) y.1, y.2))
    rhs_reg.contDiffAt ?_ ?_ ?_ : _)
  · exact (((B.regΓ_slice hp _ hy).continuousAt.tendsto.comp hw).prodMk_nhds
      (continuousAt_snd.tendsto.comp tendsto_snd) : _)
  · exact hm.mono fun z hz => (hd z.2 hz).prodMk (differentiableAt_const _)
  · have u := (h y.1 hy).comp (tendsto_fst.prodMk hw)
    refine (u.prodMk_nhds (tendsto_const_nhds (x := (0 : Mat 4)))).congr' ?_
    filter_upwards [hm] with z hz
    exact (((hd z.2 hz).hasFDerivAt.prodMk (hasFDerivAt_const z.2.2 p)).fderiv_apply (d z.1)).symm

theorem Quiet.traj_small (h : Quiet B p l d) (hp : p ∈ B.U) (hg : B.Goes p x F t) :
    Tendsto (fun i => fderiv ℝ (fun q => traj B q x F t) p (d i)) l (𝓝 0) := by
  have j (s) : ContDiffAt ℝ 1 (fun z : ℝ × B.P => (z.2, x, F, z.1)) (s, p) := by fun_prop
  refine variation_end (x := fun s q => traj B q x F s)
    (v := fun q => field (B.g q) 0) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact (j s).thenPost (traj_reg hp (goes_shorter hg hs)).1
  · intro s hs
    have i : ContDiffAt ℝ 1 id (p, traj B p x F s) := contDiffAt_id
    have hh := (i.fst.prodMk i.snd.fst).thenPost (B.regΓ (_, _)
      ⟨hp, (goes_flow hp (goes_shorter hg hs)).2⟩)
    exact (hh.prodMk i.snd.snd).thenPost rhs_reg.contDiffAt
  · intro s hs
    filter_upwards [(j s).continuousAt.eventually (traj_reg hp (goes_shorter hg hs)).2] with z hz
    exact hz.hasDerivAt
  · simp [traj]
  · intro s hs
    obtain ⟨hf, hm⟩ := goes_flow hp (goes_shorter hg hs)
    exact ((h.field_small hp _ hm).comp (tendsto_fst.prodMk
      (hf.hasDerivAt.continuousAt.tendsto.comp tendsto_snd)) : _)

-- end internal

/-- If connection variations vanish, only the curvature variation at the endpoint
survives in the derivative of the readout. -/
public theorem Quiet.readout_limit (h : Quiet B p l d) (hp : p ∈ B.U)
    {γ : ℝ → X 4} {E : ℝ → Mat 4} (hc : Carries (B.g p) B.W x F t γ E) {R : Arr4 4}
    (hr : Tendsto (fun i => fderiv ℝ (fun q => riem (B.g q) (γ t)) p (d i)) l (𝓝 R)) :
    Tendsto (fun i => fderiv ℝ (fun q => B.readout q x F t) p (d i))
      l (𝓝 (projectTide (E t) R)) := /-impl-/ by
  have hg : B.Goes p x F t := ⟨_, _, hc⟩
  have hm := (goes_flow hp hg).2
  let z := fun q => traj B q x F t
  have j : ContDiffAt ℝ 1 (fun q => (q, x, F, t)) p := by fun_prop
  have hz : DifferentiableAt ℝ z p :=
    ((j.thenPost (traj_reg hp hg).1).differentiableAt one_ne_zero : _)
  have ho := (obs_reg B hp hm).differentiableAt one_ne_zero
  have eq : (fun q => B.readout q x F t) =ᶠ[𝓝 p] (fun q => obs B q (z q)) := by
    have hw : (p, x, F, t) ∈ B.domain := ⟨hp, hg⟩
    filter_upwards [j.continuousAt.eventually (B.isOpen_domain.eventually_mem hw)]
      with q hq
    exact readout_eq hq.1 hq.2
  simp only [eq.fderiv_eq, chain_state hz ho]
  rw [← zero_add (projectTide _ _)]
  apply Tendsto.add
  · exact tendsto_const_nhds.clm_apply_zero (h.traj_small hp hg)
  · rw [show z p = _ from (sol_and_eq hc (B.regΓ_slice hp)).2]
    refine (((projectTide (E t)).continuous.tendsto R).comp hr).congr fun i => ?_
    have hh := CAt.diff1 (CAt.left (B.regR (p, γ t) ⟨hp, hc.mem right_mem_uIcc⟩))
    exact (fderiv_clm (projectTide (E t)) hh (d i)).symm

end ReadingVariation

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control
