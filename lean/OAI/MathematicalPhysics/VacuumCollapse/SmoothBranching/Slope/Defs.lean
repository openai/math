module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManTendsMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Ray dynamics in slope coordinates

We work in a spacetime chart with coordinates `(t, x)`. Normalizing the
tangent by its (assumed nonvanishing) time component gives slope coordinates
`z = (x, dx/dt)`. In a temporal chart this works uniformly from timelike
through null rays, with no need to work in the null bundle. We always use
the evolution with maximal domain determined by C² metric regularity,
even when bounding it along trajectories of higher regularity.

* `evol`: geodesic evolution in these variables. Like all evolutions, its
  `flow` makes sense under the hypothesis `Lives`.
* `Stays` also requires that the ray stays spatially in a given set.
* `b`: timelikeness; negative norm-square of normalized tangent.
* `aff`: affine parameter anchored at the initial slice.
* `theta`: derivative of `aff` with respect to `t`.

These apply in particular to affine length, phase volume, Jacobi volumes
and the tip ray dynamics of Gd1/Ih. They also provide the return maps
used in Crease (Ik1). This module gives the interface; see later modules for implementations and the bridge to `Lor`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Matrix.Norms.Elementwise Topology

section

/-- Phase space on each slice. -/
abbrev Z := V 3 × V 3

/-- Spacetime position. -/
def pos (t : ℝ) (z : Z) : V 4 := tx t z.1

/-- Normalized tangent. -/
def vec (z : Z) : V 4 := tx 1 z.2

variable (g : V 4 → Mat 4 4)

def b (t : ℝ) (z : Z) : ℝ := -bil (g (pos t z)) (vec z) (vec z)

def gamma (t : ℝ) (z : Z) : V 4 := Coord.christApply g (pos t z) (vec z) (vec z)

def q (t : ℝ) (z : Z) : ℝ := gamma g t z 0

def rhs (p : ℝ × Z) : Z :=
  (p.2.2, -sp (gamma g p.1 p.2) + q g p.1 p.2 • p.2.2)

def evol : Evolution Z :=
  ode {p | Coord.IsMetricAt 2 g (pos p.1 p.2)} (rhs g)

abbrev Lives : ℝ → Z → ℝ → Prop := (evol g).Lives
abbrev flow : ℝ → Z → ℝ → Z := (evol g).flow

structure Stays (s : ℝ) (z : Z) (t : ℝ) (K : Set (V 3)) : Prop where
  lives : Lives g s z t
  mem : ∀ u ∈ uIcc s t, (flow g s z u).1 ∈ K

def theta (s : ℝ) (z : Z) (t : ℝ) : ℝ :=
  Real.exp (∫ u in s..t, q g u (flow g s z u))

def aff (s : ℝ) (z : Z) (t : ℝ) : ℝ := ∫ u in s..t, theta g s z u

/-- Unoriented spacelike-slice condition. -/
def SpacelikeTime (A : Mat 4 4) := ∀ v, bil A v v ≤ 0 → v 0 = 0 → v = 0

/-- Phase-space projection of an affine state (assuming nonzero time derivative). -/
def state (x v : V 4) : Z := (sp x, (v 0)⁻¹ • sp v)

/-- Coordinate affine-geodesic equation. -/
def Geo (x v : ℝ → V 4) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, Coord.IsMetricAt 2 g (x t) ∧
    HasDerivWithinAt x (v t) I t ∧
    HasDerivWithinAt v (-Coord.christApply g (x t) (v t) (v t)) I t

end

open Coord

/-- Convergence along a given ray. -/
def Along {ι : Type} (k : ℕ∞ω) (l : Filter ι) (f : ι → V 4 → Mat 4 4)
    (g : V 4 → Mat 4 4) (s : ℝ) (z : Z) (t : ℝ) : Prop :=
  ∀ u ∈ uIcc s t, TendsMetricAt k l f g (pos u (flow g s z u))

def Dflow (g : V 4 → Mat 4 4) (s : ℝ) (z : Z) (t : ℝ) : Z →L[ℝ] Z :=
  fderiv ℝ (fun w => flow g s w t) z

lemma flow_self (g : V 4 → Mat 4 4) (s : ℝ) (z : Z) : flow g s z s = z :=
  (evol g).flow_self s z

/-- Slope evolution API. For the generic flow API use `(evol_good g).flow_flow ...` etc.
Convenience wrappers on `Slope.Lives` below. -/
class API : Prop where
  evol_good (g) : (evol g).Good

  contDiff_pos {k} : ContDiff ℝ k (Function.uncurry pos)
  contDiff_vec {k} : ContDiff ℝ k vec
  contDiffAt_b {g k t z} :
    IsMetricAt k g (pos t z) → ContDiffAt ℝ k (Function.uncurry (b g)) (t, z)
  contDiffAt_q {g k t z} :
    IsMetricAt (k + 1) g (pos t z) → ContDiffAt ℝ k (Function.uncurry (q g)) (t, z)
  contDiffAt_rhs {g k t z} :
    IsMetricAt (k + 1) g (pos t z) → ContDiffAt ℝ k (rhs g) (t, z)

  tendsCAt_b {ι : Type} {l : Filter ι} {f g k t z} :
    TendsMetricAt k l f g (pos t z) →
    TendsCAt k l (fun i => Function.uncurry (b (f i))) (Function.uncurry (b g)) (t, z)
  tendsCAt_q {ι : Type} {l : Filter ι} {f g k t z} :
    TendsMetricAt (k + 1) l f g (pos t z) →
    TendsCAt k l (fun i => Function.uncurry (q (f i))) (Function.uncurry (q g)) (t, z)
  tendsCAt_rhs {ι : Type} {l : Filter ι} {f g k t z} :
    TendsMetricAt (k + 1) l f g (pos t z) → TendsCAt k l (fun i => rhs (f i)) (rhs g) (t, z)

  b_window (g a L t z) : b (window g a L) t z = (L ^ 2)⁻¹ * b g (a + t) z
  q_window {g a L t z} :
    L ≠ 0 → q (window g a L) t z = q g (a + t) z
  lives_window {g a L s z t} :
    L ≠ 0 → (Lives (window g a L) s z t ↔ Lives g (a + s) z (a + t))
  flow_window {g a L s z t} :
    L ≠ 0 → flow (window g a L) s z t = flow g (a + s) z (a + t)
  stays_window {g a L s z t K} :
    L ≠ 0 → (Stays (window g a L) s z t K ↔ Stays g (a + s) z (a + t) K)

  -- Methods on Lives
  deriv_pos {g s z t} : Lives g s z t →
    HasDerivAt (fun u => pos u (flow g s z u)) (vec (flow g s z t)) t
  deriv_vec {g s z t} : Lives g s z t →
    HasDerivAt (fun u => vec (flow g s z u))
      (-gamma g t (flow g s z t) + q g t (flow g s z t) • vec (flow g s z t)) t
  deriv_b {g s z t} : Lives g s z t →
    HasDerivAt (fun u => b g u (flow g s z u))
      (2 * q g t (flow g s z t) * b g t (flow g s z t)) t
  deriv_Dflow {g s z t} : Lives g s z t →
    HasDerivAt (Dflow g s z)
      ((fderiv ℝ (fun y => rhs g (t, y)) (flow g s z t)).comp (Dflow g s z t)) t
  contDiffAt_of {g s z t k} : Lives g s z t →
    (∀ u ∈ uIcc s t, IsMetricAt (k + 1) g (pos u (flow g s z u))) →
    k ≤ ∞ → ContDiffAt ℝ k (evol g).flowMap (s, z, t)

  tendsCAt {ι : Type} {l : Filter ι} {f g s z t} :
    Lives g s z t → Along 2 l f g s z t →
    TendsCAt 1 l (fun i => (evol (f i)).flowMap) (evol g).flowMap (s, z, t)
  eventually_lives {ι : Type} {l : Filter ι} {f g s z t} :
    Lives g s z t → Along 2 l f g s z t →
    ∀ᶠ p in l ×ˢ 𝓝 (s, z, t), p.2 ∈ (evol (f p.1)).flowSet

export API (evol_good contDiff_pos contDiff_vec contDiffAt_b contDiffAt_q contDiffAt_rhs
  tendsCAt_b tendsCAt_q tendsCAt_rhs b_window q_window lives_window flow_window stays_window)

namespace Along
variable {ι : Type} {l : Filter ι} {f : ι → V 4 → Mat 4 4} {g : V 4 → Mat 4 4}
  {k : ℕ∞ω} {s t u : ℝ} {z : Z}

lemma sub (h : Along k l f g s z t) (hu : u ∈ uIcc s t) : Along k l f g s z u :=
  fun v hv => h v (uIcc_subset_uIcc_left hu hv)

lemma reindex {κ : Type} {m : Filter κ} {a : κ → ι} (h : Along k l f g s z t)
    (ha : Tendsto a m l) :
    Along k m (fun j => f (a j)) g s z t :=
  fun u hu => (h u hu).reindex ha
end Along

lemma Dflow_self (g : V 4 → Mat 4 4) (s : ℝ) (z : Z) :
    Dflow g s z s = ContinuousLinearMap.id ℝ Z := by
  simp only [Dflow, flow_self]
  exact fderiv_id

lemma Dflow_window [API] {g : V 4 → Mat 4 4} {a L s t : ℝ} {z : Z} (h : L ≠ 0) :
    Dflow (window g a L) s z t = Dflow g (a + s) z (a + t) := by
  simp only [Dflow, flow_window h]

namespace Lives

export API (deriv_pos deriv_vec deriv_b deriv_Dflow contDiffAt_of
  tendsCAt eventually_lives)

variable {g : V 4 → Mat 4 4} {s t u : ℝ} {z : Z}

lemma symm (h : Lives g s z t) : Lives g t (flow g s z t) s :=
  Evolution.Lives.symm h

variable [API]

lemma refl (h : IsMetricAt 2 g (pos s z)) : Lives g s z s :=
  (evol_good g).lives_refl h

lemma start (h : Lives g s z t) : IsMetricAt 2 g (pos s z) :=
  (evol_good g).start h

lemma finish (h : Lives g s z t) : IsMetricAt 2 g (pos t (flow g s z t)) :=
  (evol_good g).finish h

lemma sub (h : Lives g s z t) (hu : u ∈ uIcc s t) : Lives g s z u :=
  (evol_good g).uIcc_life h hu

lemma trans (h : Lives g s z t) (h' : Lives g t (flow g s z t) u) : Lives g s z u :=
  (evol_good g).lives_trans h h'

lemma move (h : Lives g s z t) (h' : Lives g s z u) : Lives g t (flow g s z t) u :=
  ((evol_good g).lives_flow h).2 h'

lemma flow_flow (h : Lives g s z t) (h' : Lives g s z u) :
    flow g t (flow g s z t) u = flow g s z u :=
  (evol_good g).flow_flow h h'

lemma flow_back (h : Lives g s z t) : flow g t (flow g s z t) s = z :=
  (evol_good g).flow_back h

lemma eventually_slice (h : Lives g s z t) : ∀ᶠ w in 𝓝 z, Lives g s w t :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
    ((evol_good g).isOpen_flowSet.eventually_mem (x := (s, z, t)) h)

lemma deriv (h : Lives g s z t) :
    HasDerivAt (flow g s z) (rhs g (t, flow g s z t)) t :=
  ((evol_good g).sol_flow s z t h).2.hasDerivAt (((evol_good g).isOpen_life s z).mem_nhds h)

lemma contDiffAt (h : Lives g s z t) :
    ContDiffAt ℝ 1 (evol g).flowMap (s, z, t) :=
  h.contDiffAt_of (fun u hu => (h.sub hu).finish) (by simp)

lemma contDiffAt_slice (h : Lives g s z t) :
    ContDiffAt ℝ 1 (fun w => flow g s w t) z :=
  h.contDiffAt.comp z (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

lemma hasFDerivAt (h : Lives g s z t) :
    HasFDerivAt (fun w => flow g s w t) (Dflow g s z t) z :=
  (h.contDiffAt_slice.differentiableAt one_ne_zero).hasFDerivAt

lemma Dflow_flow (h : Lives g s z t) (h' : Lives g s z u) :
    (Dflow g t (flow g s z t) u).comp (Dflow g s z t) = Dflow g s z u := by
  have he : (fun w => flow g s w u) =ᶠ[𝓝 z] fun w => flow g t (flow g s w t) u := by
    filter_upwards [h.eventually_slice, h'.eventually_slice] with w hw hw'
    exact (hw.flow_flow hw').symm
  exact (((h.move h').hasFDerivAt.comp z h.hasFDerivAt).congr_of_eventuallyEq he).unique
    h'.hasFDerivAt

variable {ι : Type} {l : Filter ι} {f : ι → V 4 → Mat 4 4}
  {si ti : ι → ℝ} {zi : ι → Z}

lemma tendsCAt_slice (h : Lives g s z t) (ha : Along 2 l f g s z t)
    (hs : Tendsto si l (𝓝 s)) (ht : Tendsto ti l (𝓝 t)) :
    TendsCAt 1 l (fun i w => flow (f i) (si i) w (ti i)) (fun w => flow g s w t) z :=
  ((tendsCAt_const hs).prodMk (tendsCAt_id.prodMk (tendsCAt_const ht))).andThen (h.tendsCAt ha)

lemma tendsto_flow (h : Lives g s z t) (ha : Along 2 l f g s z t)
    (hs : Tendsto si l (𝓝 s)) (hz : Tendsto zi l (𝓝 z)) (ht : Tendsto ti l (𝓝 t)) :
    Tendsto (fun i => flow (f i) (si i) (zi i) (ti i)) l (𝓝 (flow g s z t)) :=
  (h.tendsCAt_slice ha hs ht).tendsto_apply hz

lemma tendsto_Dflow (h : Lives g s z t) (ha : Along 2 l f g s z t)
    (hs : Tendsto si l (𝓝 s)) (hz : Tendsto zi l (𝓝 z)) (ht : Tendsto ti l (𝓝 t)) :
    Tendsto (fun i => Dflow (f i) (si i) (zi i) (ti i)) l (𝓝 (Dflow g s z t)) :=
  ((h.tendsCAt_slice ha hs ht).fderiv_right (m := 0) le_rfl).tendsto_apply hz

end Lives

namespace Stays

variable {g : V 4 → Mat 4 4} {s t : ℝ} {z : Z} {K : Set (V 3)} (h : Stays g s z t K)
include h

lemma start : z.1 ∈ K := by
  simpa only [flow_self] using h.mem s left_mem_uIcc

lemma finish : (flow g s z t).1 ∈ K :=
  h.mem t right_mem_uIcc

lemma mono {K' : Set (V 3)} (hK : K ⊆ K') : Stays g s z t K' :=
  ⟨h.lives, fun u hu => hK (h.mem u hu)⟩

lemma sub [API] {u : ℝ} (hu : u ∈ uIcc s t) : Stays g s z u K :=
  ⟨h.lives.sub hu, fun v hv => h.mem v (uIcc_subset_uIcc_left hu hv)⟩

lemma along {ι : Type} {l : Filter ι} {f : ι → V 4 → Mat 4 4} {k : ℕ∞ω}
    (hf : ∀ u ∈ uIcc s t, ∀ x ∈ K, TendsMetricAt k l f g (tx u x)) :
    Along k l f g s z t :=
  fun u hu => hf u hu _ (h.mem u hu)

variable [API]

lemma symm : Stays g t (flow g s z t) s K := by
  refine ⟨h.lives.symm, fun u hu => ?_⟩
  rw [uIcc_comm] at hu
  rw [h.lives.flow_flow (h.lives.sub hu)]
  exact h.mem u hu

lemma trans {u : ℝ} (h' : Stays g t (flow g s z t) u K) : Stays g s z u K := by
  have hu := h.lives.trans h'.lives
  refine ⟨hu, fun v hv => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := t) hv with hv' | hv'
  · exact h.mem v hv'
  · rw [← h.lives.flow_flow (hu.sub hv)]
    exact h'.mem v hv'

lemma eventually_stays {ι : Type} {l : Filter ι} {f : ι → V 4 → Mat 4 4}
    (hK : IsOpen K) (ha : Along 2 l f g s z t) :
    ∀ᶠ p in l ×ˢ 𝓝 (s, z, t), Stays (f p.1) p.2.1 p.2.2.1 p.2.2.2 K := by
  let m := l ×ˢ 𝓝 (s, z, t)
  have hm : Tendsto Prod.snd m (𝓝 (s, z, t)) := tendsto_snd
  have hmem : ∀ᶠ p in m, ∀ u ∈ uIcc p.2.1 p.2.2.2, (flow (f p.1) p.2.1 p.2.2.1 u).1 ∈ K := by
    refine ev_uIcc hm.fst_nhds hm.snd_nhds.snd_nhds fun u hu => ?_
    have tt : Tendsto Prod.fst (m ×ˢ 𝓝 u) m := tendsto_fst
    have ht := (h.lives.sub hu).tendsto_flow ((ha.sub hu).reindex (tendsto_fst.comp tt))
      (hm.fst_nhds.comp tt) (hm.snd_nhds.fst_nhds.comp tt) tendsto_snd
    exact (ht.fst_nhds.eventually (hK.eventually_mem (h.mem u hu))).mono fun _ h _ => h
  filter_upwards [h.lives.eventually_lives ha, hmem] with p hp hp' using ⟨hp, hp'⟩

end Stays

/-- Compactness of causal rays. -/
class CompactAPI : Prop where
  bound {ι : Type} {l : Filter ι} {f : ι → V 4 → Mat 4 4} {g : V 4 → Mat 4 4}
    {s t} {K : Set (V 3)} :
    IsCompact K →
    (∀ u ∈ uIcc s t, ∀ x ∈ K, TendsMetricAt 2 l f g (tx u x)) →
    (∀ u ∈ uIcc s t, ∀ x ∈ K, SpacelikeTime (g (tx u x))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ u ∈ uIcc s t, ∀ z : Z, z.1 ∈ K → 0 ≤ b (f i) u z →
      ‖z‖ ≤ C ∧ b (f i) u z ≤ C ∧ |(f i (pos u z)).det| ≤ C
  stays_of_tendsto {ι : Type} {l : Filter ι} [l.NeBot]
    {f : ι → V 4 → Mat 4 4} {g : V 4 → Mat 4 4} {s t} {K : Set (V 3)} {zi z} :
    IsCompact K →
    (∀ u ∈ uIcc s t, ∀ x ∈ K, TendsMetricAt 2 l f g (tx u x)) →
    (∀ u ∈ uIcc s t, ∀ x ∈ K, SpacelikeTime (g (tx u x))) →
    Tendsto zi l (𝓝 z) →
    (∀ᶠ i in l, Stays (f i) s (zi i) t K ∧ 0 ≤ b (f i) s (zi i)) →
    Stays g s z t K

export CompactAPI (stays_of_tendsto)

/-- Reparameterization bridge between slope and affine formulations in a chart. -/
class GeoAPI : Prop where
  toSlope {g x v I s t} : Geo g x v I → uIcc s t ⊆ I → (∀ r ∈ uIcc s t, 0 < v r 0) →
    Lives g (x s 0) (state (x s) (v s)) (x t 0) ∧
    flow g (x s 0) (state (x s) (v s)) (x t 0) = state (x t) (v t) ∧
    theta g (x s 0) (state (x s) (v s)) (x t 0) = v s 0 / v t 0 ∧
    aff g (x s 0) (state (x s) (v s)) (x t 0) = v s 0 * (t - s)
  toGeo {g s z} {I : Set ℝ} {r c} :
    IsPreconnected I → (∀ t ∈ I, Lives g s z t) →
    (∀ t ∈ I, HasDerivWithinAt r (c * theta g s z t) I t) → 0 < c →
    ∃ x v, Geo g x v (r '' I) ∧ ∀ t ∈ I,
      x (r t) = pos t (flow g s z t) ∧
      v (r t) = (c * theta g s z t)⁻¹ • vec (flow g s z t)

  contDiffAt_state {k x v} :
    v 0 ≠ 0 → ContDiffAt ℝ k (Function.uncurry state) (x, v)
  pos_state (x v) : pos (x 0) (state x v) = x
  vec_state {v} (x) : v 0 ≠ 0 → vec (state x v) = (v 0)⁻¹ • v

export GeoAPI (toGeo contDiffAt_state pos_state vec_state)
namespace Geo
export GeoAPI (toSlope)
end Geo

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope
