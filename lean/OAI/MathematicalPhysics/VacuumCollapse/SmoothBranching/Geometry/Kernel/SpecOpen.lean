module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Openness of the short segment tests
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
  FastInstances FastInstances.Elementwise

local notation "X" => V 4
local notation "G" => X → Mat 4 4

variable {ι : Type*} {l : Filter ι}

variable {s : Scale} {z : X} {zi : ι → X} {m : ℕ}

private def pitch (s : Scale) := s.shiftRadius + 2 * s.η

private theorem pitch_le (hs : s.Good m) : pitch s ≤ s.reach := by
  unfold pitch Scale.reach
  rarith [hs.pairRadius_pos]

private theorem footprint (hs : s.Good m) {y v : X} {t : ℝ} (ht : t ∈ Icc 0 1)
    (hz : dist y z ≤ s.shiftRadius) (hv : ‖v‖ ≤ 2) :
    y + (t * s.η) • v ∈ Metric.closedBall z (pitch s) := by
  rw [Metric.mem_closedBall]
  refine (dist_triangle _ y z).trans ?_
  rw [dist_self_add_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg ht.1 hs.η_pos.le)]
  unfold pitch
  rarith [hz, ht.2 * hs.η_pos * norm_nonneg v, hv * hs.η_pos]

private theorem Stable.ev {fi : ι → X → ℝ} {f : X → ℝ}
    (h : Stable s z f) (hs : s.Good m) (hz : Tendsto zi l (𝓝 z))
    (hf : TendsCOn 0 l fi f (Metric.closedBall z (pitch s))) :
    ∀ᶠ i in l, Stable s (zi i) (fi i) := by
  let K := ({v : X | ‖v‖ ≤ 2 ∧ 1 ≤ ‖v‖} ×ˢ {u : X | ‖u‖ ≤ s.shiftRadius})
  have hK : IsCompact K := by
    have c (r) : IsCompact {x : X | ‖x‖ ≤ r} := by
      simpa [Metric.closedBall] using isCompact_closedBall (0 : X) r
    exact ((c _).inter_right (isClosed_le continuous_const continuous_norm)).prod (c _)
  suffices h' : ∀ᶠ i in l, ∀ p ∈ K,
      |mean s (fi i) p.1 (zi i + p.2) - mean s (fi i) p.1 (zi i)| < s.e by
    exact h'.mono fun _ hi v u h1 h2 h3 => hi (v, u) ⟨⟨h2, h1⟩, h3⟩
  refine hK.eventually_all fun p hp => ?_
  have aux {Y : ι → X × X → X} {y : X × X → X}
      (hy : TendsCAt 0 l Y y p) (hyz : dist (y p) z ≤ s.shiftRadius) :
      TendsCAt 0 l (fun i q => mean s (fi i) q.1 (Y i q))
        (fun q => mean s f q.1 (y q)) p := by
    refine TendsCAt.integral_unit (n := 0) (r := fun i (q, t) =>
      fi i (Y i q + (t * s.η) • q.1)) (r₀ := fun (q, t) =>
      f (y q + (t * s.η) • q.1)) ?_ (by simp)
    intro t ht
    have hcoord : TendsCAt 0 l (fun i a => Y i a.1 + (a.2 * s.η) • a.1.1)
        (fun a => y a.1 + (a.2 * s.η) • a.1.1) (p, t) :=
      (tendsCAt_fst.andThen hy).add ((tendsCAt_snd.mul tendsCAt_fixed).smul tendsCAt_fst.fst)
    exact hcoord.andThen (hf _ (footprint hs ht hyz hp.1.1))
  have hy := aux ((tendsCAt_const hz).add tendsCAt_snd) (by simpa using hp.2)
  have hx := aux (tendsCAt_const hz) (by simpa using hs.shiftRadius_pos.le)
  exact (hy.sub hx).tendsto.abs.eventually
    (gt_mem_nhds (h p.1 p.2 hp.1.2 hp.1.1 hp.2))

private theorem Single.ev {fi : ι → G} {f : G}
    (h : Single s z f) (hs : s.Good m) (hz : Tendsto zi l (𝓝 z))
    (hf : TendsCOn 50 l fi f (Metric.closedBall z s.reach)) :
    ∀ᶠ i in l, Single s (zi i) (fi i) := by
  have jet : TendsCAt 50 l (fun i x => fi i (zi i + s.r • x))
      (fun x => f (z + s.r • x)) 0 :=
    ((tendsCAt_const hz).add (tendsCAt_fixed.smul tendsCAt_id)).andThen
      (hf _ (by simpa using hs.reach_pos.le))
  have stab : ∀ᶠ i in l, ∀ j k, Stable s (zi i) (fun x => fi i x j k) :=
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      (h.stable j k).ev hs hz fun x hx =>
        ((hf x (Metric.closedBall_subset_closedBall (pitch_le hs) hx)).of_le
          (by simp)).matrix_elem j k
  have jb := (jet.tendsto_jnorm (k := 50) (by simp)).eventually (gt_mem_nhds h.jet)
  filter_upwards [stab, jb.curry] with i hi hji
  exact ⟨hji.self_of_nhds, hi⟩

private theorem tends_ricci {gi : ι → G} {g : G}
    (h : TendsCAt 52 l gi g z) (hd : (g z).det ≠ 0) :
    TendsCAt 50 l (fun i => Coord.ricci (gi i)) (Coord.ricci g) z := by
  let L : T4 4 →ₗ[ℝ] Mat 4 4 :=
    { toFun := fun t => Matrix.of fun a b => ∑ i, t i a i b
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  exact (h.riemannUp (k := 50) (by norm_num) hd).clm L.toContinuousLinearMap

/-- Local openness of the test under small changes in base point and in both metrics. -/
theorem Test.eventually {g₀ g₁ : G} {g₀i g₁i : ι → G}
    (h : Test s g₀ g₁ z) (hs : s.Good m) (hz : Tendsto zi l (𝓝 z))
    (h₀ : TendsCOn 52 l g₀i g₀ (Metric.closedBall z s.reach))
    (h₁ : TendsCOn 52 l g₁i g₁ (Metric.closedBall z s.reach))
    (hd : ∀ x ∈ Metric.closedBall z s.reach, (g₀ x).det ≠ 0 ∧ (g₁ x).det ≠ 0) :
    ∀ᶠ i in l, Test s (g₀i i) (g₁i i) (zi i) := by
  let fi := fun i => Kernel.osc s (g₀i i) (g₁i i)
  have hf : TendsCOn 50 l fi (Kernel.osc s g₀ g₁) (Metric.closedBall z s.reach) :=
    fun x hx => (tendsCAt_fixed.smul ((h₁ x hx).sub (h₀ x hx))).of_le (by norm_num)
  have hr : TendsCOn 50 l (fun i => ricDiff (g₀i i) (g₁i i))
      (ricDiff g₀ g₁) (Metric.closedBall z s.reach) :=
    fun x hx =>
      (tends_ricci (h₁ x hx) (hd x hx).2).sub (tends_ricci (h₀ x hx) (hd x hx).1)
  suffices hp : ∀ᶠ i in l, ∀ w ∈ Metric.closedBall (0 : X) s.pairRadius, ∀ a b c d,
      Stable s (zi i) (fun x => fi i x a b * fi i (x + w) c d) by
    filter_upwards [h.osc.ev hs hz hf, h.ric.ev hs hz hr, hp] with i hi hr hp
    exact ⟨hi, hr, fun w hw => hp w (by simpa using hw)⟩
  refine (isCompact_closedBall ..).eventually_all fun w hw => ?_
  simp only [Metric.mem_closedBall, dist_zero_right] at hw
  simp only [eventually_all]
  intro a b c d
  refine (h.pair w hw a b c d).ev hs (hz.comp tendsto_fst) ?_
  intro x hx
  have hy : x + w ∈ Metric.closedBall z s.reach := by
    rw [Metric.mem_closedBall] at hx ⊢
    refine (dist_triangle _ x _).trans ?_
    rw [dist_self_add_left]
    unfold pitch at hx
    unfold Scale.reach
    rarith [hx, hw]
  have hx' := hf x (Metric.closedBall_subset_closedBall (pitch_le hs) hx)
  exact (((hx'.reindex tendsto_fst).matrix_elem a b).mul
    (((tendsCAt_id.add (tendsCAt_const tendsto_snd)).andThen
      ((hf _ hy).reindex tendsto_fst)).matrix_elem c d)).of_le (by simp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
