module

public import OAI.AlgebraicGeometry.Langlands.Betti.KData.Free.Kernel.Average
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section

/-!
Friedrichs smoothing argument, abstracting multiplier properties.
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData.Free

open Form _root_.MeasureTheory Set Filter Topology
open scoped ContDiff

variable {n : ℕ} {a : Form (V n)}

def grad : Form (V n) →ₗ[ℂ] Axis n → Space n :=
  LinearMap.pi fun i => std.inc.comp (deriv (vec i))

/-- Joint minimal graph for the coordinate derivatives. -/
def joint (n : ℕ) : Submodule ℂ (Space n × (Axis n → Space n)) :=
  ((compact _).map (std.inc.prod grad)).topologicalClosure

lemma joint_closed : IsClosed (joint n : Set (Space n × (Axis n → Space n))) :=
  isClosed_closure

lemma joint_test (ha : a.Compactly) : (std.inc a, grad a) ∈ joint n :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map.mpr ⟨a,ha,rfl⟩)

@[elab_as_elim]
lemma joint_induction {u : Space n} {v}
    {P : Space n → (Axis n → Space n) → Prop} (h : (u,v) ∈ joint n)
    (hc : IsClosed {x : Space n × (Axis n → Space n) | P x.1 x.2})
    (ht : ∀ a : Form (V n), a.Compactly → P (std.inc a) (grad a)) : P u v := by
  refine closure_minimal ?_ hc h
  rintro _ ⟨a,ha,rfl⟩
  exact ht a ha

def combine : (Axis n → Space n) →L[ℂ] Space n :=
  ∑ i, (std.wedge (fixed (Blade.cov (dual i)))).comp (ContinuousLinearMap.proj i)

lemma combine_grad (ha : a.Compactly) : combine (grad a) = std.inc (d a) := by
  rw [combine, sum_apply, d_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    std.wedge_inc (fixed_bounded _) (std.test (deriv_compact ha _))

lemma joint_weak {u : Space n} {v} (h : (u,v) ∈ joint n) : std.Weak u (combine v) := by
  refine joint_induction h (std.weak_closed.preimage
    (continuous_fst.prodMk (combine.continuous.comp continuous_snd))) fun a ha => ?_
  rw [combine_grad ha]
  exact std.weak_test ha

namespace Kernel
variable (k : Kernel n) {ε : ℝ}

lemma smooth (hε : ε ≠ 0) (u : Space n) :
    (k.avg ε u, fun i => k.D ε (vec i) u) ∈ joint n := by
  refine std.tests u (joint_closed.preimage ?_) fun a ha => ?_
  · exact (k.avg ε).continuous.prodMk (continuous_pi fun _ => (k.D ε _).continuous)
  let g (x : V n) := (T (ε • x) (std.inc a), fun i => T (ε • x) (grad a i))
  have hg : Continuous g := (continuous_orbit _ _).prodMk
    (continuous_pi fun i => continuous_orbit _ _)
  have hs (x) : g x ∈ joint n := by
    have he : g x = (std.inc (shift (ε • x) a), grad (shift (ε • x) a)) := by
      refine Prod.ext (T_inc (std.test ha) _) (funext fun i => ?_)
      change T _ (std.inc (deriv _ a)) = std.inc (deriv _ (shift _ a))
      rw [T_inc (std.test (deriv_compact ha _)), deriv_shift]
    rw [he]
    exact joint_test (shift_compact ha _)
  obtain ⟨z,hz,h⟩ := k.average_mem ε joint_closed hg hs
  refine Set.mem_of_eq_of_mem ?_ (show z ∈ (joint n : Set _) from hz)
  symm
  refine Prod.ext (h (ContinuousLinearMap.fst ℂ _ _) _ (fun _ => rfl)) (funext fun i => ?_)
  change z.2 i = k.D ε (vec i) (std.inc a)
  rw [k.D_test ε hε _ ha]
  exact h ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ _ _)) _ (fun _ => rfl)

lemma d_smooth (hε : ε ≠ 0) {u v : Space n} (h : std.Weak u v) :
    combine (fun i => k.D ε (vec i) u) = k.avg ε v :=
  (joint_weak (k.smooth hε u)).unique (k.weak ε h)

lemma Good.D_lim {k : Kernel n} (h : k.Good) (ha : a.Compactly) (v) :
    Tendsto (fun ε : ℝ => k.D ε v (std.inc a)) (𝓝[>] 0) (𝓝 (std.inc (deriv v a))) :=
  (h.tendsto _).congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (k.D_test ε (ne_of_gt hε) _ ha).symm)

end Kernel

structure RegularOp (σ : Module.End ℂ (Form (V n))) where
  fiber : std.Fiber σ
  coeff : V n → (Space n →L[ℂ] Space n)
  rule (v) {a} (ha : Form.Compactly a) :
    std.inc (deriv v (σ a)) =
      coeff v (std.inc a) + std.lift std σ (std.inc (deriv v a))
  lip : ∃ B : ℝ, 0 ≤ B ∧ ∀ t u,
    ‖std.lift std σ (T t u) - T t (std.lift std σ u)‖ ≤ B * ‖t‖ * ‖u‖

namespace RegularOp
variable {σ : Module.End ℂ (Form (V n))} (r : RegularOp σ)

lemma split {u : Space n} {v} (h : (u,v) ∈ joint n) :
    std.Min σ u (combine v)
      (combine fun i => r.coeff (vec i) u + std.lift std σ (v i)) := by
  refine joint_induction h ?_ fun a ha => ?_
  · apply std.closed_min σ <;> fun_prop
  have he : (fun i => r.coeff (vec i) (std.inc a) + std.lift std σ (grad a i)) =
      grad (σ a) := funext fun _ => (r.rule _ ha).symm
  rw [combine_grad ha, he, combine_grad (r.fiber.compact ha)]
  exact std.min_test σ ha

lemma comm {k : Kernel n} (hk : k.Good) (v : V n) (u : Space n) :
    Tendsto (fun ε : ℝ => std.lift std σ (k.D ε v u) - k.D ε v (std.lift std σ u))
      (𝓝[>] 0) (𝓝 (-(r.coeff v u))) := by
  refine std.tests u ?_ fun a ha => ?_
  · obtain ⟨B,hB,h⟩ := r.lip
    exact std.closed_strong (fun ε =>
      (std.lift std σ).comp (k.D ε v) - (k.D ε v).comp (std.lift std σ))
      _ (fun ε => k.D_comm ε v _ B hB h) (r.coeff v).continuous.neg
  simp_rw [r.fiber.inc (std.test ha)]
  have h := (((std.lift std σ).continuous.tendsto _).comp (hk.D_lim ha v)).sub
    (hk.D_lim (r.fiber.compact ha) v)
  rw [r.rule v ha, sub_add_eq_sub_sub_swap, sub_self, zero_sub] at h
  exact h

include r in
lemma friedrichs {u v w : Space n} (h : std.Weak u v)
    (g : std.Weak (std.lift std σ u) w) :
    std.Min σ u v w := by
  obtain ⟨k,hk⟩ := Kernel.exists_good n
  let F := std.lift std σ
  let err (ε : ℝ) (i : Axis n) :=
    r.coeff (vec i) (k.avg ε u) + (F (k.D ε (vec i) u) - k.D ε (vec i) (F u))
  have he : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hi := (((r.coeff (vec i)).continuous.tendsto _).comp (hk.tendsto u)).add
      (r.comm hk (vec i) u)
    rw [add_neg_cancel] at hi
    exact hi
  have hw : Tendsto (fun ε => combine (err ε) + k.avg ε w) (𝓝[>] 0) (𝓝 w) := by
    have ht := ((combine.continuous.tendsto _).comp he).add (hk.tendsto w)
    rw [map_zero, zero_add] at ht
    exact ht
  refine (std.min_closed σ).mem_of_tendsto
    ((hk.tendsto u).prodMk_nhds ((hk.tendsto v).prodMk_nhds hw)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  replace hε : ε ≠ 0 := ne_of_gt hε
  have e : err ε + (fun i => k.D ε (vec i) (F u)) =
      fun i => r.coeff (vec i) (k.avg ε u) + F (k.D ε (vec i) u) :=
    funext fun i => by simp [err, add_assoc]
  change std.Min σ (k.avg ε u) (k.avg ε v) (combine (err ε) + k.avg ε w)
  rw [← k.d_smooth hε h, ← k.d_smooth hε g, ← map_add, e]
  exact r.split (k.smooth hε u)

end RegularOp
end KData.Free
end OAI.AlgebraicGeometry.Langlands.Betti

/-!
Pointwise form operators of compact support are regular multipliers on the flat patch.
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData.Free

open Form _root_.MeasureTheory Set Filter Topology
open scoped ContDiff

variable {n : ℕ} {a : Form (V n)}

private lemma exists_lip {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, ‖f x - f y‖ ≤ B * ‖x - y‖ := by
  obtain ⟨B,hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  exact ⟨B,(norm_nonneg _).trans (hB 0), fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf.differentiable (by simp) z)
      (fun z _ => hB z) (mem_univ y) (mem_univ x)⟩

structure Localized (σ : Module.End ℂ (Form (V n))) : Prop where
  zero (a : Form (V n)) (x) : a.ev id x = 0 → (σ a).ev id x = 0
  compact : ∃ K, IsCompact K ∧ ∀ a, (σ a).supp ⊆ K

namespace Localized
variable (σ : Module.End ℂ (Form (V n)))

/-- Read off a matrix function using constant sections. -/
def mat (x : V n) : Blade n →L[ℝ] Blade n :=
  (((eval id x).toLinearMap.comp (σ.comp fixed)).restrictScalars ℝ).toContinuousLinearMap

lemma cd : ContDiff ℝ ∞ (mat σ) :=
  contDiff_clm_apply_iff.mpr fun v => smooth (σ (fixed v))

def diff (v : V n) := deriv v * σ - σ * deriv v

variable {σ}
variable (h : Localized σ)
include h

lemma mat_eq (a) (x : V n) : (σ a).ev id x = mat σ x (a.ev id x) := by
  have hb := h.zero (a - fixed (a.ev id x)) x (by rw [ev_sub, ev_fixed, sub_self])
  rw [map_sub, ev_sub] at hb
  exact sub_eq_zero.mp hb

lemma mat_compact : HasCompactSupport (mat σ) := by
  obtain ⟨K,hK,h⟩ := h.compact
  refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => ?_
  by_contra hn
  apply hx
  exact ContinuousLinearMap.ext fun v =>
    ev_zero_off (plot_id x) (fun hm => hn (h (fixed v) hm))

lemma diff_eq (v : V n) (a x) :
    (diff σ v a).ev id x = pd v (mat σ) x (a.ev id x) := by
  change (deriv v (σ a) - σ (deriv v a)).ev id x = _
  rw [ev_sub, ev_deriv, funext (h.mat_eq a), pd_apply _ (cd σ).contDiffAt (smooth a).contDiffAt,
    h.mat_eq (deriv v a), ev_deriv, add_sub_cancel_right]

lemma fiber : std.Fiber σ := by
  obtain ⟨B,hB⟩ := h.mat_compact.exists_bound_of_continuous (cd σ).continuous
  refine ⟨B,(norm_nonneg _).trans (hB 0),fun a x => ?_⟩
  rw [size, size, h.mat_eq]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))

lemma fiber_diff (v) : std.Fiber (diff σ v) := by
  have hc : Continuous (pd v (mat σ)) :=
    continuous_iff_continuousAt.mpr fun _ => (pd_cd _ (cd σ).contDiffAt).continuousAt
  obtain ⟨B,hB⟩ := (h.mat_compact.fderiv_apply ℝ v).exists_bound_of_continuous hc
  refine ⟨B,(norm_nonneg _).trans (hB 0),fun a x => ?_⟩
  rw [size, size, h.diff_eq]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))

lemma lip : ∃ B : ℝ, 0 ≤ B ∧ ∀ t u,
    ‖std.lift std σ (T t u) - T t (std.lift std σ u)‖ ≤ B * ‖t‖ * ‖u‖ := by
  obtain ⟨B,h0,hB⟩ := exists_lip (cd σ) h.mat_compact
  refine ⟨B,h0,fun t u => ?_⟩
  refine std.induction u (isClosed_le (by fun_prop) (by fun_prop)) fun a ha => ?_
  rw [h.fiber.inc ha, T_inc ha, h.fiber.inc (shift_sq ha _), T_inc (h.fiber.sq ha), ← map_sub,
    ← shift_norm ha t]
  refine std.norm_le (shift_sq ha _) (mul_nonneg h0 (norm_nonneg _)) fun x => ?_
  rw [size, size, ev_sub, h.mat_eq, ev_shift, ev_shift, h.mat_eq, ← sub_apply]
  have he := hB (x+t) x
  rw [add_sub_cancel_left, norm_sub_rev] at he
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

def regular (h : Localized σ) : RegularOp σ where
  fiber := h.fiber
  coeff v := std.lift std (diff σ v)
  rule v a ha := by
    rw [(h.fiber_diff v).inc (std.test ha), h.fiber.inc (std.test (deriv_compact ha v)),
      ← map_add, diff, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      sub_add_cancel]
  lip := h.lip

lemma min {u v w : Space n} (hu : std.Weak u v) (hw : std.Weak (std.lift std σ u) w) :
    std.Min σ u v w :=
  h.regular.friedrichs hu hw

end Localized
end KData.Free
end OAI.AlgebraicGeometry.Langlands.Betti
