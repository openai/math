module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Compact parameter integrals in charts

Differentiation under a compact integral; the integrated variable
also lives on a manifold.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {m n : ℕ} {N : Mfd n}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k r : ℕ∞ω}

section

variable {f : V m → N → E} {x : V m} {y : N}

/-- Joint regularity, in some chart of N. -/
private def LocalJoint (k : ℕ∞ω) (f : V m → N → E) (x : V m) (y : N) :=
  ∃ a : N, y ∈ (N.chart a).source ∧
    ContDiffAt ℝ k (fun p : V m × V n => f p.1 ((N.chart a).symm p.2)) (x, N.chart a y)

private theorem LocalJoint.cont (h : LocalJoint k f x y) :
    ContinuousAt (Function.uncurry f) (x,y) := by
  obtain ⟨a,ha,h⟩ := h
  let g (p : V m × N) := (p.1,N.chart a p.2)
  have hc : ContinuousAt g (x,y) :=
    continuousAt_fst.prodMk (((N.chart a).continuousAt ha).comp continuousAt_snd)
  refine (h.continuousAt.comp (f := g) (x := (x,y)) hc).congr ?_
  filter_upwards [continuousAt_snd ((N.chart a).open_source.mem_nhds ha)] with p hp
  exact congrArg (f p.1) ((N.chart a).left_inv hp)

private theorem LocalJoint.eventually (h : LocalJoint k f x y) (hk : k ≠ ∞) :
    ∀ᶠ p in 𝓝 (x,y), LocalJoint k f p.1 p.2 := by
  obtain ⟨a,ha,h⟩ := h
  have hc : ContinuousAt (fun p => (p.1,N.chart a p.2)) (x,y) :=
    continuousAt_fst.prodMk (((N.chart a).continuousAt ha).comp continuousAt_snd)
  filter_upwards [continuousAt_snd ((N.chart a).open_source.mem_nhds ha),
    hc (h.eventually hk)] with p hp h
  exact ⟨a,hp,h⟩

private theorem LocalJoint.slice (h : LocalJoint k f x y) :
    ContDiffAt ℝ k (fun u => f u y) x := by
  obtain ⟨a,ha,h⟩ := h
  let hm := h.comp x (contDiffAt_id.prodMk (contDiffAt_const (c := N.chart a y)))
  simpa only [Function.comp_def, id_eq, (N.chart a).left_inv ha] using hm

variable {s : Set N}

private def CompactJoint (s : Set N) (k : ℕ∞ω) (f : V m → N → E) (x : V m) :=
  ∀ y ∈ s, LocalJoint k f x y

namespace CompactJoint

private theorem mono (h : CompactJoint s k f x) (hr : r ≤ k) : CompactJoint s r f x := by
  intro y hy
  obtain ⟨a,ha,h⟩ := h y hy
  exact ⟨a,ha,h.of_le hr⟩

private theorem evt (h : CompactJoint s k f x) (hs : IsCompact s) (hk : k ≠ ∞) :
    ∀ᶠ u in 𝓝 x, CompactJoint s k f u :=
  hs.eventually_forall_of_forall_eventually (fun y hy => (h y hy).eventually hk)

private theorem diff (h : CompactJoint s k f x) (hr : r+1 ≤ k) :
    CompactJoint s r (fun u y => fderiv ℝ (fun t => f t y) u) x := by
  intro y hy
  obtain ⟨a,ha,h⟩ := h y hy
  refine ⟨a,ha,ContDiffAt.fderiv
    (f := fun p : V m × V n => fun u => f u ((N.chart a).symm p.2)) ?_ contDiffAt_fst hr⟩
  exact h.comp ((x, N.chart a y),x) (contDiffAt_snd.prodMk contDiffAt_fst.snd)

private theorem cont (h : CompactJoint s k f x) : ContinuousOn (f x) s :=
  fun y hy => ((h y hy).cont.comp (f := Prod.mk x)
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem bdd (h : CompactJoint s k f x) (hs : IsCompact s) :
    ∃ B, ∀ᶠ u in 𝓝 x, ∀ y ∈ s, ‖f u y‖ ≤ B := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn h.cont
  exact ⟨B+1, hs.eventually_forall_of_forall_eventually fun y hy =>
    (h y hy).cont.norm (ge_mem_nhds ((hB y hy).trans_lt (lt_add_one _)))⟩

variable [T2Space N] [MeasurableSpace N] [OpensMeasurableSpace N]
  {μ : Measure N} [IsFiniteMeasureOnCompacts μ]

private theorem int (h : CompactJoint s k f x) (hs : IsCompact s) :
    Integrable (f x) (μ.restrict s) :=
  h.cont.integrableOn_compact hs

private theorem continuous_int (h : CompactJoint s 0 f x) (hs : IsCompact s) :
    ContinuousAt (fun u => ∫ y in s, f u y ∂μ) x := by
  obtain ⟨B,hB⟩ := h.bdd hs
  have hm := ae_restrict_mem (μ := μ) hs.measurableSet
  exact continuousAt_of_dominated
    ((h.evt hs (by simp)).mono fun _ hu => (hu.int hs).1)
    (hB.mono fun _ hu => hm.mono hu)
    ((continuousOn_const (c := B)).integrableOn_compact hs)
    (hm.mono fun _ hy => (h _ hy).slice.continuousAt)

private theorem hasF (h : CompactJoint s 1 f x) (hs : IsCompact s) :
    HasFDerivAt (fun u => ∫ y in s, f u y ∂μ)
      (∫ y in s, fderiv ℝ (fun u => f u y) x ∂μ) x := by
  have hd := h.diff (r := 0) (by simp)
  have he := h.evt hs (by simp)
  obtain ⟨B,hB⟩ := hd.bdd hs
  have hm := ae_restrict_mem (μ := μ) hs.measurableSet
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun u y => fderiv ℝ (fun z => f z y) u)
    (he.and hB) (he.mono fun _ hu => (hu.int hs).1) (h.int hs) (hd.int hs).1
    (hm.mono fun _ hy _ hu => hu.2 _ hy)
    ((continuousOn_const (c := B)).integrableOn_compact hs)
    (hm.mono fun _ hy _ hu => ((hu.1 _ hy).slice.differentiableAt one_ne_zero).hasFDerivAt)

private theorem ind (hs : IsCompact s) (l : ℕ) (h : CompactJoint s l f x) :
    ContDiffAt ℝ l (fun u => ∫ y in s, f u y ∂μ) x := by
  induction l generalizing E with
  | zero =>
    rw [Nat.cast_zero] at *
    exact contDiffAt_zero.mpr ⟨_, h.evt hs (by simp),
      fun _ hu => (continuous_int hu hs).continuousWithinAt⟩
  | succ l ih =>
    rw [Nat.cast_succ] at *
    have hd := h.diff (r := l) le_rfl
    have h1 := h.mono (r := 1) le_add_self
    exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,
      ⟨_, h1.evt hs (by simp), fun _ hu => hasF hu hs⟩, ih hd⟩

private theorem joint_contDiffAt (h : CompactJoint s k f x) (hs : IsCompact s) (hk : k ≤ ∞) :
    ContDiffAt ℝ k (fun u => ∫ y in s, f u y ∂μ) x := by
  cases k using WithTop.recTopCoe with
  | top => simp at hk
  | coe r =>
    cases r using ENat.recTopCoe with
    | top => exact contDiffAt_infty.mpr fun l => ind hs l (h.mono (by exact_mod_cast (le_top : (l:ℕ∞) ≤ ⊤)))
    | coe l => exact ind hs l h

end CompactJoint
end

variable {M : Mfd m} {x : M} {s : Set N} {f : M → N → E}

private theorem joint_chart (hf : ∀ y ∈ s, CmAt (M ×ᵐ N) k (Function.uncurry f) (x,y))
    (a : M) (ha : x ∈ (M.chart a).source) :
    CompactJoint s k (f ∘ (M.chart a).symm) (M.chart a x) := by
  intro y hy
  have he : (x,y) ∈ ((M ×ᵐ N).chart (a,y)).source :=
    ⟨⟨ha,N.mem y⟩,trivial⟩
  have h := (hf y hy).chart_at he
  let g (p : V m × V n) := f ((M.chart a).symm p.1) ((N.chart y).symm p.2)
  let z := (M.chart a x,N.chart y y)
  change ContDiffAt ℝ k (g ∘ (vprod m n).symm) (vprod m n z) at h
  have heq : (g ∘ (vprod m n).symm) ∘ (vprod m n) = g :=
    funext fun p => congrArg g ((vprod m n).symm_apply_apply p)
  exact ⟨y,N.mem y,show ContDiffAt ℝ k g z from heq ▸ h.comp z (vprod m n).contDiff.contDiffAt⟩

variable [T2Space N] [MeasurableSpace N] [OpensMeasurableSpace N]
  {μ : Measure N} [IsFiniteMeasureOnCompacts μ]

public theorem cmAt_setIntegral_compact (hk : k ≤ ∞) (hs : IsCompact s)
    (hf : ∀ y ∈ s, CmAt (M ×ᵐ N) k (Function.uncurry f) (x,y)) :
    CmAt M k (fun x => ∫ y in s, f x y ∂μ) x :=
  ⟨fun a ha => contDiffWithinAt_univ.mpr
    ((joint_chart hf a ha).joint_contDiffAt hs hk)⟩

public theorem mderiv_setIntegral_compact (hs : IsCompact s)
    (hf : ∀ y ∈ s, CmAt (M ×ᵐ N) 1 (Function.uncurry f) (x,y)) :
    mderiv M (fun x => ∫ y in s, f x y ∂μ) x =
      ∫ y in s, mderiv M (fun x => f x y) x ∂μ := by
  unfold mderiv
  exact ((joint_chart hf x (M.mem x)).hasF hs).fderiv

public theorem mderiv_setIntegral_compact_apply (hs : IsCompact s)
    (hf : ∀ y ∈ s, CmAt (M ×ᵐ N) 1 (Function.uncurry f) (x,y)) (v) :
    mderiv M (fun x => ∫ y in s, f x y ∂μ) x v =
      ∫ y in s, mderiv M (fun x => f x y) x v ∂μ := by
  rw [mderiv_setIntegral_compact hs hf, ContinuousLinearMap.integral_apply]
  unfold mderiv
  exact ((joint_chart hf x (M.mem x)).diff (r := 0) (by simp)).int hs

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
