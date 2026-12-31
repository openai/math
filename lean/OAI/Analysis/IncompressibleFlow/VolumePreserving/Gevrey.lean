module

public import OAI.Analysis.Calculus.Gevrey.Definition
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Definition
public import OAI.Analysis.Calculus.Gevrey.Calculus
import OAI.Analysis.Calculus.JetBounds.Basic

/-! # Gevrey volume motions

From joint local regularity to a uniform elementary motion bound.
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

public section

open Set Filter
open scoped Topology

namespace VolumePreserving.Motion

/-- Local Gevrey regularity of the motion in space-time. -/
@[expose] def IsGevrey (F : Motion) : Prop :=
  LocallyGevrey (Function.uncurry F)

variable {F G : Motion}

theorem IsGevrey.symm (h : F.IsGevrey) : F.symm.IsGevrey :=
  LocallyGevrey.inverseParam h (fun t => (F.bijective t).surjective)
    (fun _ _ => invertible_det (by rw [F.det]; exact one_ne_zero)) (fun _ => F.left_inv _)

theorem IsGevrey.trans (h : F.IsGevrey) (g : G.IsGevrey) : (F.trans G).IsGevrey :=
  fun p => (gevreyAt_fst.prodMk (h p)).post (g _)

theorem IsGevrey.reparam (h : F.IsGevrey) {φ : ℝ → ℝ} (hφ : LocallyGevrey φ) :
    (F.reparam φ hφ.contDiff).IsGevrey :=
  fun p => ((gevreyAt_fst.post (hφ p.1)).prodMk gevreyAt_snd).post (h _)

theorem IsGevrey.velocity (h : F.IsGevrey) : LocallyGevrey (Function.uncurry F.velocity) := by
  intro p
  unfold Function.uncurry Motion.velocity
  refine GevreyAt.deriv ?_ gevreyAt_fst
  exact (gevreyAt_snd.prodMk ((gevreyAt_fst (p := (p, p.1))).post (h.symm p))).post (h _)

section Bounds

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {A : Set P} {S : Set R3}

private theorem family_fwd (hA : IsCompact A) (hS : IsCompact S)
    {f : P → ℝ × R3 → R3}
    (hf : GevreyOn (Function.uncurry f) (A ×ˢ (Icc 0 2 ×ˢ S))) :
    ∀ᶠ B : ℝ in atTop, ∀ p ∈ A, ∀ F : Motion, F.IsMove → F.SupportedIn S →
      Function.uncurry F = f p → ∀ k q, JetBoundAt k 2 (1 / B) F.disp q B := by
  let D := fun q : P × ℝ × R3 => f q.1 q.2 - q.2.2
  have hg : GevreyOn D (A ×ˢ (Icc 0 2 ×ˢ S)) :=
    fun q hq => (hf q hq).sub gevreyAt_snd.snd
  filter_upwards [hg.eventually_jetOn (hA.prod (isCompact_Icc.prod hS)),
    eventually_ge_atTop 0] with B h hB p hp F hm hs he k q
  rw [one_div]
  refine JetBoundOn.frozen ?_ hB hS.isClosed ?_ ?_ q
  · have hd : F.disp = fun y => D (p, y) := by
      exact congrArg (fun f x => f x - x.2) he
    rw [hd]
    exact fun y hy => (h k (p, y) ⟨hp, hy⟩).slice_right
  · rintro y (h | h)
    · simp [disp, hm.start _ h.le]
    · simp [disp, hs _ _ h]
  · intro y hy
    simp [disp, hm.stop _ hy.le]

/-- Uniform bounds from Gevrey extensions in the parameter. -/
theorem eventually_family_bound (hA : IsCompact A) (hS : IsCompact S)
    {f g : P → ℝ × R3 → R3}
    (hf : GevreyOn (Function.uncurry f) (A ×ˢ (Icc 0 2 ×ˢ S)))
    (hg : GevreyOn (Function.uncurry g) (A ×ˢ (Icc 0 2 ×ˢ S))) :
    ∀ᶠ B in atTop, 1 ≤ B ∧ ∀ p ∈ A, ∀ F : Motion, F.IsMove → F.SupportedIn S →
      Function.uncurry F = f p → Function.uncurry F.symm = g p → F.Bound B := by
  filter_upwards [eventually_ge_atTop 1, family_fwd hA hS hf, family_fwd hA hS hg]
    with B hB h h'
  exact ⟨hB, fun p hp F hm hs hf hg =>
    ⟨hB, h p hp F hm hs hf, h' p hp _ hm.symm hs.symm hg⟩⟩

theorem IsMove.eventually_bounded (h : F.IsMove) (hg : F.IsGevrey)
    (hs : ∃ S, IsCompact S ∧ F.SupportedIn S) :
    ∀ᶠ B in atTop, F.Bound B ∧ F.SupportedIn (Metric.closedBall 0 B) := by
  obtain ⟨S, hS, hs⟩ := hs
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall 0
  filter_upwards [eventually_family_bound (f := fun _ => Function.uncurry F)
    (g := fun _ => Function.uncurry F.symm)
    (isCompact_singleton (x := (0 : ℝ))) hS
    (fun _ _ => gevreyAt_snd.post (hg _)) (fun _ _ => gevreyAt_snd.post (hg.symm _)),
    eventually_ge_atTop r] with B hb hB
  exact ⟨hb.2 0 rfl F h hs rfl rfl, hs.mono (hr.trans (Metric.closedBall_subset_closedBall hB))⟩

theorem IsMove.exists_bound (h : F.IsMove) (hg : F.IsGevrey)
    (hS : IsCompact S) (hs : F.SupportedIn S) :
    ∃ B, F.Bound B := by
  obtain ⟨B, hb, -⟩ := (h.eventually_bounded hg ⟨S, hS, hs⟩).exists
  exact ⟨B, hb⟩

end Bounds
end VolumePreserving.Motion

end

end OAI.Analysis.IncompressibleFlow
