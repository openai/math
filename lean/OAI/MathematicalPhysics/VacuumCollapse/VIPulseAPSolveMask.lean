module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StrongNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSmoothGlue

/-! # Truncation along a face with vanishing jets -/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

noncomputable section
namespace BlackHoleFormation.Pulse.AP

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Mask
open SmoothBranching

variable {ι : Type} {l : Filter ι}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : E} {S : Set E} {g : E → F} {n : ℕ}

private def Van (n : ℕ) (S : Set E) (g : E → F) (x : E) : Prop :=
  x ∈ frontier S → ∀ j ≤ n, iteratedFDeriv ℝ j g x = 0

private lemma val (h : Van n S g x) (hx : x ∈ frontier S) : g x = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ), norm_eq_zero]
  exact h hx 0 (Nat.zero_le _)

private lemma fd (h : Van (n + 1) S g x) : Van n S (fderiv ℝ g) x := by
  intro hx j hj
  rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, norm_eq_zero]
  exact h hx _ (Nat.succ_le_succ hj)

private lemma lim {w : ι → E} {f : ι → E → F} (hw : Tendsto w l (𝓝 x))
    (ht : Tendsto (fun i => f i (w i)) l (𝓝 (g x))) (h : Van n S g x) :
    Tendsto (fun i => S.indicator (f i) (w i)) l (𝓝 (S.indicator g x)) := by
  classical
  by_cases m : ∀ᶠ y in 𝓝 x, y ∈ S
  · rw [indicator_of_mem m.self_of_nhds]
    exact ht.congr' ((hw.eventually m).mono fun _ e => (indicator_of_mem e _).symm)
  by_cases k : ∀ᶠ y in 𝓝 x, y ∉ S
  · rw [indicator_of_notMem k.self_of_nhds]
    exact tendsto_const_nhds.congr'
      ((hw.eventually k).mono fun _ e => (indicator_of_notMem e _).symm)
  have z := val h ⟨mem_closure_iff_frequently.mpr k, mt mem_interior_iff_mem_nhds.mp m⟩
  rw [z] at ht
  rw [show S.indicator g x = 0 by simp [z]]
  exact ht.if' tendsto_const_nhds

private lemma ct (c : ContinuousAt g x) (h : Van n S g x) : ContinuousAt (S.indicator g) x :=
  lim (f := fun _ => g) tendsto_id c h

private lemma has (c : ContDiffAt ℝ (n + 1) g x) (h : Van (n + 1) S g x) :
    HasFDerivAt (S.indicator g) (S.indicator (fderiv ℝ g) x) x :=
  hasFDerivAt_indicator (c.differentiableAt (by simp)).hasFDerivAt
    fun m => ⟨val h m, val (fd h) m⟩

variable {f : ι → E → F}

private lemma core (t : TendsCAt n l f g x)
    (v : ∀ᶠ z in l ×ˢ 𝓝 x, Van n S (f z.1) z.2)
    (w : ∀ᶠ y in 𝓝 x, Van n S g y) :
    TendsCAt n l (fun i => S.indicator (f i)) (S.indicator g) x := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero] at t ⊢
    refine TendsCAt.zero (lim tendsto_snd t.tendsto w.self_of_nhds) ?_ ?_
    · filter_upwards [t.eventually_contDiffAt le_rfl (by simp), v] with z c h
      using ct c.continuousAt h
    · filter_upwards [t.contDiffAt.eventually (by simp), w] with y c h
      using ct c.continuousAt h
  | succ n ih =>
    rw [Nat.cast_succ] at t ⊢
    refine TendsCAt.succ_of_hasFDerivAt (lim tendsto_snd t.tendsto w.self_of_nhds) ?_ ?_
      (ih (t.fderiv_right le_rfl) (v.mono fun _ => fd) (w.mono fun _ => fd))
    · filter_upwards [t.eventually_contDiffAt le_rfl (by simp), v] with z c h using has c h
    · filter_upwards [t.contDiffAt.eventually (by simp), w] with y c h using has c h

public section
open SmoothBranching.Extensions

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.indicator (t : TendsCAt n l f g x)
    (v : ∀ᶠ z in l ×ˢ 𝓝 x, z.2 ∈ frontier S →
      ∀ j ≤ n, iteratedFDeriv ℝ j (f z.1) z.2 = 0)
    (w : ∀ᶠ y in 𝓝 x, y ∈ frontier S →
      ∀ j ≤ n, iteratedFDeriv ℝ j g y = 0) :
    TendsCAt n l (fun i => S.indicator (f i)) (S.indicator g) x :=
  core t v w

lemma Extensions.ContDiffAt.indicator_flat (c : ContDiffAt ℝ n g x)
    (w : ∀ᶠ y in 𝓝 x, y ∈ frontier S → ∀ j ≤ n, iteratedFDeriv ℝ j g y = 0) :
    ContDiffAt ℝ n (S.indicator g) x :=
  ((c.tendsCAt (l := pure ())).indicator (tendsto_snd.eventually w) w).contDiffAt

open Mask.Extensions

lemma Extensions.ContDiffAt.indicator_flat_infty (c : ContDiffAt ℝ ∞ g x)
    (w : ∀ᶠ y in 𝓝 x, y ∈ frontier S → ∀ j, iteratedFDeriv ℝ j g y = 0) :
    ContDiffAt ℝ ∞ (S.indicator g) x :=
  contDiffAt_infty.mpr fun n =>
    ((contDiffAt_infty.mp c) n).indicator_flat (w.mono fun _ h hy j _ => h hy j)

lemma eventually_indicator [l.NeBot] (t : ∀ᶠ y in 𝓝 x, TendsCAt n l f g y)
    (v : ∀ᶠ z in l ×ˢ 𝓝 x, z.2 ∈ frontier S →
      ∀ j ≤ n, iteratedFDeriv ℝ j (f z.1) z.2 = 0) :
    ∀ᶠ y in 𝓝 x, TendsCAt n l (fun i => S.indicator (f i)) (S.indicator g) y := by
  have w : ∀ᶠ y in 𝓝 x, Van n S g y := by
    filter_upwards [t, ((tendsto_snd.prodMk tendsto_fst).eventually v).curry] with y t v hy j hj
    exact tendsto_nhds_unique_of_eventuallyEq
      ((t.tendsto_jet j (Nat.cast_le.mpr hj)).comp (tendsto_id.prodMk tendsto_const_nhds))
      tendsto_const_nhds (v.mono fun _ e => e hy j hj)
  obtain ⟨p, hp, q, hq, e⟩ := eventually_prod_iff.mp v
  filter_upwards [t, hq.eventually_nhds, w.eventually_nhds] with y t v w
    using core t (eventually_prod_iff.mpr ⟨p, hp, q, v, e⟩) w

end
end Mask
end BlackHoleFormation.Pulse.AP

end

end OAI.MathematicalPhysics.VacuumCollapse
