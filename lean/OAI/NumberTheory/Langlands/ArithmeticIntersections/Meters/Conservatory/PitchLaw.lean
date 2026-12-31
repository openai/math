module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.Voice
public import OAI.NumberTheory.Langlands.UFrame.Observe

/-!
# Means of observables; pitch law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes}

open _root_.MeasureTheory

namespace Conservatory

variable (c : Conservatory B) {Y : Type} [TopologicalSpace Y]

lemma obs_rep {g : ∀ s, c.space p s → Y} {G : c.Sky p → Y}
    (h : ∀ i, Tendsto (fun s => g s (i.rep s)) haze.f (𝓝 (G i))) :
    haze.ObsLim g G := by
  intro x
  refine (h (haze.cls x)).congr' ?_
  exact (UFrame.Germ.rep_cls x).mono fun s => congrArg (g s)

lemma obs_pitch :
    haze.ObsLim (fun s => ((c.X s).world p).eval) (fun i => (c.harp i).pitch) :=
  c.obs_rep fun i => (c.harp i).pitch_lim

private lemma samples_exist (s) : Nonempty (c.space p s) :=
  (c.means p s).nonempty

lemma bounded {g : ∀ s, c.space p s → ℝ} {G : c.Sky p → ℝ}
    (h : haze.ObsLim g G) : HasBound G ∧ (∀ᶠ s in haze.f, HasBound (g s)) := by
  have := c.samples_exist (p := p)
  obtain ⟨_,ev,lim⟩ := h.bounded
  exact ⟨.of_abs_le lim, ev.mono fun _ => HasBound.of_abs_le⟩

lemma mean_lim {g : ∀ s, c.space p s → ℝ} {G : c.Sky p → ℝ}
    (h : haze.ObsLim g G) :
    Tendsto (fun s => c.means p s (g s)) haze.f (𝓝 (c.mean p G)) := by
  rw [c.extends_law p G (c.bounded h).1 h.measurable.aemeasurable]
  exact h.integral _


lemma mean_pitch {f : (B.prime p).Eval → ℝ} (hf : Continuous f) :
    c.mean p (fun i => f (c.harp i).pitch) = ∫ e, f e ∂(B.prime p).law := by
  refine tendsto_nhds_unique (c.mean_lim (c.obs_pitch.comp hf)) ?_
  refine tendsto_const_nhds.congr' (.of_forall fun s => ?_)
  let w := (c.X s).world p
  change (∫ e, f e ∂(B.prime p).law) = (c.X s).μ p (f ∘ w.eval)
  have hc := hf.comp w.continuous_eval
  rw [(c.X s).extendsLaw p _ (isCompact_range hc).isBounded hc.measurable.aemeasurable,
    ← w.map_eval, integral_map w.continuous_eval.measurable.aemeasurable
      hf.aestronglyMeasurable]
  rfl

lemma mean_pitch_sq [HaveSys] {A : Row B.R.B} (x y : (B.prime p).Lat A.bdl) :
    c.mean p (fun i => dist ((c.harp i).pitch.pt x) ((c.harp i).pitch.pt y) ^ 2) =
      dist x.pt y.pt ^ 2 := by
  simp_rw [← Place.Lat.rep_pt]
  exact (c.mean_pitch (((B.prime p).sections.continuous_dist x.good_pt y.good_pt).pow 2)).trans
    ((B.prime p).sections.integral_dist_sq ..)

end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
