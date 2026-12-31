module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidJet
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.JetBound.RapidExp
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Subsequence compactness of rapid jets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open Filter
open scoped Topology

private def LipBox (E : Type*) [NormedAddCommGroup E] (c : ℝ) : Set (ℝ → E) :=
  {f | (∀ x, ‖f x‖ ≤ c) ∧ ∀ x y, dist (f x) (f y) ≤ c * dist x y}

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

private theorem box_compact {c : ℝ} (hc : 0 ≤ c) :
    IsCompact {f : C(ℝ,E) | (f : ℝ → E) ∈ LipBox E c} := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · suffices h : ContinuousMap.toFun '' {f : C(ℝ,E) | (f : ℝ → E) ∈ LipBox E c}
        = LipBox E c by
      rw [h]
      have closed : IsClosed (LipBox E c) := by
        simp only [LipBox, Set.ofPred_and, Set.ofPred_forall]
        exact IsClosed.inter
          (isClosed_iInter fun x => isClosed_le (continuous_apply x).norm continuous_const)
          (isClosed_iInter fun x => isClosed_iInter fun y =>
            isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const)
      refine (isCompact_univ_pi (fun _ => isCompact_closedBall (0 : E) c)).of_isClosed_subset
        closed ?_
      intro f hf x
      simpa using hf.1 x
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩; exact hg
    · intro hf
      have lip : LipschitzWith ⟨c, hc⟩ f := LipschitzWith.of_dist_le_mul hf.2
      exact ⟨⟨f, lip.continuous⟩, hf, rfl⟩
  · refine Metric.equicontinuous_of_continuity_modulus (fun r => c*r)
      (by simpa using (continuous_id.tendsto (0:ℝ)).const_mul c) _ ?_
    exact fun x y i => i.2.2 x y

variable [NormedSpace ℝ E] {w : ℝ → ℝ} {c : ℕ → ℝ}

theorem JetBound.subseq {f : ℕ → ℝ → E} (hw : 0 ≤ w)
    (hf : ∀ j n, JetBound w j (f n) (c j)) :
    ∃ g : ℝ → E, (∀ j, JetBound w j g (c j)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ x, Tendsto (fun n => f (φ n) x) atTop (𝓝 (g x)) := by
  let F (n k : ℕ) : C(ℝ,E) :=
    ⟨iteratedDeriv k (f n), ((hf (k+1) n).derivative).smooth.continuous⟩
  have hb (n k : ℕ) : (F n k : ℝ → E) ∈ LipBox E (c (k+1)) := by
    have h : JetBound 0 1 (F n k) (c (k+1)) := (hf (k+1) n).derivative.relax hw
    exact ⟨fun x => by simpa using h.atom x, fun x y => by simpa [dist_eq_norm] using h.lip x y⟩
  obtain ⟨G, _, φ, hφ, hG⟩ :=
    (isCompact_univ_pi (fun k => box_compact (E := E) (hf (k+1) 0).nonneg)).tendsto_subseq
      (x := F) (fun n k _ => hb n k)
  have hul k : TendstoLocallyUniformlyOn (fun n x => iteratedDeriv k (f (φ n)) x)
      (G k) atTop Set.univ :=
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      (tendsto_pi_nhds.mp hG k)).tendstoLocallyUniformlyOn
  have pt k x : Tendsto (fun n => iteratedDeriv k (f (φ n)) x) atTop (𝓝 (G k x)) :=
    (hul k).tendsto_at (Set.mem_univ x)
  have ch : ChainJet (fun k => (G k : ℝ → E)) := by
    intro k x
    refine hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ (hul (k+1)) ?_
      (fun y _ => pt k y) (Set.mem_univ x)
    exact Eventually.of_forall (fun n y _ => chainJet_iteratedDeriv (hf k (φ n)).smooth k y)
  refine ⟨G 0, fun j => ch.bound (fun k hk x => ?_), φ, hφ, fun x => by simpa using pt 0 x⟩
  exact le_of_tendsto' ((pt k x).norm.const_mul (exp (w x))) (fun n => (hf j (φ n)).est hk x)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
