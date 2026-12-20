module
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsPush
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox

/-!
# Range criterion for pushes of flags under lattice embeddings
-/

public section

open OAI.NumberTheory.HeckeWeil.AR Set

namespace OAI.NumberTheory.ShaFiniteness.Embed

variable {X Y : Type*} [Flags X] [Flags Y] {c : ℝ} {f : Obj X → Obj Y} (p : Embed c f)

include p

private lemma closed_range (hc : 0 < c) : IsClosed (range (push f : X → Y)) := by
  have ha : AntilipschitzWith ⟨(√c)⁻¹, by positivity⟩ (push f : X → Y) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    apply le_of_eq
    rw [← Real.sqrt_sq (show 0 ≤ dist (push f x : Y) (push f y) from dist_nonneg),
      p.dist_push_sq, Real.sqrt_mul hc.le, Real.sqrt_sq dist_nonneg]
    exact (inv_mul_cancel_left₀ (Real.sqrt_pos.2 hc).ne' _).symm
  exact ha.isClosed_range p.toPush.lipschitz_push.uniformContinuous

lemma mem_range_push_iff (y : Y) :
    y ∈ range (push f : X → Y) ↔ ∀ t, cut y t ∈ range f := by
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, rfl⟩ t
    rw [p.toPush.cut_push]
    exact mem_range_self _
  rcases p.nonneg.eq_or_lt with e|hc
  · refine ⟨0, cut_ext fun t => ?_⟩
    obtain ⟨z, hz⟩ := hy t
    rw [p.toPush.cut_push, ← hz, ← dist_eq_zero, p.dist_eq, ← e, zero_mul]
  apply (p.closed_range hc).mem_of_tendsto (Levels.tendsto_round_approx y)
  suffices h : ∀ g : Levels, g.round y ∈ range (push f : X → Y) from
    .of_forall fun _ => h _
  intro g
  choose a ha using fun i : Fin g.n => hy (g i.succ)
  have hm : Antitone a := by
    intro i j hij
    apply inf_eq_left.mp
    apply p.injective hc
    rw [p.inf, ha, ha]
    exact inf_eq_left.mpr (g.sample_anti y hij)
  refine ⟨g.flag a, ((g.supports_flag _).push p.toPush).ext (g.supports_round _) ?_⟩
  intro i
  rw [p.toPush.cut_push, g.cut_flag hm, g.cut_round, ha]

end OAI.NumberTheory.ShaFiniteness.Embed
