module

public import OAI.NumberTheory.Langlands.BT.Limit

/-!
# Anchored differences in BT limits

Pairing a weak representative with strong anchors.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BT
open Filter Topology

variable {ι : Type*} {u : Ultrafilter ι}
    {X : ι → Type*} [∀ i, Zero (X i)] [∀ i, MetricSpace (X i)]
    [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)] [∀ i, BTMetric (X i)]
    {Y : Type*} [Zero Y] [MetricSpace Y]
    [Lattice Y] [Ranked Y] [BT Y] [BTMetric Y]
    {L : Limit u X Y} {x y z : ∀ i, X i} {p q r : Y}

/-- Differences of squared distances to strong anchors converge even for a weak point:
their residual contributions are identical. -/
theorem Limit.Rep.anchored (hx : L.Rep x p) (hy : L.Strong y q) (hz : L.Strong z r) :
    Tendsto (fun i => dist (x i) (y i) ^ 2 - dist (x i) (z i) ^ 2) u
      (𝓝 (dist p q ^ 2 - dist p r ^ 2)) := by
  obtain ⟨d, hd⟩ := hx.bounded.exists_tendsto_dist hy.rep.bounded
  obtain ⟨e, he⟩ := hx.bounded.exists_tendsto_dist hz.rep.bounded
  have h : √(d ^ 2 - dist p q ^ 2) = √(e ^ 2 - dist p r ^ 2) := by
    apply le_antisymm
    · simpa using hx.residual_triangle hz.rep hy.rep hd he (hz.tendsto_dist hy)
    · simpa using hx.residual_triangle hy.rep hz.rep he hd (hy.tendsto_dist hz)
  have h₂ := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hx.dist_le hy.rep hd) _)),
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hx.dist_le hz.rep he) _))] at h₂
  rw [show dist p q ^ 2 - dist p r ^ 2 = d ^ 2 - e ^ 2 by linarith]
  exact (hd.pow 2).sub (he.pow 2)

end OAI.NumberTheory.Langlands.BT
