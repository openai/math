module
public import OAI.NumberTheory.EllipticRank.Gate.Script
public import OAI.NumberTheory.EllipticRank.Gate.Bound

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Stage
variable (t : Stage) (r : Shard)

lemma vol_s : (t.S r).vol ≤ (t.I.G : ℝ)^2 := by
  rw [vol]
  gpay t [t.ratio_ge,t.ratio_le,t.width_ge,t.width_le] unfold [Dial.width]

lemma vol_pair_eq : (t.Pair r).vol = 2*(t.S r).vol := by
  rw [two_mul]
  exact Gems.Shape.vol_prod ..

lemma vol_pair : (t.Pair r).vol ≤ (t.I.G : ℝ)^3 := by
  rw [vol_pair_eq]
  gpay t [(t.S r).vol_nonneg,t.vol_s r]
