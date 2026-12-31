module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace
public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.MobileAction

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP

variable (S : MobilePP ℝ) (g : Sym) {a : Mat}

@[simp] theorem rk_smul (p : S.pred a) : rk (g • p) = rk p := S.len_smul g p

@[simp] theorem gap_smul (p q : S.pred a) : gap (g • p) (g • q) = gap p q := by
  rw [S.gap_eq, S.gap_eq]
  unfold RawPP.Length.gap
  rw [← S.smul_inf, S.len_smul, S.len_smul]

@[simp] theorem dist_smul (p q : S.pred a) : dist (g • p) (g • q) = dist p q := by
  rw [S.dist_eq, S.dist_eq]
  unfold RawPP.Length.dist
  rw [← S.smul_inf, ← S.smul_sup, S.len_smul, S.len_smul]

theorem isometry : Isometry (fun p : S.pred a => g • p) := Isometry.of_dist_eq (S.dist_smul g)

theorem isClosed_supports (s) : IsClosed {p : S.pred a | Supports s p} := by
  unfold Supports
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_eq (S.isometry f).continuous continuous_id

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP
