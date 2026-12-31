module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb

variable {S T : MobilePP ℝ} (f : S.NomEmb T) {a : Mat}

@[simp] theorem rk_app (p : S.pred a) : rk (f p) = rk p := f.len_app p

@[simp] theorem dist_app (p q : S.pred a) : dist (f p) (f q) = dist p q := by
  rw [T.dist_eq, S.dist_eq]
  unfold RawPP.Length.dist
  rw [← f.app_sup, ← f.app_inf, f.len_app, f.len_app]

@[simp] theorem gap_app (p q : S.pred a) : gap (f p) (f q) = gap p q := by
  rw [T.gap_eq, S.gap_eq]
  unfold RawPP.Length.gap
  rw [← f.app_inf, f.len_app, f.len_app]

theorem isometry : Isometry (f.app (X := a)) := Isometry.of_dist_eq f.dist_app

theorem continuous : Continuous (f.app (X := a)) := f.isometry.continuous

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
