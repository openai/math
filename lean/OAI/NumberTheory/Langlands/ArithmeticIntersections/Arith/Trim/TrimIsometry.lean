module

public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Cut isometries for trimming
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim

open scoped Ac

variable {R T L : Arith}

public theorem sub_isometry_of_exact {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
    {g : AF C D} (ex : g.Exact) (eq : ∀ X, len D (g X) = len C X) (X) : Isometry (g.sub (X := X)) := by
  have sb (S : Sb X) : (len D).sb (g.sub S) = (len C).sb S :=
    ((len D).rk_monic (ex.map_monic S.incl_monic)).trans (eq S.obj)
  apply Isometry.of_dist_eq
  intro S T
  rw [Sb.dist_eq, Sb.dist_eq, Length.sbDist, Length.sbDist,
    ← ex.sub_sup, ← ex.sub_inf, sb, sb]

public theorem sub_isometry (m : R.Map L) (X) : Isometry (m.g.sub (X := X)) :=
  sub_isometry_of_exact m.exactG m.rank_eq X

public theorem push_isometry {C : Ac} [Abel C] [Measured C] {X Y} (i : IsoA (C := C) X Y) :
    Isometry i.hom.push := by
  apply Isometry.of_dist_eq
  intro S T
  exact le_antisymm (i.hom.dist_push_le ..)
    (by simpa only [i.hom_monic.pull_push] using i.hom.dist_pull_le (i.hom.push S) (i.hom.push T))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim
