module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PartOut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.GroupsSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality

/-!
# Splitting subspace gaps on reduction windows
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R : Arith} [Grouping R] {u : R.Place}
  {ι : Type} [Fintype ι] {v : ι → R.Place}

namespace Place.Groups

variable {a b : ℝ} {X : R.C}

theorem rk_eq_sum (h : u.Groups v) (S : Sb (u.reduce a b X)) :
    Ranked.rk S = ∑ i, Ranked.rk ((u.partOut (v i) a b X).push S) := by
  have hs := (u.isLocal_reduce a b X).of_monic S.incl_monic
  exact (h.api.sum_deg hs).symm.trans <| Finset.sum_congr rfl fun i _ =>
    (R.deg_iso ((h.sector i).iso_partOut S).some).symm

theorem gap_eq_sum (h : u.Groups v) (S T : Sb (u.reduce a b X)) :
    gap S T = ∑ i, gap ((u.partOut (v i) a b X).push S) ((u.partOut (v i) a b X).push T) := by
  rw [gap_eq, h.rk_eq_sum, h.rk_eq_sum T, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Mor.push_sup, gap_eq]

end Place.Groups

namespace Specialization.Groups

theorem gap_sp {zu : Specialization u} {zv : ∀ i, Specialization (v i)}
    (h : zu.Groups zv) (a b) (A : R.Bundle) (X Y : A.Cut) :
    gap (zu.sp a b A X) (zu.sp a b A Y) =
      ∑ i, gap ((zv i).sp a b A X) ((zv i).sp a b A Y) := by
  rw [h.1.gap_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h.2 i _ _ _ X, h.2 i _ _ _ Y]

end Specialization.Groups

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
