module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Maps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Bundle projection helpers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith}

structure Projection (A B : R.Bundle) (f : Mor A.obj B.obj) (K : A.Cut) : Prop where
  epic : f.Epic
  ker : (A.map B f).ker = K

namespace Projection

variable {A B C D : R.Bundle} {f : Mor A.obj B.obj} {K : A.Cut}
variable (h : Projection A B f K)
include h

theorem gen : (A.map B f).Epic := Bundle.epic_map _ _ h.epic

theorem rank : B.rank = A.rank - rk K := by
  have g := (A.map B f).gap_gc ⊤ ⊥
  rw [Mor.push_top, h.gen.range, Mor.pull_bot, h.ker, gap_eq, gap_eq,
    top_sup_eq, top_sup_eq, Sb.rk_bot, sub_zero, Sb.rk_top, Sb.rk_top] at g
  exact g


theorem rational : A.Rational K := h.ker ▸ A.rational_ker B f

theorem degree : B.deg = A.deg - A.rd K := by
  rw [← h.ker, (A.rational_ker B f).rd_eq, Bundle.sat_ker, eq_sub_iff_add_eq, add_comm]
  exact (R.deg_exact ⟨Sb.incl_monic _, f.exact_ker, h.epic⟩).symm

theorem desc {g : Mor A.obj C.obj} (hk : K ≤ (A.map C g).ker) :
    f ≫ₐ Fuse.desc f g = g := by
  have wk : f.ker ≤ g.ker := by
    rw [← A.sat_ker B, ← A.sat_ker C, h.ker]
    exact (h.rational.sat_le_sat (A.rational_ker C g)).mpr hk
  rw [Fuse.desc, dite_eq_left (h.epic.exists_desc g wk)]
  exact (h.epic.exists_desc g wk).choose_spec

theorem descend {q : Mor C.obj D.obj} {H} (k : Projection C D q H)
    {g : Mor A.obj C.obj} (le : (A.map C g).push K ≤ H) :
    f ≫ₐ Fuse.desc f (g ≫ₐ q) = g ≫ₐ q := by
  apply h.desc (C := D)
  rwa [Bundle.map_seq A C, Mor.ker_seq, k.ker, ← Mor.push_le_iff]

theorem win (v : R.Place) (a b : ℝ) : ((v.reduce a b).map f).Epic :=
  (v.reduce_rightExact a b).map_epic h.epic

theorem win_ker {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ) :
    ((v.reduce a b).map f).ker = s.sp a b A K := by
  symm
  apply eq_of_le_of_rk_ge
  · rw [← Mor.pull_bot, ← s.sp_bot a b B, ← Mor.push_le_iff]
    exact s.push_sp_le a b A B _ (by rw [← h.ker, Mor.push_ker])
  have g := R.deg_exact ⟨Sb.incl_monic _, Mor.exact_ker _, h.win v a b⟩
  rw [v.deg_reduce, v.deg_reduce, ← A.rank_eq_rk, ← B.rank_eq_rk, h.rank, mul_sub] at g
  rw [s.rk_sp, rk_sb]
  linarith

end Projection

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
