module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalReflection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalFormal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormalSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Good.SpecUnique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-!
# Reversing specialization, on actual width windows

The prefix identification respects specialization: in the dense setting
this already follows by naturality. Thus by reversal of window cuts we get
reversal on *tail* specialization over `windowFlip` for the two arithmetics.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} [IsDense R] [IsDense S] {v : R.Place} {w : S.Place}
  {r : Reversal R S} (h : r.Reflects v w)
  {s : Specialization v} {t : Specialization w} [s.Good] [t.Good]
  [v.Central] [w.Central] (A : R.Bundle) (d : ℝ)

omit [IsDense R] in
private theorem cont {X Y : R.C} [IsTorsion X] [IsTorsion Y] (e : IsoA X Y) :
    Continuous e.hom.push := by
  refine (Isometry.of_dist_eq fun U V => ?_).continuous
  change rdist _ _ = rdist _ _
  rw [rdist_eq, rdist_eq, ← Mor.push_sup, ← e.hom_monic.push_inf, rk_sb, rk_sb,
    R.deg_push_of_monic e.hom_monic, R.deg_push_of_monic e.hom_monic]
  rfl

private theorem prefix_push (X : A.Cut) :
    (v.prefixIso d A.obj).hom.push (s.sp (-d) 0 A X) = s.sp 0 d A X := by
  refine closure_minimal ?_ (isClosed_eq
    ((cont _).comp (s.continuous_sp _ _ A)) (s.continuous_sp _ _ A)) (A.dense X)
  intro Y hY
  change Mor.push _ (s.sp (-d) 0 A Y) = _
  rw [s.sp_of_sat _ _ hY, s.sp_of_sat _ _ hY, AF.sub, AF.sub, ← Mor.range_seq,
    v.prefix_nat, (v.prefixIso _ _).hom_epic.range_seq]

omit [w.Central] in
private theorem core (X : A.Cut) :
    (h.windowFlip d A).hom.pull (r.torCut (s.sp (-d) 0 A X)) =
      t.sp (-d) 0 (r.bundle A) (r.cut X) := by
  have e : h.spec s = t := Specialization.Good.unique inferInstance inferInstance
  rw [h.windowFlip_hom, Mor.seq_pull, ← r.torCut_push, prefix_push,
    ← e]
  exact h.windowCut_sp s _ _ A X

/-- Image of the opposed cut under reversal, read as kernel of
the reversed inclusion, pulled back along `windowFlip`. -/
theorem raw (X : A.Cut) :
    ((w.torsSub.liftIso (h.windowFlip d A)).hom ≫ₐ
      (h.flipT.map (s.spT A X d).incl).unop).ker =
        t.spT (r.bundle A) (r.cut X) d := by
  apply w.forgetSb.injective
  rw [← w.forget_sub, ← w.forget_sub, t.forget_spT,
    (show w.forget.Exact from w.torsSub.incl_exact).sub_ker, w.forget.map_seq]
  -- torCut of forget subobject represented by reversed incl.
  rw [← core h (s := s)]
  rw [← s.forget_spT A X d, AF.sub, r.torCut_range, Mor.ker_seq]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
