module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Neutral subobjects are clear generic cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

variable (R)

theorem scales_nGen : R.nGen.Scales 1 :=
  AF.scales_one_iff.mpr ⟨R.exact_nGen, fun _ => rfl⟩

theorem isometry_sub_nGen (A : R.N) : Isometry (R.nGen.sub (X := A)) :=
  Isometry.of_dist_eq fun U V => by
    rw [Sb.dist_eq, Sb.dist_eq, R.scales_nGen.sbDist_eq]

theorem clear_sub_nGen {A : R.N} (U : Sb A) : (R.ofN A).Clear (R.nGen.sub U) := by
  apply le_antisymm ((R.neutral_ofN A).nonpos _)
  have e := (R.ofN U.obj).fiber_range (R.ofN A) (R.nObj.map U.incl)
  have g := (R.ofN A).deg_le_d_fiber (R.nObj.map U.incl).range
  rw [e, R.deg_range_of_monic (R.exact_nObj.map_monic U.incl_monic),
    (R.neutralObj_nObj U.obj).deg, EReal.coe_zero] at g
  exact g

variable {R}

theorem Bundle.neutral_subbundle_of_clear {A : R.Bundle} (ha : A.Neutral)
    {X : A.Cut} (hx : A.Rational X) (hc : A.Clear X) :
    hx.subbundle.Neutral := by
  apply neutral_iff.mpr
  apply ha.obj.sub
  exact EReal.coe_eq_zero.mp (hx.d_eq.symm.trans hc)

variable (R)

theorem exists_sub_nGen_iff (A : R.N) (X : Sb (R.nGen A)) :
    (∃ U : Sb A, R.nGen.sub U = X) ↔ (R.ofN A).Clear X := by
  constructor
  · rintro ⟨U, rfl⟩
    exact R.clear_sub_nGen U
  intro hc
  have hx : (R.ofN A).Rational X :=
    Bundle.d_ne_bot.mp (by rw [show (R.ofN A).d X = 0 from hc]; simp)
  let B := (Bundle.neutral_subbundle_of_clear (R.neutral_ofN A) hx hc).inN
  let i : Mor B A := ((R.ofN A).sat X).incl
  refine ⟨i.range, ?_⟩
  have g : R.nGen.map i = X.incl := hx.subbundle_map
  rw [R.exact_nGen.sub_range, g, Sb.range_incl]

theorem isClosed_range_sub_nGen [Coherent R] (A : R.N) :
    IsClosed (Set.range (R.nGen.sub (X := A))) := by
  have hr : Set.range (R.nGen.sub (X := A)) = (R.ofN A).d ⁻¹' Set.Ici 0 := by
    ext X
    exact (R.exists_sub_nGen_iff A X).trans
      ⟨fun (h : _ = _) => h.ge, ((R.neutral_ofN A).nonpos X).antisymm⟩
  rw [hr]
  exact (Coherent.usc (R.ofN A)).isClosed_preimage 0

instance [Coherent R] : LengthComplete R.N := by
  apply lengthComplete_iff.mpr
  intro A
  rw [completeSpace_iff_isComplete_univ,
    ← (R.isometry_sub_nGen A).isUniformInducing.isComplete_iff, Set.image_univ]
  exact (R.isClosed_range_sub_nGen A).isComplete

theorem fiber_nObj_sub {A : R.N} (U : Sb A) :
    (R.ofN A).fiber (R.nObj.sub U) = R.nGen.sub U :=
  (R.ofN U.obj).fiber_range (R.ofN A) (R.nObj.map U.incl)

theorem sat_nGen_sub {A : R.N} (U : Sb A) :
    (R.ofN A).sat (R.nGen.sub U) = R.nObj.sub U := by
  apply Bundle.IsSat.sat_eq
  refine ⟨R.fiber_nObj_sub U, ?_⟩
  rw [R.exact_nObj.sub_eq_ker_proj]
  exact R.isBundle_quot_ker _

variable {R}

theorem Bundle.neutral_quotBundle_of_clear {A : R.Bundle} (ha : A.Neutral)
    {X : A.Cut} (hx : A.Rational X) (hc : A.Clear X) :
    hx.quotBundle.Neutral := by
  apply neutral_iff.mpr
  apply ha.obj.quot
  exact EReal.coe_eq_zero.mp (hx.d_eq.symm.trans hc)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
