module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf.Complex
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Cut

/-!
# Inclusion of input sections into cohomological sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Shelf

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} (s : k.Shelf d)


theorem still_cut [LengthComplete H] {w} (hw : 0 < w) {A} (S : Sb (i A)) :
    k.still hw S ≤ s.cohom.cut hw S := by
  apply (inc_faithful H).sub_le_sub.mp
  rw [cut_sub]
  change _ ≤ (s.lift hw A).pull (bip.map _ _).range
  rw [bip.range_map]
  intro x hx
  change bip.fst.act (s.lift hw A x) ∈ (s.c w left).F.sub S ∧
    bip.snd.act (s.lift hw A x) ∈ (s.c w right).F.sub S
  erw [lift, ← Mor.seq_apply, ← Mor.seq_apply,bip.lift_fst,bip.lift_snd]
  exact ⟨Mor.push_le_iff.mp (s.seed_cut hw false A S) hx,
    Mor.push_le_iff.mp (s.seed_cut hw true A S) hx⟩
end Shelf
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
