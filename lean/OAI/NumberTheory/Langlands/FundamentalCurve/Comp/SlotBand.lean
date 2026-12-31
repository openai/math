module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Fresco
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.StructureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
import OAI.NumberTheory.Langlands.SatArrow

/-!
# Band decomposition of a tape slot
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open ArithmeticIntersections Shutter
variable {L : ℝ} {I : Box L}

lemma partition_two (J K : FBand L) [DecidableEq (FBand L)] (e : J.hi = K.lo) :
    FBand.Partition {J,K} J.lo K.hi where
  le := (J.lt.le.trans e.le).trans K.lt.le
  disjoint := by
    have d : Disjoint J.region K.region :=
      Set.disjoint_left.mpr fun _ h k => not_lt_of_ge (h.2.trans e.le) k.1
    intro X x Y y n
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at x y
    rcases x with rfl|rfl <;> rcases y with rfl|rfl
    · contradiction
    · exact d
    · exact d.symm
    · contradiction
  union_eq := by
    simp only [Finset.set_biUnion_insert,Finset.set_biUnion_singleton,FBand.region]
    rw [e, Set.Ioc_union_Ioc_eq_Ioc (J.lt.le.trans e.le) K.lt.le]

namespace SlotBand

variable {R : Arith} {P : PrimePlaces R} {t : ETape P L} (v : t.Valid)
  [ETape.StructureAPI]

def panel (v : t.Valid) (I : Box L) (w : ℝ) : Fresco I (t.S I w).gen where
  cell J := (t.resG I J w).range
  mono h k := by rw [← v.res_resG w k h]; exact Mor.range_seq_le ..
  rate := t.mult
  rank {J} h := by
    refine ((len _).rk_monic (v.resG_monic h w)).trans ?_
    exact v.rankS ..
  top := by rw [v.res_selfG,Mor.range_aid]
  cover l h g k e := by
    classical
    have p : FBand.Partition {l,h} I.band.lo I.band.hi :=
      g ▸ k ▸ partition_two l h e
    simpa using (v.structured.resG_subdivide w p).1

abbrev pattern (v : t.Valid) (w : ℝ) (r : Tax I) := (panel v I w).base r

lemma paid (w x y) {h} (k : h ≤ I.age) :
    (t.S I w).Rational ((panel v I w).tile x y h) :=
  (panel v I w).tile_induction x y h k _
    (t.S _ _).rational_bot
    (fun _ j _ _ _ => (Arith.Bundle.isSat_range _ _ (v.res_sat _ j)).rational)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.SlotBand
