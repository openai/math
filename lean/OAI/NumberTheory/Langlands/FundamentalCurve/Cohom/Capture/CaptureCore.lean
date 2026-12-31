module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Capture
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Core of a neutral subobject
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac _root_.Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Capture

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H}
  {S : Arith}
  {P : PrimePlaces S} {r : ℝ} {a : Tape P r}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : a.Label G} {F : Filter (Profile G)}
  (c : Capture i t l F)

theorem exactJ : c.J.Exact := c.exact.seq c.preserves

theorem rankJ (X) : S.rk (c.J X) = len H X :=
  (c.rankφ _).trans (c.rank X)

theorem scales : (c.J.toAF.seq S.η).Scales 1 :=
  ⟨c.exactJ.seq S.exact,fun X => (c.rankJ X).trans (one_mul _).symm,zero_le_one⟩

private theorem of_generic {Y : S.C} {U V : Sb Y} [IsBundle V.quot]
    (h : S.η.sub U ≤ S.η.sub V) : U ≤ V := by
  rw [← U.range_incl, ← V.ker_proj, Mor.range_le_ker_iff]
  apply IsBundle.detect
  rw [AF.map_seq, ← Mor.range_le_ker_iff, ← S.exact.sub_ker,V.ker_proj]
  exact h

variable [LengthComplete H] [S.Coherent]

theorem largest {X} (Z : Sb (c.J X)) (hz : NeutralObj Z.obj) :
    ∃ U, ∀ V, V ≤ U ↔ c.J.sub V ≤ Z := by
  let D := {V | c.J.sub V ≤ Z}
  refine ⟨sSup D, fun V => ⟨fun hv => (c.J.sub_mono hv).trans ?_,fun h => le_sSup (s := D) h⟩⟩
  have := ((c.uncharged X).quot _ hz.deg).isBundle
  apply of_generic
  rw [← c.exactJ.seq_sub]
  change c.scales.rankHom X (sSup D) ≤ _
  rw [RankHom.map_sSup]
  apply sSup_le
  rintro _ ⟨U,hu,rfl⟩
  exact ((c.exactJ.seq_sub _ U).le.trans (S.η.sub_mono hu))


end Capture
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
