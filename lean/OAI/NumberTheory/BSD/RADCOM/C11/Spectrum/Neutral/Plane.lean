module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C11.Tree.HiddenEI
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Neutral.Strong
import OAI.NumberTheory.BSD.RADCOM.C11.World.PSDTest
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Lattice

/-!
# Strong neutrality on plane columns

Centered plane data give neutrality on all columns, and hence
strong neutrality on the base in the free extension.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
open Energy Sheet Chart

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete]

private structure Column {b : Blocks} {v : Dims b} {W : C.Ob}
    (c : Chart W.columnShell (Form v)) : Prop where
  law : c.MatrixLaw
  columns : (c.test 1).Columns
  neutral (A) : Neutral c A

namespace Column
variable {b : Blocks} {v : Dims b} {W : C.Ob} {c : Chart W.columnShell (Form v)}

omit [C.Ab] [C.Length] [C.Complete] in
private theorem test_free (X : Form v) : c.free.test X = (c.test X).free :=
  map_free c _ (map_sub X.dot)

variable (h : Column c)
include h

omit [C.Ab] in
private theorem closed {X : Form v} (hX : X.PD) : (c.test X).Closed := by
  intro A _
  refine (Deg.good_comap_Iic_iff isClosed_Iic (fun _ => (h.law.test hX.nonneg).le)).mp ?_
  exact ((h.neutral A).ei.testPD hX).full.toGood


variable [FreeTheory]

private theorem setup : Setup c.free (W.columnShell.freeShapes c.Reg) where
  law p := by
    rw [← Chart.test_sq, test_free]
    exact FreeTheory.law (h.law.test p.sq_nonneg)
  strict := W.columnShell.freeStrict _
  full hX := by
    rw [test_free]
    exact FreeTheory.full (h.law.test hX)
  closed hX := by
    rw [test_free]
    exact FreeTheory.closed (h.law.test hX.nonneg) (h.closed hX)
  bdd := by
    intro X A hX _
    rw [test_free]
    refine ⟨0 - (c.test X).deg A.base A.slice.lo, fun U hU => ?_⟩
    rw [free_deg]
    exact sub_le_sub_right ((h.neutral A.base).nonpos_test hX hU.2.2) _

private theorem lat (A) : c.free.lat (W.columnShell.embed A) = c.lat A := by
  ext x : 1
  · exact (h.law.test_zero).embed_reg
  · change c.deg A (A.total.whole.pull x) - c.deg A A.total.whole.lo = c.deg A x
    rw [Ob.pull_whole, Ob.lo_whole, inf_eq_left.mpr x.2, h.law.deg_bot A.ok, sub_zero]


private theorem embed (A) : Neutral c.free (W.columnShell.embed A) where
  ok := (FreeTheory.embed_ok h.law.test_zero).mp A.ok
  total := by
    change (c.free.lat (W.columnShell.embed A)).deg ⊤ = 0
    rw [h.lat]
    exact (h.neutral A).total
  nonpos := by
    intro x hx
    let y : A.total.Lat := ⟨x, h.setup.law.le hx⟩
    have hy : (c.free.lat (W.columnShell.embed A)).Reg y := hx
    change (c.free.lat (W.columnShell.embed A)).deg y ≤ 0
    rw [h.lat] at hy ⊢
    exact (h.neutral A).nonpos hy
  ei := by rw [h.lat]; exact (h.neutral A).ei

private theorem strong [HiddenEI] : Strong c.free (W.columnShell.embed W.oneCol) where
  toNeutral := h.embed _
  amp := by
    intro ι _ s B hs
    let A : W.Col := { I := ι, stack := s, part := hs.part }
    have ht : (c.free.test 1).Stable s (fun _ => W.columnShell.embed W.oneCol)
        (W.columnShell.embed A) := by
      rw [test_free]
      exact (h.law.test Form.pd_one.nonneg).embed_stable.mpr (h.columns.stable A)
    exact Neutral.of_isom h.setup (h.embed A)
      (hs.isom_total (h.setup.law.test Form.pd_one.nonneg) ht)

end Column

omit [C.Ab] in
private theorem column [C.Tensor] [C.Rectangle] [C.Linear KB]
    {W : C.Ob} {β : Beta} {w : Plane β W} (hw : w.Valid)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (q : I → UQuat) :
    Column (w.phase q) where
  law := hw.matrixLaw q
  columns := hw.test_columns q Form.pd_one.nonneg
  neutral A := {
    ok := A.ok
    total := hw.phase_zero_total q A
    nonpos := hw.phase_nonpos
    ei := hw.ei q A
  }

public theorem strongTheory [HiddenEI] [FreeTheory] : StrongTheory where
  sub h ha _ hx hd := Strong.sub h ha hx hd
  plane hw _ _ _ _ q := ⟨(column hw q).setup, (column hw q).strong⟩

public theorem planeSubEI [HiddenEI] [FreeTheory] : PlaneSubEI where
  ei hw _ _ _ _ _ _ _ _ hf m h0 := (Neutral.of_mono (column hw _).setup ((column hw _).embed _) hf m
    (by rw [Chart.d_test, h0, map_zero])).ei

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
