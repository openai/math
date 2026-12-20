module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnShift
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordOps
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.API
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Integrality
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnLemmas

/-!
# Central shift of scores on evaluated bundles

Applied to reinsert grade after computing the centered score.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Op
open AG

variable {k : Type} [Field k] {X : Space k} {C : Sheet} [C.Ab] [C.Linear k]
  {W : C.Ob} {P : Op W X}
  {κ : Type} [Fintype κ] [DecidableEq κ] {U : Bundle X κ} {e : Matrix κ κ P.aff.Fn}
  {c d : Chart W.columnShell ℝ}

variable [Chart.FreeTheory]

lemma rational_cols_obj (hl : c.Law) (hs : c.Columns)
    (h : P.Good c.free c.famShapes W.familyBase)
    (hr : P.Rational c.free W.familyBase) (he : P.Frame U e) :
    c.free.Rational (W.columnShell.embed (W.colsCol κ))
      (P.obj c.famShapes W.familyBase (W.colsStack κ) U e) (W.cols κ).id := by
  have r := hr.obj (s := W.colsStack κ) h.law h.full h.presentable (fun _ => rfl) he
  have st : c.Stable (W.colsStack κ) (fun _ => W.oneCol) (W.colsCol κ) :=
    ⟨trivial, rfl, hs.inc (W.colsCol κ), hs.pr (W.colsCol κ)⟩
  exact (r.change_tgt h.law
    ((h.full.amp h.law h.ok (s := W.colsStack κ) (fun _ => rfl)).isom_total h.law
      (hl.embed_stable.mpr st))).swap_id h.law

lemma scored_shift_obj [C.Length] [C.Complete]
    [Label.ColumnShift.API] [Label.Scored.API]
    {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α] [Nonempty β]
    {J : Label W.End α} {s : α → ℝ} {g : β → ℝ} {f : α → β} (hf : Measurable f)
    (shift : (J.map f).ColumnShift c d g)
    (h : P.Good c.free c.famShapes W.familyBase)
    (hr : P.Rational c.free W.familyBase) (he : P.Frame U e)
    (sc : (J.cols κ).Scored
      (c.free.D (P.obj c.famShapes W.familyBase (W.colsStack κ) U e)) s) :
    (J.cols κ).Scored
      (d.free.D (P.obj d.famShapes W.familyBase (W.colsStack κ) U e)) (fun r => s r + g (f r)) := by
  have eobj : P.obj d.famShapes W.familyBase (W.colsStack κ) U e =
      P.obj c.famShapes W.familyBase (W.colsStack κ) U e := by
    unfold Chart.famShapes
    rw [shift.reg_eq]
  rw [eobj]
  have r := rational_cols_obj shift.law shift.columns h hr he
  exact sc.shifted (h.law.law r.ok_tgt) hf (by
    rw [J.map_cols κ hf]
    exact shift.shifted_of_rational (B := W.colsCol κ) r)

end OAI.NumberTheory.BSD.RADCOM.C11.Op
