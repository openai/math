module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.ShiftStack
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.ThinGrade
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.LinkMk
import OAI.NumberTheory.BSD.RADCOM.C11.Power.PowerFacts
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice

/-!
# Changing slice models for grading

Over the same grade stack, cellwise slice comparisons with matching
degrees induce isometries of the cells as frames of the free chart.
Hence they give the same graded degree. This criterion lifts to columns.
Application: the chart grading link for thin powers.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} {γ : Type} [Finite γ] {X Y : C.Ob} {f g : C.Fil γ}


theorem Sheet.Fil.Over.cell_over_id {x : C.Arr} (h : f.Over g x f.gr.id)
    (he : f.stack = g.stack) (i) :
    (f.cell i).Over (g.cell i) x (f.stack.part i).id := by
  have k := h.inc i
  rw [Arr.id_comp (f.stack.tgt_inc i), ← he] at k
  have t := (h.cell_on i).tgt
  rw [← he] at t
  have eq : (f.stack.part i).id = f.cellAct g x i := by
    apply (f.stack.mono_inc i).cancel (by simp) (by simp [t])
    rw [Arr.comp_id (f.stack.src_inc i)]
    exact k
  rw [eq]
  exact h.cell_over i

variable [C.Length]

namespace Chart

variable {S T : Shell C} {c : Chart S ℝ} {d e : Chart T ℝ} {s : γ → ℝ}

theorem GradeFrame.same_of_over [C.Ab] [FreeTheory] {A : S.F} {B : T.F}
    (hf : c.GradeFrame s d f A B) (hg : c.GradeFrame s e g A B)
    (hc : c.Law) (he : f.stack = g.stack) (h : f.Over g f.base.id f.gr.id)
    (hd : ∀ i, c.deg A (f.hi i) - c.deg A (f.lo i) =
      c.deg A (g.hi i) - c.deg A (g.lo i)) : (d.D B).Same (e.D B) := by
  refine (hf.shiftStack hc).same (hg.shiftStack hc) he fun i => ?_
  have tf := FreeTheory.sliced hc ((hf.shiftStack hc).ok i)
  have tg := FreeTheory.sliced hc ((hg.shiftStack hc).ok i)
  have hl := FreeTheory.law hc
  have k := tf.integral_id hl tg (h.cell_over_id he i)
  refine (k.isom hl (Ob.iso_id _) ?_).same hl
  change c.deg A ((g.cell i).pull (g.cell i).obj.full) - _ ≤
    c.deg A ((f.cell i).pull (f.cell i).obj.full) - _
  rw [(hg.valid.cell i).pull_full, (hf.valid.cell i).pull_full]
  exact (hd i).ge


section
variable {d : Chart X.columnShell ℝ}

omit [C.Length] in
theorem Columns.cell_degree (hc : d.Columns) (hl : d.Law)
    (hf : d.row.Filters f) {A : X.Col} {B : Y.Col} (ha : f.ColAmp g A B) (i) :
    d.deg A (g.hi i) - d.deg A (g.lo i) =
      Nat.card B.I * (d.row.deg (f.hi i) - d.row.deg (f.lo i)) := by
  obtain ⟨e, ha⟩ := ha
  let := Fintype.ofFinite B.I
  have t := (hc.stable A).reindex e
  rw [ha.hi, ha.lo, t.deg_box hl (fun _ => hf.hi i), t.deg_box hl (fun _ => hf.lo i),
      ← Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.card_eq_fintype_card]

theorem cell_len {A : X.Col} {B : Y.Col} (ha : f.ColAmp g A B) (i) :
    len (g.hi i) - len (g.lo i) =
      Nat.card B.I * (len (f.hi i) - len (f.lo i)) := by
  obtain ⟨e, ha⟩ := ha
  let := Fintype.ofFinite B.I
  rw [ha.hi, ha.lo,
      Stack.len_box _ (fun j => ha.base_part j ▸ ha.src.hi_le i),
      Stack.len_box _ (fun j => ha.base_part j ▸ ha.src.lo_le i),
      ← Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.card_eq_fintype_card]


omit [C.Length] in
private theorem amp_same {ι : Type} [Finite ι] (a b : C.Stack ι)
    (he : f.stack = g.stack) (hf hg) :
    (f.amp a b hf).stack = (g.amp a b hg).stack := by
  cases f; cases g; cases he; rfl

theorem GradeLink.same_of_over [C.Ab] [FreeTheory] {c e : Chart Y.columnShell ℝ}
    (hf : GradeLink f d s c) (hg : GradeLink g d s e) (hl : d.Law) (hc : d.Columns)
    (he : f.stack = g.stack) (h : f.Over g f.base.id f.gr.id)
    (hd : ∀ i, d.row.deg (f.hi i) - d.row.deg (f.lo i) =
      d.row.deg (g.hi i) - d.row.deg (g.lo i)) :
    c.Same e := by
  intro b
  let a := X.colsCol b.I
  have mf := hf.filters.valid.amp_spec (a := a.stack) (b := b.stack)
    (fun i => hf.base.symm) (fun i => (b.part i).trans hf.gr.symm)
  have mg := hg.filters.valid.amp_spec (a := a.stack) (b := b.stack)
    (fun i => hg.base.symm) (fun i => (b.part i).trans hg.gr.symm)
  have col {p q : C.Fil γ} (m : Fil.Amp p q a.stack b.stack) : p.ColAmp q a b :=
    ⟨Equiv.refl _, by
      change p.Amp q (a.stack.reindex (Equiv.refl _)) _
      rw [Stack.reindex_refl]
      exact m⟩
  refine (hf.frame (col mf)).same_of_over (hg.frame (col mg)) hl
    (amp_same _ _ he _ _) ?_ ?_
  · have k := mf.over_diag mg.toBundle (x := fun i => (a.stack.part i).id)
      (y := fun i => (b.stack.part i).id) (fun i => by rw [mf.base_part, mf.gr_part]; exact h)
    rw [Stack.diag_id, Stack.diag_id] at k
    exact k
  · intro i
    rw [hc.cell_degree hl hf.filters (col mf), hc.cell_degree hl hg.filters (col mg), hd]

end

end Chart

namespace C11.Words
open Chart

theorem Grades.thinGrades [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.ProductLength]
    [FreeTheory] {U : Type} {w : Words X U} {w' : Words Y U} {σ : U → γ → ℝ}
    (h : w.Grades f σ w') (hw : w.Law) : w.ThinGrades f σ w' where
  toGrades := h
  thin p := by
    have k := h.link p
    have t := gradeLink_gradeAt (hw.law p) (hw.columns p)
      (hw.filters_thin h.toFilters p) k.base k.gr (wordShift σ p)
    exact t.of_same (t.same_of_over k (hw.law p) (hw.columns p)
      rfl (h.valid.over_power _) (hw.degree_thin h.toFilters p))

end C11.Words
end OAI.NumberTheory.BSD.RADCOM
