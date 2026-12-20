module

public import OAI.NumberTheory.BSD.RADCOM.C11.GradeStep.Points
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Length
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Proj
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs

/-!
# The distribution label of a filtration

* Stack selectors integral in lawful graded chart.
* Degree change is the integral of grade shifts against distribution
  restricted to the regular cut.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet MeasureTheory OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} {γ : Type} [Finite γ] {f g : C.Fil γ}

open scoped Classical in
lemma Sheet.Fil.Valid.pull_selector (h : f.Valid) (i : γ) (S : Set γ) :
    f.pull i (f.stack.selector.cut S) = if i ∈ S then f.hi i else f.lo i := by
  rw [f.stack.cut_selector, f.pull_box _ (fun i => by split <;> simp)]
  split
  · rw [← h.obj]
    exact (h.cell _).pull_full
  exact Slice.pull_bot _

variable [C.Length]

namespace Deg.Filters
variable {d : Deg C.Cut ℝ} (h : d.Filters f)
include h

lemma selector_reg (s : γ → ℝ) (S : Set γ) :
    (d.gradeFil f s).Reg (f.stack.selector.cut S) := by
  classical
  constructor
  · rw [f.stack.cut_selector]
    exact f.stack.split_box _
  intro i
  rw [h.valid.pull_selector]
  split
  · exact h.hi i
  · exact h.lo i

lemma selector_deg (s : γ → ℝ) (S : Set γ) :
    (d.gradeFil f s).deg f.gr.full =
      (d.gradeFil f s).deg (f.stack.selector.cut S) +
      (d.gradeFil f s).deg (f.stack.selector.cut Sᶜ) := by
  let := Fintype.ofFinite γ
  simp only [gradeFil_deg, h.valid.pull_selector, h.valid.pull_full,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by by_cases hi : i ∈ S <;> simp [hi])

end Deg.Filters

lemma Chart.GradeLink.selector_integral {V W : C.Ob}
    {d : Chart V.columnShell ℝ} {s : γ → ℝ} {c : Chart W.columnShell ℝ}
    (h : GradeLink f d s c) (law : c.Law) (S : Set γ) :
    c.Integral W.oneCol W.oneCol (f.stack.selector S).arr := by
  obtain rfl := h.gr
  have hr (T) := (h.row.iff _).mpr (h.filters.selector_reg s T)
  have ht := (h.row.iff _).mpr (h.filters.reg_full s)
  refine law.integral_proj_of_eq (f.stack.selector.proj S) (hr S)
    (by rw [Selector.ker_event]; exact hr _) ?_
  rw [Selector.ker_event]
  change c.row.deg f.gr.full =
    c.row.deg (f.stack.selector.cut S) + c.row.deg (f.stack.selector.cut Sᶜ)
  rw [h.row.eq ht, h.row.eq (hr S), h.row.eq (hr Sᶜ)]
  exact h.filters.selector_deg s S

variable [C.Ranked] {α : Type*} [MeasurableSpace α] [Nonempty α]

lemma Sheet.Fil.Over.points {a b : C.Arr} (h : f.Over g a b) (x : γ → α) :
    (f.stack.points x).Intertwines (g.stack.points x) b where
  on := h.gr
  comm E := by
    by_cases he : MeasurableSet E
    · rw [Stack.proj_points _ _ he, Stack.proj_points _ _ he, ← h.diag]
      exact (f.stack.intertwines_diag_selector g.stack h.toSpan.cell_on).comm _
    · simp [Label.proj_nonmeas _ he, h.gr.src, h.gr.tgt]

lemma Sheet.Fil.Valid.column_points (h : f.Valid) (x : γ → α) (A : f.gr.Col) :
    (f.stack.points x).column A = (f.toCol A).stack.points x := by
  obtain ⟨e,he⟩ := h.colAmp_toCol A
  exact Label.column_eq _ _ (fun i => (he.inc i).points x)

variable [C.Reg] [MeasurableSingletonClass α]

lemma Sheet.Fil.Valid.points_shifted (h : f.Valid) (x : γ → α)
    {s t : γ → ℝ} {k : α → ℝ} (hm : Measurable k)
    (hst : ∀ i, t i = s i + k (x i))
    {d cen unc : Deg C.Cut ℝ}
    (hc : cen.Same (d.gradeFil f s))
    (hu : unc.Same (d.gradeFil f t)) :
    (f.stack.points x).Shifted cen unc k where
  measurable := hm
  integrable := by
    let := Fintype.ofFinite γ
    exact (f.stack.atoms_points x).integrable _
  iff X := (hc.iff X).trans (hu.iff X).symm
  stable reg := by
    rw [← ((hc.iff _).mp reg).1]
    exact Stack.stable_points_box ..
  eq {X} reg := by
    let := Fintype.ofFinite γ
    have r := (hc.iff X).mp reg
    have law := f.stack.atoms_sub_box x (U := fun i => (f.stack.pr i).map X)
      (fun i => by wt)
    rw [r.1] at law
    rw [hu.eq ((hu.iff X).mpr r), hc.eq reg, law.integral,
      show t = s + k ∘ x from funext hst, Deg.gradeFil_add_shift]
    simp only [h.len_pull, Function.comp_apply]

lemma Chart.GradeLink.shifted {V W : C.Ob}
    {d : Chart V.columnShell ℝ} {s t : γ → ℝ} {cen unc : Chart W.columnShell ℝ}
    (hc : GradeLink f d s cen) (hu : GradeLink f d t unc)
    {x : γ → α} {L : Label W.End α} (hL : L.Same (f.stack.points x))
    {k : α → ℝ} (hm : Measurable k) (hst : ∀ i, t i = s i + k (x i))
    (A : W.Col) :
    (L.column A).Shifted (cen.D A) (unc.D A) k := by
  obtain rfl := hc.gr
  obtain rfl := hc.base
  rw [hL.eq, hc.filters.valid.column_points]
  have h := hc.filters.valid.colAmp_toCol A
  exact h.valid.points_shifted x hm hst (hc.same h) (hu.same h)

end OAI.NumberTheory.BSD.RADCOM
