module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps

/-!
# Construction of grading links
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {C : Sheet} [C.Length] {γ : Type} [Finite γ]
    {f g g' : C.Fil γ} {W V : C.Ob}

theorem Sheet.Fil.EquivOver.gradeFil_same {x : C.Arr}
    (h : f.EquivOver g x V.id) {A : Type*} [AddCommGroup A] [Module ℝ A]
    {d e : Deg C.Cut A} (hf : d.Filters f) (s : γ → A)
    (hr : ∀ Z, Z ≤ f.base.full → (d.Reg Z ↔ e.Reg (x.map Z)))
    (he : ∀ Z, d.Reg Z → e.deg (x.map Z) = d.deg Z) :
    (d.gradeFil f s).Same (e.gradeFil g s) := by
  have a : V = f.gr := by simpa using h.gr.src
  have b : V = g.gr := by simpa using h.gr.tgt
  constructor
  · intro U
    by_cases hu : U ≤ V.full
    · have hiff := h.gradeFil_reg_map_iff s (fun Z hz => (hr Z hz).symm) (a ▸ hu)
      rw [Ob.map_id, inf_eq_left.mpr hu] at hiff
      exact hiff.symm
    · exact iff_of_false
        (fun h => hu (a ▸ Deg.gradeFil_host h))
        (fun h => hu (b ▸ Deg.gradeFil_host h))
  · intro U hu
    have eq := h.gradeFil_deg_map hf he hu
    rw [Ob.map_id, inf_eq_left.mpr (a ▸ Deg.gradeFil_host hu)] at eq
    exact eq.symm

namespace Chart
variable {d : Chart W.columnShell ℝ} {a a' : W.Col} {b : V.Col}
    (hd : d.Law) (hc : d.Columns) (hf : d.row.Filters f)
include hd hc hf

omit [C.Length] in
theorem filters_colAmp (h : f.ColAmp g a b) : (d.D a).Filters g := by
  obtain ⟨e, he⟩ := h
  have hbox (U : C.Cut) (hu : d.row.Reg U) :
      d.Reg a ((a.stack.reindex e).box fun _ => U) := by
    classical
    let := Fintype.ofFinite b.I
    rw [Stack.box_eq]
    generalize (Finset.univ : Finset b.I) = s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact hd.bot trivial
    | @insert i s _ ih =>
      rw [Finset.sup_insert]
      exact hd.sup ((hc.inc a (e i)).map hd hu) ih
  refine ⟨he.total, fun k => ?_, fun k => ?_⟩
  · rw [he.lo]
    exact hbox _ (hf.lo _)
  · rw [he.hi]
    exact hbox _ (hf.hi _)


theorem same_gradeFil_colAmp (s : γ → ℝ)
    (h : f.ColAmp g a b) (h' : f.ColAmp g' a' b) :
    ((d.D a).gradeFil g s).Same ((d.D a').gradeFil g' s) := by
  have hg := filters_colAmp hd hc hf h
  have eg : g.base = W.columnShell.η a := h.base
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  have ho := he.toBundle.equiv_compare he'.toBundle
  rw [Stack.compare_self] at ho
  have hi := (hc.isom_compare hd a a' e e').toMatch hd
  exact ho.gradeFil_same hg s (fun Z hz => hi.iff (eg ▸ hz)) (fun _ => hi.eq)

theorem gradeLink_gradeAt (hW : f.base = W) (hV : f.gr = V) (s : γ → ℝ) :
    GradeLink f d s (d.gradeAt V f s) where
  base := hW
  gr := hV
  filters := hf
  amp_filters := filters_colAmp hd hc hf
  same h := same_gradeFil_colAmp hd hc hf s (hf.valid.colAmp_toColAt hW hV _) h

end Chart

namespace Chart

variable {A R : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup R] [Module ℝ R]

theorem GradeLink.of_map {ι : Type*} [Nonempty ι] (l : ι → A →ₗ[ℝ] R)
    (sep : ∀ x y, (∀ i, l i x = l i y) → x = y)
    {d : Chart W.columnShell A} {c : Chart V.columnShell A} {s : γ → A}
    (h : ∀ i, GradeLink f (d.map (l i)) (fun k => l i (s k)) (c.map (l i))) :
    GradeLink f d s c := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := h i
  have lift {t : C.Fil γ} {D : Deg C.Cut A} (ht : (D.map (l i)).Filters t) : D.Filters t :=
    ⟨ht.valid, ht.lo, ht.hi⟩
  refine ⟨hi.base, hi.gr, lift hi.filters, fun ha => lift (hi.amp_filters ha), ?_⟩
  intro a b g ha
  have H (j) : ((c.D b).map (l j)).Same (((d.D a).gradeFil g s).map (l j)) := by
    rw [Deg.map_gradeFil]
    exact (h j).same ha
  exact ⟨(H i).iff, fun hu => sep _ _ (fun j => (H j).eq hu)⟩

theorem gradeLink_grade {d : Chart f.base.columnShell ℝ}
    (hd : d.Law) (hc : d.Columns) (hf : d.row.Filters f) (s : γ → ℝ) :
    GradeLink f d s (d.grade f s) := by
  rw [← gradeAt_eq]
  exact gradeLink_gradeAt hd hc hf rfl rfl s

theorem gradeLink_gradeAt_of_map {d : Chart W.columnShell A}
    {ι : Type*} [Nonempty ι] (l : ι → A →ₗ[ℝ] ℝ)
    (sep : ∀ x y, (∀ i, l i x = l i y) → x = y)
    (hd : ∀ i, (d.map (l i)).Law) (hc : ∀ i, (d.map (l i)).Columns)
    (hf : d.row.Filters f) (hW : f.base = W) (hV : f.gr = V) (s : γ → A) :
    GradeLink f d s (d.gradeAt V f s) := by
  apply GradeLink.of_map l sep
  intro i
  rw [map_gradeAt]
  exact gradeLink_gradeAt (hd i) (hc i) (hf.map _) hW hV _

end Chart
end OAI.NumberTheory.BSD.RADCOM
