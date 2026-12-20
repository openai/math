module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Chart
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ScopeLaw

/-!
# Column frames and amplification of filtrations
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Fil

variable {C : Sheet} {γ : Type} [Finite γ] {f g g' : C.Fil γ} {W V : C.Ob}

theorem Valid.colAmp_one (hf : f.Valid) (hW : f.base = W) (hV : f.gr = V) :
    f.ColAmp f W.oneCol V.oneCol := by
  subst W V
  refine ⟨Equiv.refl Unit, ?_⟩
  change Amp f f ((Stack.single f.base).reindex _) (Stack.single f.gr)
  rw [Stack.reindex_refl]
  exact hf.amp_single

theorem Valid.colAmp_toCol (hf : f.Valid) (b : f.gr.Col) :
    f.ColAmp (f.toCol b) (f.base.colsCol b.I) b := by
  refine ⟨Equiv.refl _, ?_⟩
  change Amp f _ ((f.base.colsStack b.I).reindex _) _
  rw [Stack.reindex_refl]
  exact hf.amp_spec (fun _ => rfl) b.part

theorem Valid.colAmp_toColAt (hf : f.Valid) (hW : f.base = W) (hV : f.gr = V)
    (b : V.Col) : f.ColAmp (f.toColAt b) (W.colsCol b.I) b := by
  subst W V
  rw [toColAt_eq]
  exact hf.colAmp_toCol b

theorem Valid.colAmp_cols (hf : f.Valid) (hW : f.base = W) (hV : f.gr = V)
    (ι : Type) [Finite ι] : f.ColAmp (f.cols ι) (W.colsCol ι) (V.colsCol ι) := by
  subst W V
  exact hf.colAmp_toCol (f.gr.colsCol ι)

namespace ColAmp
variable {a a' : W.Col} {b b' : V.Col} (h : f.ColAmp g a b)
include h

theorem valid : g.Valid := h.choose_spec.total
theorem src : f.Valid := h.choose_spec.src

theorem chain [LinearOrder γ] (hc : f.Chain) : g.Chain := h.choose_spec.chain hc

theorem base : g.base = a.total := h.choose_spec.base.symm
theorem gr : g.gr = b.total := h.choose_spec.gr.symm

theorem plus (h' : f.ColAmp g' a' b') :
    f.ColAmp (g ⊞ g') (a.plus a') (b.plus b') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  have hr : (a.stack.plus a'.stack).reindex (e.sumCongr e') =
      (a.stack.reindex e).plus (a'.stack.reindex e') := by
    apply Stack.ext_inc
    · funext i; cases i <;> rfl
    · rfl
    · funext i; cases i <;> rfl
  refine ⟨e.sumCongr e', ?_⟩
  change Amp f (g ⊞ g') ((a.stack.plus a'.stack).reindex (e.sumCongr e')) (b.stack.plus b'.stack)
  rw [hr]
  exact he.plus he'

end ColAmp
end OAI.NumberTheory.BSD.RADCOM.Sheet.Fil

namespace OAI.NumberTheory.BSD.RADCOM.Chart.GradeLink
open Sheet

variable {C : Sheet} [C.Length] {γ : Type} [Finite γ] {f g g' : C.Fil γ}
    {W V : C.Ob} {a a' : W.Col} {b b' : V.Col}

section
variable {A : Type*} [AddCommGroup A] [Module ℝ A]
    {d : Chart W.columnShell A} {c : Chart V.columnShell A} {s : γ → A}
    (h : GradeLink f d s c)
include h

theorem frame (ha : f.ColAmp g a b) : d.GradeFrame s c g a b :=
  ⟨trivial, trivial, ha.base, ha.gr, h.amp_filters ha, h.same ha⟩

theorem scope : d.GradeScope s c (fun g a b => f.ColAmp g a b) where
  frame := h.frame
  plus := Fil.ColAmp.plus
  repr {_} _ := ⟨_, _, h.filters.valid.colAmp_toColAt h.base h.gr _⟩
  ok _ := trivial

theorem one : f.ColAmp f W.oneCol V.oneCol :=
  h.filters.valid.colAmp_one h.base h.gr

theorem row : c.row.Same (d.row.gradeFil f s) := h.same h.one

theorem cols (ι : Type) [Finite ι] :
    (c.D (V.colsCol ι)).Same ((d.D (W.colsCol ι)).gradeFil (f.cols ι) s) :=
  h.same (h.filters.valid.colAmp_cols h.base h.gr ι)

theorem gradeAt : c.Same (d.gradeAt V f s) :=
  fun b => h.same (h.filters.valid.colAmp_toColAt h.base h.gr b)

theorem map {R : Type*} [AddCommGroup R] [Module ℝ R]
    (l : A →ₗ[ℝ] R) : GradeLink f (d.map l) (fun i => l (s i)) (c.map l) where
  base := h.base
  gr := h.gr
  filters := h.filters.map l
  amp_filters ha := (h.amp_filters ha).map l
  same ha := ((h.frame ha).map l).same

theorem of_same {c' : Chart V.columnShell A} (e : c.Same c') :
    GradeLink f d s c' where
  base := h.base
  gr := h.gr
  filters := h.filters
  amp_filters := h.amp_filters
  same ha := (e _).symm.trans (h.same ha)

end

variable {d : Chart W.columnShell ℝ} {c : Chart V.columnShell ℝ} {s : γ → ℝ}
    (h : GradeLink f d s c) (hd : d.Law)
include h hd

theorem law : c.Law := h.scope.law hd

theorem integral (ha : f.ColAmp g a b) (ha' : f.ColAmp g' a' b')
    {x y : C.Arr} (hx : d.Integral a a' x) (ho : g.Over g' x y) :
    c.Integral b b' y :=
  h.scope.integral hd ha ha' hx ho

theorem columns (hc : d.Columns) : c.Columns where
  inc b i := by
    obtain ⟨g,a,e,he⟩ := h.scope.repr (B := b) trivial
    exact h.integral hd h.one (g' := g) ⟨e, he⟩ (hc.inc a (e i)) (he.inc i)
  pr b i := by
    obtain ⟨g,a,e,he⟩ := h.scope.repr (B := b) trivial
    exact h.integral hd (g := g) ⟨e, he⟩ h.one (hc.pr a (e i)) (he.pr i)

end OAI.NumberTheory.BSD.RADCOM.Chart.GradeLink
