module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Thin
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Chart
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnBox
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Split
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops

/-!
# Grading frames under reindexing and splitting

With thin power filtrations, *any* pair of column amplification data on
two factors gives column amplification data on the combined word, in
the corresponding product frames.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet
variable {C : Sheet} {γ δ : Type} [Finite γ] [Finite δ]
variable {f : C.Fil γ} {X Y : C.Ob}

namespace Sheet.Fil

theorem Amp.reindexGrades {ι : Type*} [Finite ι] {a b : C.Stack ι} {g : C.Fil γ}
    (h : f.Amp g a b) (e : δ ≃ γ) :
    (f.reindex e).Amp (g.reindex e) a b where
  src := h.src.reindex e
  valid _ := h.src.reindex e
  total := h.total.reindex e
  base := h.base
  gr := h.gr
  base_part := h.base_part
  gr_part := h.gr_part
  inc i := (h.inc i).reindex e
  pr i := (h.pr i).reindex e

namespace ColAmp
variable {g : C.Fil γ} {a : X.Col} {b : Y.Col}
  (h : f.ColAmp g a b)
include h

theorem reindex (e : δ ≃ γ) :
    (f.reindex e).ColAmp (g.reindex e) a b :=
  h.imp fun _ ha => ha.reindexGrades e

theorem repart {f' : C.Fil γ} {X' Y' : C.Ob} {x y : C.Arr}
    (he : f'.BiOver f x y) (hx : x :ₒ X' ⟶ X) (ix : x.Iso)
    (hy : y :ₒ Y' ⟶ Y) (iy : y.Iso) :
    f'.ColAmp g (a.repart hx ix) (b.repart hy iy) := by
  obtain ⟨e, ha⟩ := h
  exact ⟨e, {
    src := he.1.src
    valid _ := he.1.src
    total := ha.total
    base := ha.base
    gr := ha.gr
    base_part _ := hx.src.symm.trans he.1.arr.src
    gr_part _ := hy.src.symm.trans he.1.gr.src
    inc i := (ha.inc i).comp he.1
    pr i := he.2.comp (ha.pr i)
  }⟩

theorem tensor [C.Tensor] [C.Biexact] {f' g' : C.Fil δ} {X' Y' : C.Ob}
    {a' : X'.Col} {b' : Y'.Col} (h' : f'.ColAmp g' a' b') :
    (f.tensor f').ColAmp (g.tensor g') (a.tensor a') (b.tensor b') := by
  obtain ⟨e, ha⟩ := h
  obtain ⟨e', ha'⟩ := h'
  refine ⟨e.prodCongr e', ?_⟩
  change Amp _ _ ((a.stack.tensor a'.stack).reindex (e.prodCongr e')) (b.stack.tensor b'.stack)
  have eq : (a.stack.tensor a'.stack).reindex (e.prodCongr e') =
      (a.stack.reindex e).tensor (a'.stack.reindex e') := by
    refine Stack.ext_inc _ _ rfl rfl (funext fun i => ?_)
    simp
  rw [eq]
  exact ha.tensor ha'

end ColAmp
end Sheet.Fil


variable {A : Type*}

namespace Deg
variable {d : Deg C.Cut A}

theorem Filters.reindex (h : d.Filters f) (e : δ ≃ γ) :
    d.Filters (f.reindex e) :=
  ⟨h.valid.reindex e, fun i => h.lo (e i), fun i => h.hi (e i)⟩

theorem filters_reindex_iff (e : δ ≃ γ) :
    d.Filters (f.reindex e) ↔ d.Filters f :=
  ⟨fun h => by simpa using h.reindex e.symm, fun h => h.reindex e⟩

theorem gradeFil_reindex [C.Length] [AddCommGroup A] [Module ℝ A]
    (d : Deg C.Cut A) (f : C.Fil γ) (e : δ ≃ γ)
    {s : γ → A} {t : δ → A} (ht : ∀ i, s (e i) = t i) :
    (d.gradeFil (f.reindex e) t).Same (d.gradeFil f s) where
  iff x := and_congr (Stack.split_reindex_iff e)
    (e.symm.forall_congr_left (p := fun i => d.Reg (f.pull i x))).symm
  eq {_} _ := by
    let := Fintype.ofFinite γ
    let := Fintype.ofFinite δ
    rw [gradeFil_deg, gradeFil_deg]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [ht, Fil.reindex_pull, Fil.reindex_lo]

end Deg


namespace Chart.GradeLink
variable [C.Length] [AddCommGroup A] [Module ℝ A]
    {d : Chart X.columnShell A} {c : Chart Y.columnShell A}
    {s : γ → A} {t : δ → A}

omit [C.Length] in
private theorem undo {g : C.Fil δ} {a : X.Col} {b : Y.Col} (e : δ ≃ γ)
    (h : (f.reindex e).ColAmp g a b) : f.ColAmp (g.reindex e.symm) a b := by
  simpa using h.reindex e.symm

theorem reindex (h : GradeLink f d s c) (e : δ ≃ γ) (ht : ∀ i, s (e i) = t i) :
    GradeLink (f.reindex e) d t c where
  base := h.base
  gr := h.gr
  filters := h.filters.reindex e
  amp_filters hg :=
    (Deg.filters_reindex_iff _).mp (h.amp_filters (undo e hg))
  same hg :=
    (h.same (undo e hg)).trans (Deg.gradeFil_reindex _ _ _ (by intro; rw [← ht]; simp))

end Chart.GradeLink
end OAI.NumberTheory.BSD.RADCOM
