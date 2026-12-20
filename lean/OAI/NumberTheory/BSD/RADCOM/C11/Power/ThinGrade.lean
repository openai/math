module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Frames
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.GradeService
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Linear

/-!
# Comparing frames in thin grading

Work with simultaneous grading links via *thin* powers (rectangular cells).
This allows transporting frame presentations along arbitrary renames and
splits, hence `rename` and `frame_split`. Also verification of
the letter-level grading condition and regularity-domain preservation.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

namespace Chart
variable {C : Sheet} [C.Length] {γ δ : Type} [Finite γ] [Finite δ]
    {f : C.Fil γ} {X Y : C.Ob} {s : γ → ℝ}
    {d : Chart X.columnShell ℝ} {c : Chart Y.columnShell ℝ}

theorem GradeLink.frame_under (h : GradeLink f d s c) {g : C.Fil δ} {a : X.Col} {b : Y.Col}
    (e : γ ≃ δ) (ha : f.ColAmp (g.reindex e) a b)
    {t : δ → ℝ} (ht : ∀ i, t (e i) = s i) :
    d.GradeFrame t c g a b := by
  refine (h.reindex e.symm (t := t) ?_).frame ?_
  · intro
    rw [← ht, Equiv.apply_symm_apply]
  · simpa using ha.reindex e.symm

theorem GradeLink.rebase (h : GradeLink f d s c) {X' Y' : C.Ob}
    (hx : X = X') (hy : Y = Y') :
    GradeLink f (d.rebase hx) s (c.rebase hy) := by
  subst X' Y'
  exact h

end Chart

namespace C11.Words

variable {C : Sheet} [C.Tensor] [C.Length] {X Y : C.Ob}
    {P γ : Type} [Finite γ]
    {w : Words X P} {w' : Words Y P} {f : C.Fil γ} {σ : P → γ → ℝ}

theorem Grades.letter (h : w.Grades f σ w') (p : P) :
    Chart.GradeLink f (w.letter p) (σ p) (w'.letter p) := by
  have k := (h.link (fun _ : Unit => p)).rebase X.word_unary Y.word_unary
  rw [Fil.power_unique] at k
  simpa using! k.reindex (Equiv.piUnique (fun _ : Unit => γ)).symm (t := σ p)
    (by intro; simp [wordShift])

/-- Composite grading hypothesis, via powers and also thin powers. -/
structure ThinGrades (w : Words X P) (f : C.Fil γ) (σ : P → γ → ℝ)
    (w' : Words Y P) : Prop extends w.Grades f σ w' where
  thin {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → P) :
    Chart.GradeLink (f.thin I) (w.chart p) (wordShift σ p) (w'.chart p)

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [Nonempty I] [Nonempty J] [Nonempty K]

theorem Grades.reg [C.Rectangle] (h : w.Grades f σ w') (hw : w.Law)
    (p q : I → P) (B : (Y.word I).Col) (x : C.Cut) :
    (w'.chart p).Reg B x ↔ (w'.chart q).Reg B x := by
  obtain ⟨g, a, ha⟩ := (h.link p).scope.repr (B := B) trivial
  rw [((h.link p).frame ha).reg, ((h.link q).frame ha).reg]
  exact and_congr_right' (forall_congr' fun i => hw.reg p q a _)

theorem Grades.scalars [C.Rectangle] (h : w.Grades f σ w') (hw : w.Law)
    (R : Type*) [Field R] [C.Linear R] (hs : w.Scalars R) : w'.Scalars R := by
  intro I _ _ _ p B hB k
  obtain ⟨g, a, ha⟩ := (h.link p).scope.repr hB
  refine (h.link p).integral (hw.law p) ha ha (hs p (show _ from trivial) k) ?_
  change g.Over g (a.total.sca k) (B.total.sca k)
  rw [← ha.base, ← ha.gr]
  exact ha.valid.over_sca k

namespace ThinGrades
variable [C.Reg] [C.Biexact] (h : w.ThinGrades f σ w')
include h

omit [DecidableEq J] in
theorem frame_rename (e : J ≃ I) (p : I → P)
    {g : C.Fil (J → γ)} {a : (X.word J).Col} {b : (Y.word J).Col}
    (hg : (f.thin J).ColAmp g a b) (ix iy) :
    (w.chart p).GradeFrame (wordShift σ (p ∘ e)) (w'.chart p) g
      (a.repart (X.wordRename_on e) ix) (b.repart (Y.wordRename_on e) iy) := by
  have k := h.valid.thin_rename e
  rw [h.base, h.gr] at k
  refine (h.thin p).frame_under _
    ((hg.reindex _).repart k (X.wordRename_on e) ix (Y.wordRename_on e) iy) ?_
  intro x
  exact Equiv.sum_comp e (fun i => σ (p i) (x i))


theorem rename [C.Rectangle] (hw : w.Law) (e : J ≃ I) (p : I → P)
    (b : (Y.word J).Col) (iy) :
    ((w'.chart p).D (b.repart (Y.wordRename_on e) iy)).Same
      ((w'.chart (p ∘ e)).D b) := by
  obtain ⟨g, a, ha⟩ := (h.thin (p ∘ e)).scope.repr (B := b) trivial
  have t := h.frame_rename e p ha (Ob.iso_reTen ..) iy
  exact t.same.trans (((hw.rename' e p a _).gradeFil _ _ t.filters).trans
    ((h.thin (p ∘ e)).same ha).symm)

omit [DecidableEq J] [DecidableEq K] in
theorem frame_split (e : J ⊕ K ≃ I) (p : I → P)
    {g : C.Fil (J → γ)} {a : (X.word J).Col} {b : (Y.word J).Col}
    {g' : C.Fil (K → γ)} {a' : (X.word K).Col} {b' : (Y.word K).Col}
    (hg : (f.thin J).ColAmp g a b) (hg' : (f.thin K).ColAmp g' a' b') (ix iy) :
    (w.chart p).GradeFrame
      (fun z =>
        wordShift σ (p ∘ e ∘ Sum.inl) z.1 + wordShift σ (p ∘ e ∘ Sum.inr) z.2)
      (w'.chart p) (g.tensor g')
      ((columnBox (X.wordSplit_on e) ix).box a a')
      ((columnBox (Y.wordSplit_on e) iy).box b b') := by

  have k := h.valid.thin_split e
  rw [h.base, h.gr] at k
  refine (h.thin p).frame_under _
    (((hg.tensor hg').reindex _).repart k (X.wordSplit_on e) ix (Y.wordSplit_on e) iy) ?_
  intro x
  have t := Equiv.sum_comp e (fun i => σ (p i) (x i))
  rw [Fintype.sum_sum_type] at t
  exact t

end ThinGrades
end C11.Words
end OAI.NumberTheory.BSD.RADCOM
