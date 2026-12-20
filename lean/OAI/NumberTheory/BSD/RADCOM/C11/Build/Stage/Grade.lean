module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Plane
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.GradeService
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Step
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Chain
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.LinkMk
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.WordForm

/-!
# Grading links on the sample filtration and its powers
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Energy Sheet

variable {C : Sheet} [C.Tensor] [C.Ab] {β : Beta}
  {I : Type} [Fintype I] [DecidableEq I]

private def evalP (β : Beta) (p : I → PProbe) :
    ((I → UQuat) → β.Form (I × Fin 2)) →ₗ[ℝ] ℝ where
  toFun g := (g (PProbe.qs p)).quad (PProbe.xs p)
  map_add' a b := by simp [Form.quad, -Form.bilin_self]
  map_smul' c a := by simp [Form.quad, -Form.bilin_self]

namespace Sample
variable (s : Sample C β)

theorem fil_lo (i) : s.fil.lo i = (s.chain.lo i : C.Cut) :=
  s.chain.toFil_lo i

theorem fil_hi (i) : s.fil.hi i = (s.chain.hi i : C.Cut) :=
  s.chain.toFil_hi i

theorem fil_chain : s.fil.Chain := s.chain.chain_toFil

variable [C.Length] [C.Complete]

omit [C.Ab] in
theorem shift_word (p : I → PProbe) (x : I → s.chain.ι) :
    wordShift s.shift p x = -(s.wordG x).quad (PProbe.xs p) := by
  simp [wordShift, wordG, Form.quad_word, PProbe.xs, shift]

omit [C.Ab] in
theorem shift_zero : s.shift 0 = 0 := by
  ext; simp [shift, Form.quad, -Form.bilin_self]

namespace Valid
variable {s} [C.Rectangle] [C.Linear KB] (h : s.Valid)
include h

theorem filters : s.plane.words.Filters s.fil where
  valid := s.fil_chain.toValid
  base := rfl
  filters _ := by
    refine ⟨s.fil_chain.toValid, ?_, ?_⟩
    · intro i; rw [fil_lo]; exact h.regular.lo i
    · intro i; rw [fil_hi]; exact h.regular.hi i

variable [C.Biexact] [C.PureRects] [C.ProductLength] [PowerGradeService] [Nonempty I]

theorem powers : s.plane.words.PowerFacts s.fil :=
  PowerGradeService.powers h.plane.law h.filters

theorem link (v) :
    Chart.GradeLink (s.fil.power I) (s.plane.chart I) v
      (Chart.grade (s.fil.power I) (s.plane.chart I) v) := by
  let : Nonempty PProbe := ⟨0⟩
  rw [← Chart.gradeAt_eq]
  refine Chart.gradeLink_gradeAt_of_map (evalP β) ?_
    h.plane.law.law h.plane.law.columns ?_ rfl rfl v
  · exact fun x y eq => funext fun q => Form.ext_quad fun z => eq (PProbe.arr q z)
  · have g := h.powers.filters (I := I) 0
    exact ⟨g.valid, g.lo, g.hi⟩

theorem grades_unc : s.plane.words.Grades s.fil 0 s.unc.words where
  toFilters := h.filters
  gr := rfl
  link {I} _ _ _ p := by
    rw [show wordShift (0 : PProbe → s.chain.ι → ℝ) p =
      fun _ => evalP β p 0 from funext fun _ => by simp [wordShift]]
    exact (h.link (I := I) 0).map (evalP β p)

theorem grades_cen : s.plane.words.Grades s.fil s.shift s.cen.words where
  toFilters := h.filters
  gr := rfl
  link {I} _ _ _ p := by
    let v : (I → s.chain.ι) → (I → UQuat) → β.Form (I × Fin 2) :=
      fun x _ => -s.wordG x
    have eq : wordShift s.shift p = fun x => evalP β p (v x) := by
      funext x
      rw [shift_word]
      exact (map_neg (evalP β p) (fun _ => s.wordG x)).symm
    rw [eq]
    exact (h.link v).map (evalP β p)

theorem facts_unc : s.plane.words.GradeFacts s.fil 0 s.unc.words :=
  PowerGradeService.grades h.plane.law h.grades_unc

theorem facts_cen : s.plane.words.GradeFacts s.fil s.shift s.cen.words :=
  PowerGradeService.grades h.plane.law h.grades_cen

theorem graded : s.Graded where
  fil := s.fil_chain
  unc := h.grades_unc
  cen := h.grades_cen
  link_unc _ _ _ _ := h.link 0
  link_cen _ _ _ _ := h.link _
  letter_unc := h.facts_unc.letter
  letter_cen := h.facts_cen.letter

end Valid
end Sample
end OAI.NumberTheory.BSD.RADCOM.C11
