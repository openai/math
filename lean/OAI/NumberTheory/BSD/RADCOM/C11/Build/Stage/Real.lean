module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Mean
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Split
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.RealService
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.SplitService
import OAI.NumberTheory.BSD.RADCOM.C11.World.Pull
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Simultaneous realizations through sample grading
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Sample
open Energy Sheet Diag

variable {β : Beta} {G : QGroup}

section
variable {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
    (s : Sample C β)

theorem shift_translate (p : PProbe) (z : Z G) :
    s.shift (p.translate z) = z.R • s.shift p := by
  funext i
  simp [shift, Form.quad, -Form.bilin_self]
  rw [← mul_assoc, ← sq, z.norm_s_sq]

variable [C.Ab]

omit [C.Complete] in
theorem corr_unc :
    s.e.correction.Grades β s.plane.words s.fil 0 s.e.correction where
  eq _ := by simp [wordShift]

variable [C.Rectangle] [C.Linear KB] [C.Biexact] [C.PureRects]
    [C.ProductLength] {s}

theorem Valid.corr_cen [PowerService] [PowerGradeService] (h : s.Valid) :
    s.e.correction.Grades β s.plane.words s.fil s.shift s.centeredE.correction where
  eq {I} _ _ _ p := by
    let X := β.sq (PProbe.xs p)
    change s.centeredE.word I X X = s.e.word I X X + _
    rw [h.centeredE_word, sub_apply, sub_apply, sub_eq_add_neg, sum_apply, sum_apply,
      ← Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_apply, smul_eq_mul, X, β.Q_sq_self, Form.bilin_self,
      h.power_mass, h.power_degree, shift_word]
    ring
end

theorem Valid.realize [PowerService] [PowerGradeService]
    [UPTheory] [PowerRealService.{1}] [Realize.SplitService.{1}]
    {W T D : Coh} [W.Here] [T.Here] [D.Here] [D.G.Linear KB]
    {Φ : CoreAction W G} [Φ.Optimal] (hs : Φ.PadSupply)
    {F : W.Strong T} [F.Here]
    {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {L : Joint U T D} [Shifted L] {R : Rig F L Φ}
    {s : Sample D.G β} (h : s.Valid) (hg : (R.worldGuard β).Holds s.raw) :
    s.unc.Realizable s.e R False ∧ s.cen.Realizable s.centeredE R True := by
  obtain ⟨r, v, hr, hd⟩ := hg
  have hr' : (r.pull (PProbe.image s.A)).Sim s.plane.words PProbe.translate
      β s.e.correction v := by
    rw [pull_words, pull_correction]
    exact hr.pull _ (PProbe.image_zero _) (PProbe.image_translate _)
  constructor
  · obtain ⟨r', v', hp, _⟩ := PowerRealService.grade
      β.pos PProbe.translate_one (by rfl) (by simp)
      h.plane.law s.fil_chain h.grades_unc s.corr_unc hr' (hd.pull _)
    exact ⟨r', v', hp, False.elim⟩
  · obtain ⟨r', v', hp, he⟩ := PowerRealService.grade
      β.pos PProbe.translate_one s.shift_zero s.shift_translate
      h.plane.law s.fil_chain h.grades_cen h.corr_cen hr' (hd.pull _)
    exact ⟨r', v', hp, fun _ => Realize.SplitService.padded hs hp.valid
      (fun _ _ _ _ m A _ hx => hp.agrees.reg A m hx) he⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Sample
