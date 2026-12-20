module
public import OAI.NumberTheory.BSD.C15.Correction.Positive
public import OAI.NumberTheory.BSD.C06.Poly.DegreeMore
public import OAI.NumberTheory.BSD.C06.XP.BoxOK
import OAI.NumberTheory.BSD.C06.XP.Good
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
import OAI.NumberTheory.BSD.C06.XP.Parts
import OAI.NumberTheory.BSD.C03.Slope.Joint
import OAI.NumberTheory.BSD.C06.XP.Split
import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.C06.Poly.Nonneg
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable

public noncomputable section

namespace OAI.NumberTheory.BSD.Probes
open ShaFiniteness Stage RankCircuits.EC
open EP
open scoped ComplexOrder

variable {E : Geo} {A : AC} {s t u : Scope}

variable [LexPSD] [EulerAPI]

theorem degree_nonneg {F : BLex (widthChart E s) A} (hs : AllDiv s)
    {W U : Width} (hw : F.Good W) (hu : F.Good U) (hpd : (U - W).PD s)
    (hn : (F.eval U).Neutral) :
    F.degreeEuler.Nonneg U := by
  apply hu.over.poly_nonneg F.degreeEuler_on
  intro V hle hv
  rw [F.degreeEuler_eval hv]
  obtain ⟨ι, _, _, m, _, _, hep⟩ := hw.gen.witness hs hu.valid hv.valid hpd hle
  have h : (F.eval V).SlopesGE 0 :=
    AC.Bundle.slopesGE_of_jointEpi (fun _ => hn.slopesGE)
      (fun i => (F.act U V (m i)).integral) hep

  simpa only [zero_mul] using h.le_mass

variable [A.Tensor] [A.Ntensor] [AG.stage.GradeAPI] [LexMod.XPAPI] [LexMod.XPStageAPI]

theorem degree_box_nonneg {F : BLex (widthChart E s) A}
    {G : BLex (widthChart E t) A} {H : BLex (widthChart E u) A}
    (x : BLex.IsBox₂ F G H) (p : FParts₂ s t u)
    (hf : F.Exact) (hn : F.base.Neutral) (ng : ∀ W, (G.eval W).Neutral)
    (gg : ∀ r : ℚ, 0 < r → G.Good ((r:ℝ) • projW t))
    (hs : AllDiv s) (ht : AllDiv t) :
    H.degreeEuler.Nonneg 0 := by
  have hu : AllDiv u := fun i h => ((p.mem i).mp h).elim (fun hi => hs hi) (fun hi => ht hi)
  have h0 : (F.eval 0).Neutral :=
    hn.iso (F.base.ofIso (F.eval 0) F.over.evalZero.symm)
  apply Poly.Nonneg.of_rat (V := projW t + projW t)
  intro r hr
  have ws : GoodWidthIn s (- (r • projW s)) :=
    ((GoodWidthIn.proj hs).qsmul hs r).neg
  have gt : G.Good (r • projW t) := by
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact gg r hr
  have gt' : G.Good (r • (projW t + projW t)) := by
    rw [smul_add, ← add_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    exact gg _ (add_pos hr hr)
  refine degree_nonneg hu (x.over.good p (hf.good ws) gt) (x.over.good p (hf.good .zero) gt') ?_ ?_
  · have h : (r • projW u).PD u := by
      rw [← Rat.cast_smul_eq_qsmul ℝ]
      exact FMat.PD.proj.smul (by positivity)
    rw [← p.add_proj, smul_add] at h
    rw [zero_add, smul_add]
    convert h using 1
    abel
  · exact (h0.tens (ng _)).iso (AC.Bundle.ofIso _ _ (x.over.split p 0 _ .zero gt'.valid).symm)

end OAI.NumberTheory.BSD.Probes
