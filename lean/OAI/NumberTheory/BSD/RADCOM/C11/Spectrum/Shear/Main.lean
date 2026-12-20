module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.PureTheorem
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleFacts
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnShift
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ChartAPI
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Sandwich
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.API
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.API
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnLemmas
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.SlidesWord
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.SlidesRow
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.ObjShift
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.SlideScore

/-!
# From the pure spectrum theorem to the full spectrum theorem

Apply the shear expansion and score estimates to theta words
and projected bundles. For the latter, put the grade back in.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open AG C11EC

lemma BiDir.exists_w {w : BVec} (h : IsCoprime (w 0) (w 1)) :
    ∃ B : BiDir, B.w = w := by
  obtain ⟨B,rfl⟩ := BiDir.exists_z h
  exact ⟨B.swap,rfl⟩

section

variable {C : Sheet} [C.Ab] [C.Tensor] [C.Length] [C.Complete] [C.Linear KB]
  {W : C.Ob} {P : WordOps W} {β : Beta} {cen unc : Plane β W}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {J : Label (W.word I).End (SVal I)}
  [Label.Scored.ChartAPI] [Label.Sandwich.API] [AmpleFacts]

lemma PureCorrect.correct [CubeLaw] (h : PureCorrect P cen J)
    (v : P.Valid cen.words) : Correct P cen J where
  adm := h.adm
  mass := h.mass
  theta x z hz T := by
    obtain ⟨B,rfl⟩ := BiDir.exists_w hz
    have t := h.slide_score x v one_ne_zero (slides_word B T)
      (s := .single (W.word I)) (fun _ => rfl)
      ((P.point I).lframe_spec (wordLine T)).bundle
    simp only [monoScore_zipWord, Int.cast_one, inv_one, one_pow, one_mul] at t
    rw [← J.column_oneCol]
    exact t

omit [Nonempty I] [Label.Scored.ChartAPI] [Label.Sandwich.API] [AmpleFacts] in
lemma shearScore_eq (x : QCol I) (z : BVec) (ε : I → ℤ) (B : BMat) :
    shearScore x z ε B = fun r =>
      ((B.det : ℝ)⁻¹^2 * monoScore r.1 x
        ((-(B.det * qval B.adjugate z)) • FreeAbelianGroup.of (Channel.ofInt ε)))
      + quadM (GVal.wordG r.2) (probeVec x z) := by
  funext r
  rw [shearScore, map_zsmul, monoScore_of, zsmul_eq_mul]
  unfold Channel.ofInt
  push_cast
  field_simp

variable [Label.Scored.API] [Label.ColumnShift.API] [Chart.FreeTheory]

lemma PureCorrect.sheared [C.Rectangle]
    (h : PureCorrect P cen J) (v : P.Valid cen.words)
    (hc : cen.Law) (hu : unc.Law)
    {S : Finset TBin} {L : Label W.End GVal} (tag : Tagged L J)
    (coup : CoupledPlane S cen unc L) : Sheared P unc J where
  shear x z hz ε B hd κ _ _ U s e he := by
    obtain ⟨b,rfl⟩ := BiDir.exists_w hz
    have shift : (J.map Prod.snd).ColumnShift (cen.words.chart (colProbe x b.w))
        (unc.words.chart (colProbe x b.w)) (fun y => quadM (GVal.wordG y) (probeVec x b.w)) := by
      change J.snd.ColumnShift _ _ _
      rw [tag]
      exact coup.columnShift hc.law hu.law (probePhase x) (probeVec x b.w)
    intro c A
    rw [shearScore_eq x b.w ε B]
    have a := Op.scored_shift_obj measurable_snd shift (v.good _) (v.rational _) he
      (h.slide_score x v hd (slides_row b ε s) (s := (W.word I).colsStack κ) (fun _ => rfl) he)
    exact a

end

public theorem spectrum_service [PureTheorem] [CubeLaw] [AmpleFacts]
    [Chart.FreeTheory] [Label.ColumnShift.API] [Label.Scored.API]
    [Label.Scored.ChartAPI] [Label.Sandwich.API] :
    Theorem where
  exists_label hc hu coup rich I _ _ _ := by
    obtain ⟨J,tag,h⟩ := PureTheorem.exists_label hc hu coup rich I
    exact ⟨J, tag, h.correct rich.toValid,
      h.sheared rich.toValid hc.toLaw hu tag coup⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
