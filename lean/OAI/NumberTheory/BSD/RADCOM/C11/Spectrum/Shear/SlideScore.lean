module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.Slide
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.PureTheorem
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleFacts
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Sandwich
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ChartAPI
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnLemmas
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.SlideLimits
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.SlidesFits
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.EvalFits

/-!
# Scores from shear expansions

From pure words scored by `PureCorrect`, derive scores for
vector bundles sliding in the second direction. All scores
here are centered.
-/

public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
open AG C11EC MeasureTheory Filter
open scoped Topology

variable {C : Sheet} [C.Ab] [C.Tensor] [C.Length] [C.Complete] [C.Linear KB]
  {W : C.Ob} {P : WordOps W} {β : Beta} {cen : Plane β W}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {J : Label (W.word I).End (SVal I)}

variable (x : QCol I)

private def value (T : MonoWord I) (r : SVal I) : ℝ :=
  monoScore r.1 x T

private def bandValue (T R : MonoWord I) (n : ℕ) : SVal I → ℝ :=
  value x (n • R + n^2 • T)

private lemma PureCorrect.ie (h : PureCorrect P cen J) (A : (W.word I).Col) (T : MonoWord I) :
    Integrable (value x T) (J.column A).law := by
  have g := (h.pure_score x .std T 0).integrable.smul_measure (c := Nat.card A.I) (by simp)
  rw [Nat.cast_smul_eq_nsmul, ← Label.law_column] at g
  exact g

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private lemma band_limit (μ : Measure (SVal I)) (D : ℤ) (T R : MonoWord I) :
    Tendsto (fun n => ∫ r, |slideScale D n ^ 2 * bandValue x T R n r -
      (D : ℝ)⁻¹^2 * value x T r| ∂μ) atTop (𝓝 0) := by
  simp only [bandValue, value, map_add, map_nsmul]
  simpa only [value, nsmul_eq_mul, Nat.cast_pow]
    using l1_slide_limit μ D (value x T) (value x R)

variable [Label.Sandwich.API] [Label.Scored.ChartAPI] [AmpleFacts]

theorem PureCorrect.slide_score
    (h : PureCorrect P cen J) (v : P.Valid cen.words)
    {κ : Type} [Fintype κ] [DecidableEq κ] {U : Bundle (mp (I × Fin 2)) κ}
    {B : BiDir} {T : MonoWord I} {D : ℤ} (hD : D ≠ 0) (sl : Slides U B D T)
    {s : C.Stack κ} (hs : ∀ i, s.part i = W.word I)
    {e} (he : (P.point I).Frame U e) :
    let c := cen.words.chart (colProbe x B.w)
    let A := (P.point I).obj c.famShapes (W.word I).familyBase s U e
    (J.column ⟨_,s,hs⟩).Scored (c.free.D A)
      (fun r => (D : ℝ)⁻¹^2 * monoScore r.1 x T) := by
  intro c A
  obtain ⟨R,hR⟩ := sl.fits
  have g := v.good (colProbe x B.w)
  let pn (n : ℕ) := colProbe x (B.slide (n * D)).z
  -- Regularity and the evaluated frame are probe-independent.
  have rall (p q : I → PProbe) (K) :
      (cen.words.chart p).free.Reg A K → ((cen.words.chart q).free.D A).Reg K := id
  have move (p q : I → PProbe) :
      (P.point I).obj (cen.words.chart p).famShapes (W.word I).familyBase s U e =
      (P.point I).obj (cen.words.chart q).famShapes (W.word I).familyBase s U e := rfl
  refine Label.Sandwich.scored_limit
    (fun n => (cen.words.chart (pn n)).free.D A)
    (fun n => slideScale D n ^ 2) (bandValue x T (-R)) (bandValue x T R)
    g.law (g.integral_label h.adm.centralizes (h.adm.integral _) hs he)
    ((h.pure_score x .std T 0).measurable.const_mul _) ((h.ie x _ T).const_mul _)
    (slideScale_sq_pos hD)
    (fun K hr => ⟨.of_forall (fun _ => rall (colProbe x B.w) _ K hr),
      degree_slide_limit B cen hD x A K⟩)
    (.of_forall fun _ => ⟨h.ie _ _ _, h.ie _ _ _⟩)
    (band_limit x _ D T (-R)) (band_limit x _ D T R) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have pureBand (Q : MonoWord I) :
      J.Scored (P.evalD cen.words (pn n) (B.band D T Q n)) (bandValue x T Q n) :=
    h.pure_score x (B.slide (n * D)) (n • Q + n^2 • T) (n • Q)
  dsimp only [A,c]
  rw [move _ (pn n)]
  exact (v.good (pn n)).sandwich h.adm.centralizes (h.adm.integral _)
    hs he (hR n hn) ((P.point I).lframe_spec _) ((P.point I).lframe_spec _)
    (pureBand _) (pureBand _)

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
