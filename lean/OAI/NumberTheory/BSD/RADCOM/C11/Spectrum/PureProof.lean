module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.PureTheorem
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.SpectralScore
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnShift
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnLemmas
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.API
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.PosSum
import OAI.NumberTheory.BSD.RADCOM.C11.World.Coherent
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Stable

/-!
# Pure spectrum theorem in the plane

On a word of the plane, the centered family forms a scene.
Carry along the grade label: it aligns by the column shift axioms.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open Sheet Energy

variable {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Complete] [C.Linear KB]
variable {W : C.Ob} {P : WordOps W} {β : Beta} {cen unc : Plane β W}
variable {S : Finset TBin} {L : Label W.End GVal}
variable [StrongTheory]
variable (hc : cen.Valid) (hp : P.Rich cen.words)
variable (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]

omit [C.Ab] [C.Rectangle] [C.Length] [C.Complete] [C.Linear KB] [StrongTheory] in
private theorem probe (cen : Plane β W) (q : I → UQuat) (x) :
    (cen.probe q x).free = ((cen.chart I).free.phase q).test (β.sq x) :=
  (cen.free_probe q x).trans ((cen.phase q).free.test_sq (β.probe x)).symm

private def scene (hc : cen.Valid) (hp : P.Rich cen.words) (I : Type) [Fintype I]
    [DecidableEq I] [Nonempty I] :
    Scene ((W.word I).columnShell.free (cen.chart I).Reg) β I where
  c := (cen.chart I).free
  sh := (cen.chart I).famShapes
  setup q := (StrongTheory.plane hc q).1
  coherent := by
    intro A x h
    rw [Chart.free_deg]
    have low := ((StrongTheory.plane hc (1 : I → UQuat)).1.law.bot h.1).2.2
    exact (hc.compatible h.2.2).sub (hc.compatible low)
  W := W.word I
  op := (P.point I).toOp
  splitter := (hp.splits I).choose
  base := (W.word I).familyBase
  robust q X h := by
    have e := hp.test_robust q h
    rw [cen.free_test] at e
    exact e
  purity q y u p ortho := by
    rw [← probe]
    exact (hp.splits I).choose_spec (PProbe.arr q y) u p ortho

private theorem centered : (scene hc hp I).Centered :=
  fun q => (StrongTheory.plane hc q).2

private theorem probe_scene (q) (x) :
    (cen.probe q x).free = (scene hc hp I).test q (β.sq x) :=
  probe I cen q x

variable [Label.ColumnShift.API]

private theorem grade (hu : unc.Law) (g : CoupledPlane S cen unc L) :
    (scene hc hp I).Aligned (L.power I) := by
  let D := scene hc hp I
  have cenD := centered hc hp I
  have sh (q : I → UQuat) x := g.columnShift hc.law hu.law q x
  have grade_eq : (L.power I).free (W.word I).familyBase = L.power I :=
    ((sh 1 0).embed _).trans (Label.column_oneCol _)
  have inter (k) : (L.power I).Intertwines (L.power I) (D.op.act k).arr := by
    have t := (sh 1 0).free_inter (hp.rational (PProbe.arr 1 0) k)
    rwa [grade_eq] at t
  have int (q x E) : (D.test q (β.sq x)).Integral D.base D.base ((L.power I).proj E) := by
    have t := (sh q x).free_integral (A := (W.word I).familyBase) D.ok
    rw [grade_eq, probe_scene hc hp I] at t
    exact t E
  constructor
  · intro E
    have r := (int 1 0 E).im (D.law 1 (β.sq_nonneg _))
    refine ⟨⟨r,fun k => (inter k).map_cut_le E⟩, le_antisymm (cenD.nonpos r) ?_⟩
    intro q
    apply Form.nonneg_iff_quad.mpr
    intro x
    rw [← β.sq_dot]
    exact (cenD.event_zero q (β.sq_nonneg x) (int q x E)).ge
  · intro x hx
    have t := (sh 1 0).free_shifted (A := (W.word I).familyBase) D.ok
    rw [grade_eq] at t
    exact t.stable hx.reg

public theorem pureTheorem [MassTheorem] [SingleTheorem] [HiddenEI] [Split.Theorem] :
    PureTheorem where
  exists_label := by
    intro C _ _ _ _ _ _ _ _ _ _ W P β cen unc S L hc hu g hp I _ _ _
    have h := centered hc hp I
    obtain ⟨J,t,s⟩ := h.spectral (grade hc hp I hu g)
    refine ⟨J,t,⟨?_,s.centralizes⟩,s.isMass, ?_⟩
    · intro p E
      change (cen.probe (PProbe.qs p) (PProbe.xs p)).free.Integral _ _ _
      rw [probe_scene hc hp I]
      exact s.integral h _ (β.sq_nonneg _) _
    · intro x B U V
      change J.Scored ((cen.probe (probePhase x) (probeVec x B.z)).free.D _) _
      rw [probe_scene hc hp I]
      exact s.scored x B U V h

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
