module

public import OAI.NumberTheory.BSD.C13.Casting.Exposure.API
public import OAI.NumberTheory.BSD.C13.Light.Criterion
public import OAI.NumberTheory.BSD.C06.LexCut.FiniteJoin
public import OAI.NumberTheory.BSD.C12.Test.Subst
public import OAI.NumberTheory.BSD.C07.Payload.Form

import OAI.NumberTheory.BSD.C13.Casting.Exposure.Develop

/-!
# Exposure API fill

We assemble:
* a plate, from C07 calibrated kit mosaics (mask length API
  and singleton form API);
* ExposureAPI, from lift, plate and developed balance.
No total-system conservation or joint-placement conclusions are
needed for this step.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Casting
open C07 AG OrderDual

section

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C07.FormAPI]
  [_root_.OAI.NumberTheory.BSD.C07.LengthAPI] [_root_.OAI.NumberTheory.BSD.C07.MosaicAPI]
  [_root_.OAI.NumberTheory.BSD.C07.AmbientAPI] [_root_.OAI.NumberTheory.BSD.C07.CoupledCutsAPI]

variable {X : Case} {d : ℕ} {S : ArithSys} {G : PhaseGroup} {B : Box}
    (L : Layout X d) {D : Kit S X.E G (Fin d)} {T : Tiles} (cells : T.Partition B G)
    {K : ℝ} {P : Probes X.E S.A.N}

/-- Raw calibration plate from the kit.

We use an auxiliary diagonal above the gate just to get mask
stability of the raw Lex cone cuts. For the actual calibration
we use display at arbitrary diagonals above. The formulas are
the raw APIs applied literally, up to naming the axes in the studio.
-/
private theorem plate (hd : 0 < d) (ok : D.Valid K) (hp : P.Good S.k.N)
    (cal : D.Calibrated P (fun g => g)) (g : Gate B) (σ : Label d) :
    Nonempty (Plate L D P.gen cells g σ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let W := L.studio B B.m
  have hw : W.Valid := L.studio_valid ..
  have m := hw.mosaic ok
  obtain ⟨a₀, c₀, h₀⟩ : ∃ a c : Fin d → ℚ, g.Above a c :=
    ⟨_, _, fun _ => lt_add_one _, fun _ => lt_add_one _⟩
  let Y (i) : ↥(yScope X d) := ⟨y X i, y_mem X i⟩
  have hy (i) : W.view.e (Y i) = i := vView_e_y X d i
  have hz (i) : (W.z i).val = L.z i := L.zEquiv_symm i
  refine ⟨{
    raster := {
      mask := fun n j => W.proj D (cells.ev n j)
      idem := fun _ _ => m.idem _
    }
    aligns := fun h _ _ => m.reads _ (h.fit L D)
    stable := fun _ _ =>
      (m.picture_cone (h₀.fit L D) Function.injective_id Function.injective_id σ
        g.slope (fun i => (h₀.cap L D i).le)).preserved _
    singleStable := fun i _ _ =>
      (m.picture_diag (h₀.fit L D) i i (σ i) g.slope (h₀.cap L D i).le).preserved _
    euler := ?_
    moments := ?_
  }⟩
  · intro a c h i n j
    have hr := hw.rates ok (cells.measurableSet n j)
    have e := hr.cone_euler (h.fit L D) Function.injective_id Function.injective_id σ
      g.slope (fun k => (h.cap L D k).le) i (Y i) (hy i)
    rw [hz] at e
    exact e.symm
  · intro a c h i n j
    have he : g.e ≤ (W.pair D).cap a c (W.view.e (Y i)) i := by
      rw [hy]
      exact (h.cap L D i).le
    have e := hw.moments ok hp cal (cells.measurableSet n j) (h.fit L D) (Y i) i (σ i)
      g.slope g.pos he
    rw [hy, hz] at e
    exact e

end

private theorem admissible
    {X : Case} {d : ℕ} {S : ArithSys} {L : Layout X d}
    {F : BLex (widthChart X.E L.total) S.A}
    {T : Tiles} {lg : Light L.totalSplit F} {I : Inlay T lg} {P : Probes X.E S.A.N}
    {a c : Fin d → ℚ} {U : F.RCut}
    (s : (stencil I).Stable U.toCut)
    (b : ∀ i, (stencil I).Balance P.gen U.toCut
      (L.wt a c) (y X i) (L.z i) (a i) (c i)) :
    I.Admissible P L.pairs a c U := by
  simp only [L.wt_eq_center] at b
  exact ⟨s, fun i => (b i).length, fun i => (b i).residual⟩

public section

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C07.CoupledCutsAPI]
  [_root_.OAI.NumberTheory.BSD.C07.AmbientAPI] [_root_.OAI.NumberTheory.BSD.LexLength]
  [_root_.OAI.NumberTheory.BSD.LexJoin] [_root_.OAI.NumberTheory.BSD.SplitRank]
  [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI] [_root_.OAI.NumberTheory.BSD.AG.stage.SetupAPI]
  [_root_.OAI.NumberTheory.BSD.LexCogenAPI] [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI]
  [_root_.OAI.NumberTheory.BSD.MarkAPI] [_root_.OAI.NumberTheory.BSD.C07.FormAPI]
  [_root_.OAI.NumberTheory.BSD.C07.LengthAPI] [_root_.OAI.NumberTheory.BSD.C07.MosaicAPI]
  [_root_.OAI.NumberTheory.BSD.Probes.API] [_root_.OAI.NumberTheory.BSD.Probes.SubstAPI]
  [_root_.OAI.NumberTheory.BSD.Probes.ShortAPI]

theorem exposure : ExposureAPI := by
  constructor
  intro X d S G B L D F T lg I p N K P hd ok hp cal lin good g gate σ
  have hok := L.coupled_valid B ok
  have blind : F.gen.Blind L.totalSplit :=
    F.gen.blind_of_good _ fun _ h => (good h).gen
  obtain ⟨U, b⟩ := N.lift g σ hd hok blind gate
  refine ⟨U, b.good, fun _ hw => congrArg toDual (b.eval hw), ?_⟩
  obtain ⟨Q⟩ := plate L N.cells hd ok hp cal g σ
  intro a c h
  exact admissible (b.stable Q hok blind) (b.balance Q hok blind hd hp.gen lin.gen h
    (good (L.wt_pos h.v_pos h.h_pos)).gen)

end
end OAI.NumberTheory.BSD.C13.Casting
