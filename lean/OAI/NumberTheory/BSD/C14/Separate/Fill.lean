module

public import OAI.NumberTheory.BSD.C14.Separate.Spec
public import OAI.NumberTheory.BSD.AG.Metric.Peak
public import OAI.NumberTheory.BSD.AG.Jet.MatDefs
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.LawSpec
public import OAI.NumberTheory.BSD.C03.Coord.Local

import OAI.NumberTheory.BSD.C14.Separate.Assembly
import OAI.NumberTheory.BSD.C14.Separate.Sense
import OAI.NumberTheory.BSD.C14.Separate.Forecast
import OAI.NumberTheory.BSD.C03.Place.ShiftSlope
import OAI.NumberTheory.BSD.C03.Coord.Twist
import OAI.NumberTheory.BSD.C03.Slope.Many

namespace OAI.NumberTheory.BSD.C14.Separate

open AC Lit Horiz AG

private lemma lamp_twists (S : ArithSys) : LampTwists S := by
  intro B h c
  let p := some Peaks.two
  let Y := S.coord.tw (c • Budget.rat p) B
  let Z := (S.rat p).tw c B
  have hz : Z.Semistable c := by
    rwa [BarePlace.semistable_tw, S.n_rat, one_mul, sub_self]
  have eq : Z.form = Y.form := by
    rw [BarePlace.form_tw, Coord.form_tw]
    exact S.coord.shift_here (Region.rat p) c B.form
  have le : Z.Integral Y B.fiber.id := (Bundle.form_integral ..).mp eq.le
  have ge : Y.Integral Z B.fiber.id := (Bundle.form_integral ..).mp eq.ge
  exact Y.semistable_iff_slopes.mpr ⟨ge.slopesLE Function.injective_id hz.slopesLE,
    le.slopesGE Function.surjective_id hz.slopesGE⟩

public theorem proof [PktAPI] [PeakAPI] [JetMatAPI] [PktLawAPI] [Coord.LocalAPI] :
    Theorem := by
  apply assemble _ lamp_twists
  · intro S d B c
    exact Bundle.semistable_tensor
  · intro S V _ s
    exact open_market s
  · intro α B V _ M G s u hs
    exact target_exists M G hs

end OAI.NumberTheory.BSD.C14.Separate
