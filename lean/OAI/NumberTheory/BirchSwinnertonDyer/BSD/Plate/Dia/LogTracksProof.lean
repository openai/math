module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.CompactPrint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Wired
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BlueprintProof

/-!
# Strictness for the smooth-logarithmic theory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Dia

open Function SNC Cadence
local notation "r" => RingHom.id ℂ

variable (D : Dia (SNC ℂ))

open scoped BSD.Common.Analytic

theorem lead_along (p) :
    ((HolLog.F p).eval D).Along ((leads r p).eval D) (HolLog.resonance.ev D) :=
  HolLog.resonance.ev_sub_along D _ _ (fun _ => HolLog.resonance_qi _)
    (fun i => ((D.X i).sound_wire r p).RΓ)
    (fun i => ((D.X i).sound_wire r p).qi_restrict_RΓ ((D.X i).feed_qi r p))

theorem lead_tracks (p) :
    ((leads r p).eval D).Tracks (D.compactMH.F p) D.day :=
  (D.holLog_tracks p).shift (D.lead_along p) D.day D.day_resonance

theorem smooth_tracks (p) :
    ((LogF r p).eval D).Tracks (D.compactMH.F p) (D.map (wind r)).globPer :=
  ((D.lead_tracks p).pre (cast_along r D p)).congr D.day_cast

end Dia

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
