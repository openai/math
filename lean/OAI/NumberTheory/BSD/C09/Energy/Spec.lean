module

public import OAI.NumberTheory.BSD.AnalyticInput
public import OAI.NumberTheory.BSD.C09.Energy.Def
public import OAI.NumberTheory.BSD.C07.Collision.Spec
public import OAI.NumberTheory.BSD.C07.Haar.Pin
public import OAI.NumberTheory.BSD.C09.Wave.BandGap

public section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C09.Energy

class Theorem : Prop where
  bound {E : Geo} {A : ℕ} {G : PhaseGroup} {C : Cost G}
      (ha : AnalyticInput E A) (hG : G.Standard) (hC : C.Good)
      (hb : C.Bands) (hc : C.Collision (fun p => frobTrace E p)) :
    ∃ K > 0, C.WaveBound A K

end OAI.NumberTheory.BSD.C09.Energy
